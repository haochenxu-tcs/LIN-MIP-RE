import DummyFixed
import Recovery.HonEquations

/-! ## Literal structural coverage of the retained sampler

All centrality and conjugation words are kept. Equations in the internal
presentation mention only the marker and slot symbols. In particular none
of these words starts with an external anchor. -/
noncomputable section
namespace PZK.Input.Index.Dummy
open LinearTest LinearTest.Test LinearTest.Parity Finset
open PZK.IndexedTape.Structural
open scoped Classical BigOperators
local instance : Fintype template.Token := template.finite_token
attribute [local irreducible] Hon.System.time Hon.System.span
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

section
variable {I : ℕ → Type} {a : ℕ} {b : ℕ → ℕ}

private theorem hit_left {u : ∀ i, Bits a → Test (I i)} (v : ∀ i, Bits (b i) → Test (I i))
    {x y : ∀ i, W (I i)} (hh : ∀ i, ∃ z, u i z = .raw (rel (x i) (y i))) :
    Covered (fun i => Draw.mix (u i) (v i)) x y := by
  refine ⟨2^a*2,?_⟩
  intro i f hf
  obtain ⟨z,hz⟩ := hh i
  have hn (s : Test (I i)) : 0 ≤ rawValue f s := by
    cases s <;> simp [rawValue,hf]
  have h := Draw.tape_term (fun t => rawValue f (u i t)) (fun _ => hn _) z
  rw [hz,rawValue] at h
  apply h.trans
  rw [Draw.mix_mean,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change rawMean (u i) f ≤ _
  linarith only [Draw.mean_nn f hf (v i)]

theorem covered_hit {t : ℕ → ℕ} {v : ∀ i, Bits (t i) → Test (I i)}
    {x y : ∀ i, W (I i)} (hc : Covered v x y) (i : ℕ) :
    ∃ z, v i z = .raw (rel (x i) (y i)) := by
  obtain ⟨C,h⟩ := hc
  by_contra! hn
  let f : W (I i) → ℝ := fun w => if w = rel (x i) (y i) then 1 else 0
  have hzero : rawMean (v i) f = 0 := by
    refine expect_eq_zero fun z _ => ?_
    specialize hn z
    cases hs : v i z with
    | raw w =>
      have hw : w ≠ rel (x i) (y i) := fun eq => hn (hs.trans (congrArg Test.raw eq))
      simp [rawValue,f,hw]
    | _ => rfl
  have h' := h i f (fun w => by unfold f; split <;> norm_num)
  rw [hzero] at h'
  norm_num [f] at h'

end

variable {H : Type} [Fintype H] (A : Hon.System 8 0 J H) (p : ℕ)
    (w : ℕ → Instance)

abbrev retained (i : ℕ) :=
  Draw.mix (tests A (w i)) (masks (w i) (Hon.Aux 8 J H) p)

abbrev slot (j : Hon.Slot (Hon.Outer 8 J H)) (i : ℕ) :=
  incl (w i) (Hon.keyName j)

theorem fixed_covered {x y : ℕ → W (Hon.Native 8 J H)}
    (hh : ∀ i, ∃ c, fixedCase A c = .raw (rel (x i) (y i))) :
    Covered (retained A p w) (fun i => rename (incl (w i)) (x i))
      (fun i => rename (incl (w i)) (y i)) := by
  apply hit_left
  intro i
  obtain ⟨c,hc⟩ := hh i
  obtain ⟨z,hz⟩ := hit A c
  refine ⟨z,?_⟩
  rw [tests,hz,hc,Hon.send]
  simp only [rel,rename,Test.inv,List.map_append,List.map_reverse,List.map_map,
    Function.comp_def]

omit [Fintype H] in
private theorem no_anchor (x : Hon.Equation (Hon.Outer 8 J H)) (a : Draw.AnchorSet) :
    Hon.encodeEq x ≠ fixWord none (Hon.single (Hon.extName a)) := by
  have hn : ∀ v : W (Hon.Slot (Hon.Outer 8 J H)), ∀ b,
      (Hon.extName a,b) ∉ rename Hon.keyName v := by
    intro v b h
    obtain ⟨⟨j,t⟩,_,he⟩ := List.mem_map.mp h
    cases j <;> simp [Hon.keyName, Hon.extName] at he
  intro he
  have hm : (Hon.extName a,true) ∈ Hon.encodeEq x := by
    rw [he]
    exact List.mem_cons_self
  rcases List.mem_append.mp hm with h|h
  · exact hn _ _ h
  · obtain ⟨⟨l,b⟩,h',eq⟩ := List.mem_map.mp h
    have hx : l = Hon.extName a := congrArg Prod.fst eq
    subst l
    exact hn _ b (List.mem_reverse.mp h')

theorem retained_presents (E : Finset (Hon.Equation (Hon.Outer 8 J H)))
    (hi : ∀ x ∈ E, A.Has (.raw (Hon.encodeEq x))) :
    Test.Presents (retained A p w) (slot w) (Hon.equations E) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,hu⟩ := hi x hx
  have hh (i : ℕ) : ∃ c, fixedCase A c = .raw (Hon.encodeEq x) := by
    refine ⟨.inl (.inr (.inr u)),?_⟩
    rw [fixedCase,hu,weaken,if_neg]
    rintro ⟨a,ha⟩
    exact no_anchor x a (Test.raw.inj ha)
  have h := fixed_covered A p w
    (x:=fun _ => rename Hon.keyName x.val.1) (y:=fun _ => rename Hon.keyName x.val.2) hh
  simpa only [rename,List.map_map,Function.comp_def,slot] using h

theorem retained_moves (a : Hon.Native 8 J H) :
    Test.Moves (retained A p w) (slot w) (fun i => incl (w i) a) := by
  intro j s
  let b := Hon.rewrite (.inl a) j s
  refine ⟨b,?_⟩
  have h := fixed_covered A p w
    (x:=fun _ => [(a,!s),(Hon.keyName j,true),(a,s)])
    (y:=fun _ => rename Hon.keyName b)
    (fun _ => ⟨.inl (.inr (.inl (.inl a,j,s))),rfl⟩)
  simpa only [rename,List.map_cons,List.map_nil,List.map_map,Function.comp_def,slot] using h

theorem retained_commutes (j : Hon.Slot (Hon.Outer 8 J H)) :
    Test.Commutes (retained A p w) (slot w none) (slot w j) :=
  fixed_covered A p w
    (x:=fun _ => [(Hon.keyName none,true),(Hon.keyName j,true)])
    (y:=fun _ => [(Hon.keyName j,true),(Hon.keyName none,true)])
    (fun _ => ⟨.inl (.inl j),rfl⟩)

theorem retained_used (i : ℕ) (a : Hon.Native 8 J H) :
    Test.used (fun _ => true) (retained A p w i) (incl (w i) a) := by
  apply (Draw.mix_used _ _ _ _).mpr
  left
  obtain ⟨z,hz⟩ := hit A (.inl (.inr (.inl (.inl a,none,false))))
  refine ⟨z,?_⟩
  rw [tests,hz,fixedCase,Time.Structural.source,Hon.send,Test.reads,if_pos rfl]
  exact ⟨_,List.mem_singleton_self _,true,List.mem_cons_self⟩

end PZK.Input.Index.Dummy
