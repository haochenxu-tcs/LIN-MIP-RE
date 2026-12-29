import Recovery.HonBasic

/-! # From membership in the finite roster to the actual point readout

All internal native elements occur as movers, so each is used. The
commutator orientation is chosen to agree with the hypothesis of the
external-anchor amplification lemma.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
namespace LinearTest.Hon
open Draw Test Words BitGame SemidirectProduct ChartsRecovery Parity
open scoped Classical

variable {r k : ℕ} {O J H : Type} [Fintype J] [Fintype H]

theorem join_used {I : Type} {a b : ℕ} {u : Bits a → Bits b → Test I}
    {select : W I → Bool} {j : I} (x : Bits a) (h : used select (u x) j) :
    used select (joinTests u) j := by
  obtain ⟨y,w,hw,hj⟩ := h
  exact ⟨(divide a b).symm (x,y),w,by simpa [joinTests] using hw,hj⟩

theorem remaining_used (P : Plan r k O) {v : P.Base}
    {select : W P.Alphabet → Bool} {j : P.Alphabet} (h : used select v j) :
    used select (P.remaining v) j := by
  unfold Plan.remaining sampler
  apply join_used (fun _ => false)
  apply join_used (fun _ => false)
  exact (mix_used _ _ _ _).mpr (Or.inl h)

namespace System
variable (A : System r k J H) (B : Family r k O J)

def Has (a : Test (Native r J H)) : Prop := ∃ x, A.extra x = a

omit [Fintype J] [Fintype H] in
theorem both_has (C : System r k J H) (a : Test (Native r J H)) :
    (both A C).Has a ↔ A.Has a ∨ C.Has a := by
  constructor
  · rintro ⟨x|y,h⟩
    · exact Or.inl ⟨x,h⟩
    · exact Or.inr ⟨y,h⟩
  · rintro (⟨x,h⟩|⟨y,h⟩)
    · exact ⟨.inl x,h⟩
    · exact ⟨.inr y,h⟩

def atLabel (i : ℕ) (j : Native r J H) : (A.pad B i).Alphabet :=
  .inl (translate (B.e i) j)

theorem covers (ℓ : ℕ) {v w : W (Native r J H)} (h : A.Has (.raw (rel v w))) :
    Covered (A.presentation B ℓ).v (fun i => rename (A.atLabel B i) v)
      (fun i => rename (A.atLabel B i) w) := by
  obtain ⟨x,hx⟩ := h
  refine ⟨2^A.time,?_⟩
  intro i f hn
  let R := A.roster B
  have hh := R.covered (A.check B ℓ).enough (A.check B ℓ).maximum (.inr (.inr x)) i f hn
  change rawValue f (promote _ (send (translate (B.e i)) (A.extra x))) ≤ _ at hh
  rw [hx,promote_send] at hh
  simp only [send,rawValue,rename,rel,Test.inv,List.map_append,List.map_reverse,List.map_map,
    Function.comp_def,atLabel] at hh ⊢
  exact hh

theorem every (ℓ i : ℕ) (j : (A.pad B i).Native) :
    used ((A.presentation B ℓ).u i) ((A.pad B i).remaining ((A.presentation B ℓ).v i)) (.inl j) := by
  apply remaining_used
  let R := A.roster B
  obtain ⟨d,rfl⟩ := (show Function.Surjective (fun d => R.inner d i)
    from (translate (B.e i)).surjective) j
  let c : R.Case := .inr (.inl (.inl d,R.mark,false))
  obtain ⟨z,hz⟩ := pick_onto (.inl R.mark : R.Case) ((A.check B ℓ).enough i) c
  have he : (A.presentation B ℓ).v i z = R.emit i c := congrArg (R.emit i) hz
  let w := rel [(R.inner d i,true),(R.g R.mark i,true),(R.inner d i,false)]
    (rename (fun j => R.g j i) (R.rewrite (.inl d) R.mark false))
  refine ⟨z,rename Sum.inl w,?_,true,?_⟩
  · rw [he]
    exact List.mem_singleton_self _
  · exact List.mem_cons_self

def ExternalSplit : Prop := ∀ g : Ground r, ∀ a : AnchorSet,
  A.Has (.raw (commuteWord (single (extName a)) (chartName g)))

theorem external_chart (ℓ : ℕ) (h : A.ExternalSplit) (g : Ground r)
    (a : Gamma) (ha : a ∈ Set.range choose) :
    Commutes (A.presentation B ℓ).v
      (fun i => .inl ((A.presentation B ℓ).name i a))
      (fun i => A.atLabel B i (chartName g)) := by
  have he : (fun i => Sum.inl ((A.presentation B ℓ).name i a) :
      ∀ i, (A.pad B i).Alphabet) =
      (fun i => A.atLabel B i (extName ⟨a,ha⟩)) := by
    funext i
    change Sum.inl (reserveName A.time (H ⊕ Key (Outer r J H)) (B.plan i) a) = _
    rw [reserveName,dif_pos ha]
    rfl
  rw [he]
  exact A.covers B ℓ (v := [(extName ⟨a,ha⟩,true),(chartName g,true)])
    (w := [(chartName g,true),(extName ⟨a,ha⟩,true)]) (h g ⟨a,ha⟩)

end System

theorem basic_split (k p : ℕ) (σ : J → Shape r) (H : Type) [Fintype H] [Add H] :
    (basic k p σ H).ExternalSplit := by
  intro g a
  exact ⟨.inl (.inr (.inl (g,a))),rfl⟩

end LinearTest.Hon
