import DummyStructure
import DummyTransfer

/-! Exact transport of the external commutator hypotheses. The selected
replacement for a marker is one internal chart letter shared by every
anchor. Its commutators belong to the explicit splitting roster. -/

noncomputable section
namespace PZK.Input.Index.Dummy
open LinearTest LinearTest.Test LinearTest.Parity Finset
open PZK.IndexedTape.Structural
open scoped Classical BigOperators
local instance : Fintype template.Token := template.finite_token
attribute [local irreducible] Hon.System.time Hon.System.span
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

private theorem send_inl {X Y : Type} (s : Test X) (w : W X)
    (h : Hon.send (Sum.inl : X → X ⊕ Y) s = .raw (rename Sum.inl w)) :
    s = .raw w := by
  cases s with
  | mask l => contradiction
  | second u v => contradiction
  | raw v =>
    apply congrArg Test.raw
    have h' := Test.raw.inj h
    have he : Function.Injective (fun z : X × Bool => ((Sum.inl z.1 : X ⊕ Y),z.2)) := by
      rintro ⟨x,b⟩ ⟨y,c⟩ eq
      simpa using eq
    exact (List.map_injective_iff.mpr he) h'

variable {H : Type} [Fintype H] (A : Hon.System 8 0 J H) (p : ℕ)
    (w : ℕ → Instance)

omit [Fintype H] in
private theorem comm_extra (a : Draw.AnchorSet) (j : Names H) (hne : j ≠ none)
    (h : A.Has (.raw (Hon.commuteWord (Hon.single (Hon.extName a)) j))) :
    ∃ c, fixedCase A c = .raw (Hon.commuteWord (Hon.single (Hon.extName a)) j) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨.inl (.inr (.inr u)),?_⟩
  rw [fixedCase,hu,weaken,if_neg]
  rintro ⟨a',ha'⟩
  have hh := Test.raw.inj ha'
  have hs := congrArg (fun l : W (Names H) => l[1]?) hh
  have hj : (some (j,true) : Option (Names H × Bool)) = some (none,true) := hs
  exact hne (congrArg Prod.fst (Option.some.inj hj))

private theorem source_comm (ℓ : ℕ) (a : Draw.AnchorSet) (j : ℕ → Names H)
    (h : Commutes (A.presentation (book w) ℓ).v
      (fun i => .inl ((A.presentation (book w) ℓ).name i a.val)) (fun i => .inl (j i)))
    (i : ℕ) (hne : j i ≠ none) :
    ∃ c, fixedCase A c = .raw (Hon.commuteWord (Hon.single (Hon.extName a)) (j i)) := by
  unfold Commutes at h
  obtain ⟨z,hz⟩ := covered_hit h i
  have ha : (A.presentation (book w) ℓ).name i a.val = Hon.extName a := by
    change Draw.reserveName A.time (H ⊕ Hon.Key (Hon.Outer 8 J H)) (empty (w i)) a.val = _
    rw [Draw.reserveName,dif_pos a.property]
    rfl
  dsimp only at hz
  rw [ha,Time.Structural.actual_source,Time.Probe.internal,Time.Structural.sender,
    Hon.promote_send] at hz
  let x : A.Index := Draw.pick (.inl none) (Time.Structural.align A (book w) i z)
  have hv : ((fun t => Sum.inl (Hon.translate ((book w).e i) t)) :
      Names H → (A.pad (book w) i).Alphabet) = Sum.inl := by
    funext t
    rcases t with _|(_|(_|_)) <;> rfl
  rw [hv] at hz
  have hx : Time.Structural.source A x =
      .raw (Hon.commuteWord (Hon.single (Hon.extName a)) (j i)) :=
    send_inl (Y:=Draw.GroupAt (A.pad (book w) i).m) _ _ hz
  rcases x with c|c|u
  · exact ⟨.inl (.inl c), hx⟩
  · exact ⟨.inl (.inr (.inl c)), hx⟩
  · exact comm_extra A a (j i) hne ⟨u,hx⟩

theorem retained_external_ne (ℓ : ℕ) (a : Draw.AnchorSet) (j : ℕ → Names H)
    (hne : ∀ i, j i ≠ none)
    (h : Commutes (A.presentation (book w) ℓ).v
      (fun i => .inl ((A.presentation (book w) ℓ).name i a.val)) (fun i => .inl (j i))) :
    Commutes (retained A p w) (fun i => incl (w i) (Hon.extName a)) (fun i => incl (w i) (j i)) :=
  fixed_covered A p w
    (x:=fun i => [(Hon.extName a,true),(j i,true)])
    (y:=fun i => [(j i,true),(Hon.extName a,true)])
    (fun i => source_comm A w ℓ a j h i (hne i))

theorem retained_external (ℓ : ℕ) (a : Draw.AnchorSet) (j : ℕ → Names H)
    (g₀ : Draw.Ground 8)
    (hsplit : ∀ b : Draw.AnchorSet, A.Has (.raw
      (Hon.commuteWord (Hon.single (Hon.extName b)) (Hon.chartName g₀))))
    (h : Commutes (A.presentation (book w) ℓ).v
      (fun i => .inl ((A.presentation (book w) ℓ).name i a.val)) (fun i => .inl (j i))) :
    Commutes (retained A p w) (fun i => incl (w i) (Hon.extName a))
      (fun i => incl (w i) (if j i = none then Hon.chartName g₀ else j i)) := by
  let u (i : ℕ) := if j i = none then Hon.chartName g₀ else j i
  refine fixed_covered A p w
    (x:=fun i => [(Hon.extName a,true),(u i,true)])
    (y:=fun i => [(u i,true),(Hon.extName a,true)]) ?_
  intro i
  dsimp only
  by_cases hj : j i = none
  · rw [show u i = Hon.chartName g₀ by simp [u,hj]]
    exact comm_extra A a (Hon.chartName g₀) (by simp [Hon.chartName]) (hsplit a)
  · rw [show u i = j i by simp [u,hj]]
    exact source_comm A w ℓ a j h i hj

theorem installed (E : Finset (Hon.Equation (Hon.Outer 8 J H)))
    (hi : ∀ x ∈ E, A.Has (.raw (Hon.encodeEq x)))
    (hkaz : RelativeT.Property (Internal.Presented (Hon.equations E)) ⊤) :
    Installed A w p (Hon.equations E) :=
  ⟨hkaz,retained_presents A p w E hi,retained_commutes A p w,
    retained_moves A p w,retained_used A p w⟩

theorem transport (g₀ : Draw.Ground 8)
    (hsplit : ∀ b : Draw.AnchorSet, A.Has (.raw
      (Hon.commuteWord (Hon.single (Hon.extName b)) (Hon.chartName g₀)))) :
    Transport A w p := by
  intro j h
  refine ⟨fun i => if j i = none then Hon.chartName g₀ else j i,
    fun i hi => if_neg hi,?_⟩
  intro a ha
  have he : anchor (H:=H) w a = fun i => incl (w i) (Hon.extName ⟨a,ha⟩) :=
    funext (anchor_eq w ⟨a,ha⟩)
  rw [he]
  exact retained_external A p w 0 ⟨a,ha⟩ j g₀ hsplit (h a ha)

theorem transport_of_split (h : A.ExternalSplit) : Transport A w p :=
  transport A p w (.inr (.inr (0,0))) (h _)

end PZK.Input.Index.Dummy
