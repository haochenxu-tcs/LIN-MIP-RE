import Advance.ControlPath

/-! The loss of a composed partial matching is controlled by a single
omitted set and the sum of pullbacks of its edge failures. Bounds are
measured on original points, so small components are weighted correctly. -/
noncomputable section
namespace LinearTest.Expand.Stage
open Test Atom Equiv Hamming ExpanderMass Decomp
open Words (word)
open scoped Classical

variable {Γ I D Y : Type} [Fintype I] [Fintype Y] {a : I → Γ} {h : ℝ}
    (s : Stage a h Y) (U : D → Perm Y) (δ : ℝ)

def loss (w : W D) : Set Y := {x | ¬∃ A B, s.Follows U δ w A B x}

def skipped (w : W D) : Set Y :=
  {x | ¬∃ A B : s.Cell, x ∈ A.val ∧ word (orient U) w x ∈ B.val ∧ s.Chain U δ w A B}

theorem skipped_sub (w : W D) : s.skipped U δ w ⊆ s.loss U δ w := by
  rintro x hx ⟨A,B,hp⟩
  exact hx ⟨A,B,hp.source,hp.target,hp.chain⟩

theorem missed_inv (g : Perm Y) :
    s.missed g⁻¹ δ = (g⁻¹ : Perm Y) ⁻¹' s.missed g δ := by
  ext x
  simp only [missed,Set.mem_setOf_eq,Set.mem_preimage,Perm.apply_inv_self]
  apply not_congr
  constructor
  · rintro ⟨A,B,hA,hB,hp⟩
    exact ⟨B,A,hB,hA,by simpa only [inv_inv] using hp.symm⟩
  · rintro ⟨A,B,hA,hB,hp⟩
    exact ⟨B,A,hB,hA,hp.symm⟩

theorem missed_orient (z : D × Bool) :
    density (s.missed (orient U z) δ) = density (s.missed (U z.1) δ) := by
  unfold orient
  split
  · rfl
  · rw [s.missed_inv,pull_perm]

theorem loss_nil : s.loss U δ [] = missing s.K := by
  ext x
  constructor
  · intro h A hA hx
    exact h ⟨⟨A,hA⟩,⟨A,hA⟩,rfl,hx⟩
  · rintro hx ⟨A,B,hp⟩
    exact hx A.val A.property hp.source

theorem same_cell {A B : s.Cell} {x : Y} (hA : x ∈ A.val) (hB : x ∈ B.val) :
    A = B :=
  Option.some.inj (((s.location A x).mpr hA).symm.trans ((s.location B x).mpr hB))

theorem loss_cons (z : D × Bool) (w : W D) :
    s.loss U δ (z::w) ⊆ s.loss U δ w ∪
      (word (orient U) w : Perm Y) ⁻¹' s.missed (orient U z) δ := by
  intro x hx
  by_contra hn
  have hf : ∃ A B, s.Follows U δ w A B x := not_not.mp (fun hf => hn (Or.inl hf))
  obtain ⟨A,B,hp⟩ := hf
  have he : word (orient U) w x ∉ s.missed (orient U z) δ := fun he => hn (Or.inr he)
  obtain ⟨B',C,hB,hC,hBC⟩ := not_not.mp he
  obtain rfl := s.same_cell hp.target hB
  exact hx ⟨A,C,B,hp,hBC,hC⟩

variable (hu : ∀ j, density (s.missed (U j) δ) ≤ δ)

include hu in
theorem loss_bound (w : W D) :
    density (s.loss U δ w) ≤ density (missing s.K) + w.length * δ := by
  induction w with
  | nil => simp [s.loss_nil]
  | cons z w ih =>
    have hv := density_union_bound (s.loss_cons U δ z w)
    rw [pull_perm,s.missed_orient] at hv
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
    exact hv.trans (add_le_add ih (hu _))

include hu in
theorem skipped_bound (w : W D) :
    density (s.skipped U δ w) ≤ density (missing s.K) + w.length * δ :=
  (mono (s.skipped_sub U δ w)).trans (s.loss_bound U δ hu w)

def disagree (v w : W D) : Set Y :=
  {x | ¬∃ A B, s.Follows U δ v A B x ∧ s.Follows U δ w A B x ∧
    word (orient U) v x = word (orient U) w x}

def noReturn (w : W D) : Set Y :=
  {x | ¬∃ A, s.Follows U δ w A A x ∧ word (orient U) w x = x}

theorem disagree_bound (v w : W D) :
    density (s.disagree U δ v w) ≤ density (s.loss U δ v) + density (s.loss U δ w) +
      d (word (orient U) v) (word (orient U) w) := by
  have he : s.disagree U δ v w ⊆ (s.loss U δ v ∪ s.loss U δ w) ∪
      {x | word (orient U) v x ≠ word (orient U) w x} := by
    intro x hx
    by_contra hn
    have e : word (orient U) v x = word (orient U) w x :=
      not_not.mp (fun h => hn (Or.inr h))
    have hv : ∃ A B, s.Follows U δ v A B x :=
      not_not.mp (fun h => hn (Or.inl (Or.inl h)))
    have hw : ∃ A B, s.Follows U δ w A B x :=
      not_not.mp (fun h => hn (Or.inl (Or.inr h)))
    obtain ⟨A,B,hv⟩ := hv
    obtain ⟨A',B',hw⟩ := hw
    obtain rfl := s.same_cell hv.source hw.source
    obtain rfl := s.same_cell (e ▸ hv.target : word (orient U) w x ∈ B.val) hw.target
    exact hx ⟨A,B,hv,hw,e⟩
  exact (density_union_bound he).trans
    (add_le_add (density_union_bound Set.Subset.rfl) le_rfl)

theorem noReturn_bound (w : W D) :
    density (s.noReturn U δ w) ≤ density (s.loss U δ w) + d (word (orient U) w) 1 := by
  refine density_union_bound ?_
  intro x hx
  by_contra hn
  have hw : ∃ A B, s.Follows U δ w A B x := not_not.mp (fun h => hn (Or.inl h))
  have he : word (orient U) w x = x := not_not.mp (fun h => hn (Or.inr h))
  obtain ⟨A,B,hp⟩ := hw
  obtain rfl := s.same_cell hp.source (he ▸ hp.target : x ∈ B.val)
  exact hx ⟨A,hp,he⟩

end LinearTest.Expand.Stage
