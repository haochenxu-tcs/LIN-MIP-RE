import LinearTest.Hamming
import LinearTest.AtomCore

/-!
# Matching expanding components under a normalizer (P §5)

A permutation of the disjoint union induces a label on each component.
The two directed cut budgets control the fraction of points outside
pairs on which the permutation restricts to an almost full bijection.
-/

noncomputable section
namespace LinearTest.Component
open ExpanderMass Equiv Finset Atom
open scoped Classical

section Fibers
variable {A I X : Type} [Fintype A] [Fintype I] [Fintype X]

def mass (f : X → A) (a : A) := density {x | f x = a}
def cuts (σ : I → Perm X) (f : X → A) :=
  ∑ i, density {x | f (σ i x) ≠ f x}

omit [Fintype A] in
private theorem density_sum (s : Set X) :
    density s = (∑ x, if x ∈ s then (1:ℝ) else 0) / Fintype.card X := by
  rw [density,points,sum_boole]

private theorem split_density (f : X → A) (s : Set X) :
    density s = ∑ a, density {x | f x = a ∧ x ∈ s} := by
  simp only [density_sum,Set.mem_setOf_eq]
  rw [← sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (f x)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem fiber_law (f : X → A) (P : A → Prop) :
    density {x | P (f x)} = ∑ a, if P a then mass f a else 0 := by
  rw [split_density f]
  apply sum_congr rfl
  intro a _
  by_cases h : P a
  · rw [if_pos h,mass]
    congr 1
    ext x
    exact ⟨fun hx => hx.1,fun hx => ⟨hx,by simp only [Set.mem_setOf_eq] at hx ⊢; rwa [hx]⟩⟩
  · rw [if_neg h]
    have he : {x | f x = a ∧ x ∈ {x | P (f x)}} = ∅ := by
      ext x
      change f x = a ∧ P (f x) ↔ False
      rw [iff_false]
      rintro ⟨he,hp⟩
      exact h (he ▸ hp)
    rw [he]; simp [density,points]

theorem mass_sum [Nonempty X] (f : X → A) : ∑ a, mass f a = 1 := by
  have h := fiber_law f (fun _ => True)
  simpa [density,points,Fintype.card_ne_zero] using h.symm

theorem expansion_sum {σ : I → Perm X} {h : ℝ} (he : Expands σ h) (f : X → A) :
    h * (∑ a, min (mass f a) (1 - mass f a)) ≤ cuts σ f := by
  rw [mul_sum]
  apply (sum_le_sum (s := univ) (fun a _ => he {x | f x = a})).trans
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [split_density f {x | f (σ i x) ≠ f x}]
  apply sum_le_sum
  intro a _
  have hb : boundary (σ i) {x | f x = a} = {x | f x = a ∧ x ∈ {x | f (σ i x) ≠ f x}} := by
    ext x
    change (f x = a ∧ f (σ i x) ≠ a) ↔ f x = a ∧ f (σ i x) ≠ f x
    exact and_congr_right fun h => by rw [h]
  rw [hb]

theorem large_fiber [Nonempty X] {σ : I → Perm X} {h : ℝ}
    (hh : 0 < h) (he : Expands σ h) (f : X → A) :
    ∃ a, 1 - mass f a ≤ cuts σ f / h := by
  letI : Nonempty A := Nonempty.map f inferInstance
  obtain ⟨a,_,ha⟩ := exists_max_image univ (mass f) univ_nonempty
  refine ⟨a,(le_div_iff₀ hh).mpr ?_⟩
  rw [mul_comm]
  apply le_trans _ (expansion_sum he f)
  apply mul_le_mul_of_nonneg_left _ hh.le
  calc
    _ = ∑ b, (1 - mass f a) * mass f b := by rw [← mul_sum,mass_sum,mul_one]
    _ ≤ _ := by
      apply sum_le_sum
      intro b hb
      refine le_min (mul_le_of_le_one_left (density_nonneg _) (sub_le_self _ (density_nonneg _))) ?_
      exact (mul_le_of_le_one_right (sub_nonneg.mpr (density_le_one _))
        (density_le_one _)).trans (sub_le_sub_left (ha b hb) _)

theorem low_mass {σ : I → Perm X} {h δ : ℝ} (hh : 0 < h) (he : Expands σ h)
    (hd : δ ≤ 1) (f : X → A) :
    h * δ * density {x | mass f (f x) ≤ 1 - δ} ≤ cuts σ f := by
  rw [fiber_law f (fun a => mass f a ≤ 1-δ),mul_assoc,mul_sum]
  apply le_trans _ (expansion_sum he f)
  apply mul_le_mul_of_nonneg_left _ hh.le
  apply sum_le_sum
  intro a _
  have h₁ : 0 ≤ mass f a := density_nonneg _
  have h₂ : mass f a ≤ 1 := by
    cases isEmpty_or_nonempty X
    · simp [mass,density]
    · exact density_le_one _
  split
  · rename_i ha
    exact le_min (mul_le_of_le_one_left h₁ hd) (by nlinarith)
  · rw [mul_zero]
    exact le_min h₁ (sub_nonneg.mpr h₂)

end Fibers

section Components
variable {A I : Type} [Fintype A] [Fintype I] {r : A → ℕ}

def label (V : Perm (Pt r)) (a : A) (i : Fin (r a)) : A := (V ⟨a,i⟩).1

def Pair (V : Perm (Pt r)) (δ : ℝ) (a b : A) :=
  1 - δ < mass (label V a) b ∧ 1 - δ < mass (label V⁻¹ b) a

abbrev Cell (V : Perm (Pt r)) (a b : A) := {i : Fin (r a) // label V a i = b}

private def cellIn (V : Perm (Pt r)) (a b : A) :
    Cell V a b ≃ {x : Pt r // x.1 = a ∧ (V x).1 = b} where
  toFun i := ⟨⟨a,i.val⟩,rfl,i.property⟩
  invFun x := by
    rcases x with ⟨⟨a',i⟩,ha,hb⟩
    change a' = a at ha
    subst a'
    exact ⟨i,hb⟩
  left_inv i := rfl
  right_inv := by
    rintro ⟨⟨a',i⟩,ha,hb⟩
    change a' = a at ha
    subst a'
    rfl

/-- The common part is matched by the original permutation on the union. -/
def transfer (V : Perm (Pt r)) (a b : A) : Cell V a b ≃ Cell V⁻¹ b a :=
  (cellIn V a b).trans ((V.subtypeEquiv (p := fun x => x.1 = a ∧ (V x).1 = b)
    (q := fun y => y.1 = b ∧ (V⁻¹ y).1 = a)
    (fun x => by simp only [Equiv.Perm.inv_apply_self,and_comm])).trans (cellIn V⁻¹ b a).symm)

omit [Fintype A] in
theorem transfer_apply (V : Perm (Pt r)) (a b : A) (x : Cell V a b) :
    V ⟨a,x.val⟩ = ⟨b,(transfer V a b x).val⟩ := by
  let y : {y : Pt r // y.1 = b ∧ (V⁻¹ y).1 = a} :=
    ⟨V ⟨a,x.val⟩,x.property,by rw [Equiv.Perm.inv_apply_self]⟩
  have ht : cellIn V⁻¹ b a (transfer V a b x) = y := by
    simp only [transfer,Equiv.trans_apply,Equiv.apply_symm_apply]
    apply Subtype.ext
    rfl
  exact congrArg Subtype.val ht.symm

omit [Fintype A] in
theorem cell_density (V : Perm (Pt r)) (a b : A) :
    mass (label V a) b = (Fintype.card (Cell V a b) : ℝ) / r a := by
  unfold Cell
  rw [mass,density,Fintype.card_subtype,Fintype.card_fin]
  rfl

private theorem unique_mass {X : Type} [Fintype X] {f : X → A}
    {δ : ℝ} (hd : δ ≤ 1/2) {a b : A} (ha : 1 - δ < mass f a) (hb : 1 - δ < mass f b) :
    a = b := by
  by_contra hn
  cases isEmpty_or_nonempty X
  · simp [mass,density] at ha;linarith
  have hh : mass f a + mass f b ≤ ∑ z, mass f z := by
    rw [← sum_pair hn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => density_nonneg _
  rw [mass_sum] at hh
  linarith

variable {δ h : ℝ} {V : Perm (Pt r)} {a b a' b' : A}

theorem Pair.target (hd : δ ≤ 1/2) (p : Pair V δ a b) (q : Pair V δ a b') : b = b' :=
  unique_mass hd p.1 q.1

theorem Pair.source (hd : δ ≤ 1/2) (p : Pair V δ a b) (q : Pair V δ a' b) : a = a' :=
  unique_mass hd p.2 q.2

omit [Fintype A] in
theorem Pair.symm (p : Pair V δ a b) : Pair V⁻¹ δ b a := by
  rw [Pair,inv_inv]; exact ⟨p.2,p.1⟩

omit [Fintype A] in
theorem Pair.sizes (p : Pair V δ a b) :
    1 - δ < (Fintype.card (Cell V a b) : ℝ) / r a ∧
    1 - δ < (Fintype.card (Cell V a b) : ℝ) / r b := by
  refine ⟨by rw [← cell_density]; exact p.1,?_⟩
  rw [Fintype.card_congr (transfer V a b),← cell_density]
  exact p.2

def thin (V : Perm (Pt r)) (δ : ℝ) : Set (Pt r) :=
  {x | mass (label V x.1) (V x).1 ≤ 1 - δ}

def missed (V : Perm (Pt r)) (δ : ℝ) : Set (Pt r) :=
  {x | ¬ Pair V δ x.1 (V x).1}

def rate (σ : ∀ a, I → Perm (Fin (r a))) (V : Perm (Pt r)) :=
  (∑ a, (r a : ℝ) * cuts (σ a) (label V a)) / Fintype.card (Pt r)

private theorem density_sigma (s : Set (Pt r)) :
    density s = (∑ a, (r a : ℝ) * density {i : Fin (r a) | (⟨a,i⟩ : Pt r) ∈ s}) /
      Fintype.card (Pt r) := by
  rw [density_sum]
  simp only [Pt,Fintype.sum_sigma]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [density_sum,Fintype.card_fin]
  by_cases ha : r a = 0
  · haveI : IsEmpty (Fin (r a)) := by rw [ha]; infer_instance
    simp
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr ha)]; rfl

theorem directed_bound {σ : ∀ a, I → Perm (Fin (r a))}
    (hh : 0 < h) (he : ∀ a, Expands (σ a) h) (hd : δ ≤ 1) (V : Perm (Pt r)) :
    h * δ * density (thin V δ) ≤ rate σ V := by
  rw [density_sigma,rate,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro a _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (low_mass hh (he a) hd (label V a)) (Nat.cast_nonneg _)

private theorem pre_density (V : Perm (Pt r)) (s : Set (Pt r)) :
    density (V ⁻¹' s) = density s := by
  unfold density
  apply congrArg (fun k : ℕ => (k : ℝ) / Fintype.card (Pt r))
  apply card_bijective V V.bijective
  intro i
  rw [mem_points,mem_points]
  rfl

/-- The two low-boundary estimates control the mass discarded by the
partial matching. For δ at most one half, Pair.source and Pair.target
ensure both uniqueness assertions, and Pair.sizes gives both coverages. -/
theorem match_bound {σ : ∀ a, I → Perm (Fin (r a))}
    (hh : 0 < h) (he : ∀ a, Expands (σ a) h) (hp : 0 < δ) (hd : δ ≤ 1/2)
    (V : Perm (Pt r)) :
    density (missed V δ) ≤ (rate σ V + rate σ V⁻¹) / (h * δ) := by
  have hincl : missed V δ ⊆ thin V δ ∪ V ⁻¹' thin V⁻¹ δ := by
    intro x hx
    apply or_iff_not_imp_left.mpr
    intro hm
    change mass (label V⁻¹ (V x).1) (V⁻¹ (V x)).1 ≤ 1 - δ
    rw [Equiv.Perm.inv_apply_self]
    exact le_of_not_gt fun ht => hx ⟨lt_of_not_ge hm,ht⟩
  have hb := density_union_bound hincl
  rw [pre_density] at hb
  refine hb.trans ((le_div_iff₀ (mul_pos hh hp)).mpr ?_)
  rw [mul_comm,mul_add]
  have hd' : δ ≤ 1 := by linarith
  exact add_le_add (directed_bound hh he hd' V) (directed_bound hh he hd' V⁻¹)

end Components
end LinearTest.Component
