import Advance.ExpandLabels
import LinearTest.ComponentMatch

/-! # Two-sided partial matching on the original component subsets

The empty label absorbs all discarded points. The reverse map on a matched
pair is the inverse on its literal image in the other component.
-/
noncomputable section
namespace LinearTest.Expand.Stage
open Filter Hamming ExpanderMass Decomp Equiv Finset Component
open scoped Classical Topology BigOperators

variable {Γ I Y : Type} [Fintype I] [Fintype Y] {a : I → Γ} {h : ℝ}
  (s : Stage a h Y)

def loc (x : Y) : Option s.Cell :=
  if hx : ∃ A : s.Cell, x ∈ A.val then some hx.choose else none

theorem location (A : s.Cell) (x : Y) : s.loc x = some A ↔ x ∈ A.val := by
  unfold loc
  split
  next hx =>
    rw [Option.some.injEq]
    constructor
    · intro he
      rw [← he]
      exact hx.choose_spec
    · intro hA
      exact Subtype.ext <| s.disj.elim hx.choose.property A.property
        (fun hd => Set.disjoint_left.mp hd hx.choose_spec hA)
  next hx =>
    exact iff_of_false (fun he => by cases he) (fun hA => hx ⟨_,hA⟩)

theorem omitted (x : Y) : s.loc x = none ↔ x ∈ missing s.K := by
  unfold loc
  split
  next hx =>
    obtain ⟨A,hA⟩ := hx
    exact iff_of_false (fun he => by cases he) (fun hm => hm A.val A.property hA)
  next hx =>
    exact iff_of_true rfl (fun B hB hb => hx ⟨⟨B,hB⟩,hb⟩)

theorem location_stable (g : Γ) (x : Y) : s.loc (s.π g x) = s.loc x := by
  cases he : s.loc x with
  | some A =>
    rw [location]
    exact (s.stable g _ A.property x).mp ((s.location A x).mp he)
  | none =>
    rw [omitted]
    exact fun B hB hx => (s.omitted x).mp he B hB ((s.stable g _ hB x).mpr hx)

def target (U : Perm Y) (A : s.Cell) (x : s.Space A) := s.loc (U x)

def Pair (U : Perm Y) (δ : ℝ) (A B : s.Cell) : Prop :=
  1-δ < mass (s.target U A) (some B) ∧ 1-δ < mass (s.target U⁻¹ B) (some A)

def missed (U : Perm Y) (δ : ℝ) : Set Y :=
  {x | ¬∃ A B : s.Cell, x ∈ A.val ∧ U x ∈ B.val ∧ s.Pair U δ A B}

abbrev Domain (U : Perm Y) (A B : s.Cell) :=
  {x : s.Space A // U x ∈ B.val}

def transfer (U : Perm Y) (A B : s.Cell) :
    s.Domain U A B ≃ s.Domain U⁻¹ B A where
  toFun x := ⟨⟨U x.val,x.property⟩,by rw [Perm.inv_apply_self];exact x.val.property⟩
  invFun y := ⟨⟨U⁻¹ y.val,y.property⟩,by rw [Perm.apply_inv_self];exact y.val.property⟩
  left_inv x := by exact Subtype.ext (Subtype.ext (Perm.inv_apply_self U x.val))
  right_inv x := by exact Subtype.ext (Subtype.ext (Perm.apply_inv_self U x.val))

theorem fraction (U : Perm Y) (A B : s.Cell) :
    mass (s.target U A) (some B) =
      (Fintype.card (s.Domain U A B) : ℝ) / Fintype.card (s.Space A) := by
  unfold Domain
  rw [mass,density,Fintype.card_subtype (fun x : s.Space A => U x ∈ B.val)]
  simp only [target,points,Set.mem_setOf_eq,s.location]

variable {s} {U : Perm Y} {δ : ℝ} {A A' B B' : s.Cell}

private theorem unique_mass {D E : Type} [Fintype D] [Nonempty D] [Fintype E]
    {f : D → E} {c d : E} (hd : δ ≤ 1/2)
    (hc : 1-δ < mass f c) (he : 1-δ < mass f d) : c = d := by
  by_contra hn
  have hh : mass f c + mass f d ≤ ∑ z, mass f z := by
    rw [← sum_pair hn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => density_nonneg _
  rw [mass_sum] at hh
  linarith

theorem Pair.right (hp : s.Pair U δ A B) (hp' : s.Pair U δ A B') (hd : δ ≤ 1/2) : B = B' :=
  Option.some.inj (unique_mass hd hp.1 hp'.1)

theorem Pair.left (hp : s.Pair U δ A B) (hp' : s.Pair U δ A' B) (hd : δ ≤ 1/2) : A = A' :=
  Option.some.inj (unique_mass hd hp.2 hp'.2)

theorem Pair.symm (hp : s.Pair U δ A B) : s.Pair U⁻¹ δ B A := by
  rw [Pair,inv_inv]; exact ⟨hp.2,hp.1⟩

theorem Pair.sizes (hp : s.Pair U δ A B) :
    1-δ < (Fintype.card (s.Domain U A B) : ℝ) / Fintype.card (s.Space A) ∧
    1-δ < (Fintype.card (s.Domain U A B) : ℝ) / Fintype.card (s.Space B) := by
  refine ⟨by rw [← fraction]; exact hp.1,?_⟩
  rw [Fintype.card_congr (s.transfer U A B),← fraction]
  exact hp.2

variable (s)

/-- Disintegration of the ambient counting measure over retained components. -/
theorem disintegrate (P : Set Y) :
    density (P ∩ (missing s.K)ᶜ) =
      ∑ A ∈ s.K, density {x : A | x.val ∈ P} * density A := by
  let R (A : Set Y) := points (P ∩ A)
  have hv : s.K.biUnion R = points (P ∩ (missing s.K)ᶜ) := by
    ext x
    simp [R,missing]
    aesop
  have hd : (↑s.K : Set (Set Y)).PairwiseDisjoint R := by
    intro A ha B hb hab
    exact disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (s.disj ha hb hab) (mem_points.mp hx).2 (mem_points.mp hy).2
  rw [density,← hv,card_biUnion hd,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro A hA
  rw [← density_val (s.ne A hA)]
  have he : Subtype.val '' {x : A | x.val ∈ P} = P ∩ A := by ext; simp [and_comm]
  rw [he]
  rfl

def thin (U : Perm Y) (δ : ℝ) : Set Y :=
  {x | ∃ A : s.Cell, x ∈ A.val ∧ mass (s.target U A) (s.loc (U x)) ≤ 1-δ}

theorem directed (U : Perm Y) (v : I → Γ) (hh : 0 < h) (hd : δ ≤ 1) :
    h*δ*density (s.thin U δ) ≤ ∑ j, d (U * s.π (a j)) (s.π (v j) * U) := by
  let bad := fun j => {x | U (s.π (a j) x) ≠ s.π (v j) (U x)}
  have ht : s.thin U δ = s.thin U δ ∩ (missing s.K)ᶜ := by
    apply Eq.symm
    apply Set.inter_eq_self_of_subset_left
    rintro x ⟨A,hA,_⟩ hm
    exact hm A.val A.property hA
  rw [ht,s.disintegrate,mul_sum]
  apply le_trans _ (sum_le_sum (s := univ) fun j _ =>
    mono (Set.inter_subset_left (s := bad j) (t := (missing s.K)ᶜ)))
  simp_rw [s.disintegrate]
  rw [sum_comm (s := univ)]
  apply sum_le_sum
  intro A hA
  let z : s.Cell := ⟨A,hA⟩
  have he : {x : A | x.val ∈ s.thin U δ} =
      {x : s.Space z | mass (s.target U z) (s.target U z x) ≤ 1-δ} := by
    ext x
    constructor
    · rintro ⟨B,hB,hx⟩
      have e : B = z := Option.some.inj (((s.location B _).mpr hB).symm.trans
        ((s.location z x.val).mpr x.property))
      subst B
      exact hx
    · exact fun hx => ⟨z,x.property,hx⟩
  rw [he,← mul_assoc,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (density_nonneg _)
  apply (low_mass hh (s.expands z) hd (s.target U z)).trans
  apply sum_le_sum
  intro j _
  apply mono
  intro x hx he'
  change U (s.π (a j) x) = s.π (v j) (U x) at he'
  apply hx
  change s.loc (U (s.π (a j) x)) = s.loc (U x)
  rw [he',s.location_stable]

end LinearTest.Expand.Stage
