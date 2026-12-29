import LinearTest.RepairSelection
import LinearTest.StarDiscard

/-!
# Keeping only components of sufficient original mass

A decomposition identifies the whole live flag set with the disjoint
sum of the components. Every union of components is closed across
surviving edges. Its mass in original units is exactly the sum of the
component weights. This allows induction over the small components,
without choosing an ordering on them.
-/
noncomputable section
namespace LinearTest.Repair
open Finset Star Flags Pruning
open scoped BigOperators Classical
variable {p M : ℕ} [Fact p.Prime] {δ η : ℝ} {I : Type}
variable {A : Source p} {C : I → Component p M δ η}

namespace Selection

variable (S : Selection A C)

structure Complete (B : Set A.V) (R : Set A.E) : Prop where
  injective : ∀ i j v w, S.vert i v = S.vert j w → i = j
  covers : ∀ j, j ∈ Set.range S.flag ↔ ¬A.H.lost B R j

def vertices (J : Finset I) : Set A.V := {v | ∃ i ∈ J, ∃ u, S.vert i u = v}

variable {S} {B : Set A.V} {R : Set A.E} (D : S.Complete B R)
namespace Complete
include D

theorem component_iff (J : Finset I) (i : I) (j : (C i).F) :
    A.H.base (S.flag ⟨i,j⟩) ∈ S.vertices J ↔ i ∈ J := by
  rw [S.base]
  constructor
  · rintro ⟨k,hk,u,hu⟩
    rwa [← D.injective _ _ _ _ hu]
  · exact fun hi => ⟨i,hi,_,rfl⟩

theorem closed (J : Finset I) : A.H.Closed B R (S.vertices J) := by
  intro j hj
  obtain ⟨⟨i,k⟩,rfl⟩ := (D.covers j).mpr hj
  unfold Corners.head
  rw [← S.crosses,D.component_iff,D.component_iff]
  exact id

variable [Fintype I]

theorem live_mass (J : Finset I) :
    A.H.liveMass B R (S.vertices J) = ∑ i ∈ J, fraction A C i := by
  let f := fun j => ind (A.H.base j ∈ S.vertices J ∧ ¬A.H.lost B R j)
  have hh : (∑ j, f j) = ∑ j ∈ univ.image S.flag, f j := by
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    have h : A.H.lost B R j := by
      by_contra hn
      obtain ⟨u,hu⟩ := (D.covers _).mpr hn
      exact hj (mem_image.mpr ⟨u,mem_univ _,hu⟩)
    simp [f,h,ind]
  have he (i : I) (j : (C i).F) : f (S.flag ⟨i,j⟩) = if i ∈ J then 1 else 0 := by
    have ht := (D.covers _).mp (show S.flag ⟨i,j⟩ ∈ Set.range S.flag from ⟨_,rfl⟩)
    by_cases hi : i ∈ J <;> simp [f,D.component_iff,ht,hi,ind]
  rw [sum_image S.flag.injective.injOn,Fintype.sum_sigma] at hh
  change (𝔼 j, f j) = _
  rw [Fintype.expect_eq_sum_div_card,hh]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,mul_ite,mul_one,mul_zero]
  rw [← sum_filter, sum_div]
  simp [fraction]

theorem total :
    (∑ i, fraction A C i) = 1 - A.H.loss B R := by
  rw [S.selected_mass]
  simp only [omitted,D.covers,not_not,Corners.loss]

theorem tiny_sum {q l ε : ℝ} (hq : 0 < q) (hl : l ≤ 1/8)
    (hw : A.H.ApproxH1 q l ε) (ht : q*(8*(ε+A.H.loss B R)+A.H.loss B R) ≤ 1/4)
    (J : Finset I) (hj : ∀ i ∈ J, fraction A C i < 1/(2*q)) :
    (∑ i ∈ J, fraction A C i) ≤ 8*(ε+A.H.loss B R) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [← D.live_mass]
    apply A.H.closed_bound hl hw (D.closed _)
    norm_num [vertices,Corners.Bmass,ind]
  | @insert i J hi ih =>
    have hh := ih (fun j h => hj j (mem_insert_of_mem h))
    have hb := (A.H.live_bounds B R (S.vertices (insert i J))).2
    rw [D.live_mass,sum_insert hi] at hb
    rw [← D.live_mass]
    apply A.H.closed_bound hl hw (D.closed _)
    have he : q * (1 / (2*q)) = 1/2 := by field_simp;ring
    linarith only [he,ht,mul_le_mul_of_nonneg_left hb hq.le,
      mul_le_mul_of_nonneg_left hh hq.le,
      mul_le_mul_of_nonneg_left (hj i (mem_insert_self i J)).le hq.le]

end Complete

abbrev Big (A : Source p) (C : I → Component p M δ η) (q : ℝ) :=
  {i : I // 1/(2*q) ≤ fraction A C i}

abbrev big (C : I → Component p M δ η) (A : Source p) (q : ℝ)
    (i : Big A C q) := C i.val

def keep (S : Selection A C) (q : ℝ) : Selection A (big C A q) where
  flag := {
    toFun := fun u => S.flag ⟨u.1.val,u.2⟩
    inj' := by
      rintro ⟨⟨i,hi⟩,x⟩ ⟨⟨j,hj⟩,y⟩ he
      have h := S.flag.injective he
      change (⟨i,x⟩ : Σ k, (C k).F) = ⟨j,y⟩ at h
      cases h
      rfl }
  vert := fun i => S.vert i.val
  linear := fun i => S.linear i.val
  crosses := fun i => S.crosses i.val
  coord := fun i => S.coord i.val


variable [Fintype I]

theorem kept_mass (A : Source p) (C : I → Component p M δ η) (q : ℝ) :
    (∑ i, fraction A (big C A q) i) =
      ∑ i ∈ univ.filter (fun i => 1/(2*q) ≤ fraction A C i), fraction A C i := by
  refine sum_bij (fun i _ => i.val)
    (fun i _ => mem_filter.mpr ⟨mem_univ _,i.property⟩)
    (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  exact fun i hi => ⟨⟨i,(mem_filter.mp hi).2⟩,mem_univ _,rfl⟩

theorem Complete.omitted_le (D : S.Complete B R) {q l ε : ℝ} (hq : 0 < q) (hl : l ≤ 1/8)
    (hw : A.H.ApproxH1 q l ε) (ht : q*(8*(ε+A.H.loss B R)+A.H.loss B R) ≤ 1/4) :
    (S.keep q).omitted ≤ A.H.loss B R + 8 * (ε + A.H.loss B R) := by
  have ht' := D.tiny_sum hq hl hw ht
    (univ.filter (fun i => ¬1/(2*q) ≤ fraction A C i))
    (fun i hi => lt_of_not_ge (mem_filter.mp hi).2)
  have htotal := D.total
  have hsum := sum_filter_add_sum_filter_not univ
    (fun i => 1/(2*q) ≤ fraction A C i) (fraction A C)
  rw [← kept_mass A C q,(S.keep q).selected_mass] at hsum
  linarith only [ht',htotal,hsum]

end Selection
end LinearTest.Repair
