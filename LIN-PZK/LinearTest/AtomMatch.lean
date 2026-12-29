import LinearTest.AtomCore

/-!
# Rounding a coupling to numbered points (E 6.3 and P 2.3)

A joint strict majority on each side gives a partial bijection. Inside
each matched pair of atoms we match the common initial segment of the
two rank intervals. Its cardinality dominates the coupled mass. Extend
this partial matching arbitrarily and use the inverse of the same
permutation for the reverse direction.
-/
noncomputable section
namespace LinearTest.Atom
open Finset
open scoped BigOperators Classical

variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ} {m : A → A → ℝ}

namespace Matching

private theorem unique (u : A → ℝ) (hu : ∀ i, 0 ≤ u i) {i j : A}
    (hi : ∑ x, u x < 2 * u i) (hj : ∑ x, u x < 2 * u j) : i = j := by
  by_contra hn
  have h : u i + u j ≤ ∑ x, u x := by
    rw [← sum_pair hn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hu x)
  linarith only [hi,hj,h]

theorem row_unique (h : Coupling r m) {b a a' : A} (ha : Hit r m b a) (ha' : Hit r m b a') :
    a = a' :=
  unique (m b) (h.nn b) (by rw [h.row]; exact ha.1) (by rw [h.row]; exact ha'.1)

theorem col_unique (h : Coupling r m) {a b b' : A} (hb : Hit r m b a) (hb' : Hit r m b' a) :
    b = b' :=
  unique (fun c => m c a) (fun c => h.nn c a)
    (by rw [h.col]; exact hb.2) (by rw [h.col]; exact hb'.2)

def Pair (m : A → A → ℝ) (x y : Pt r) : Prop := Hit r m y.1 x.1 ∧ Same x y

def Matched (m : A → A → ℝ) (x : Pt r) : Prop := ∃ y : Pt r, Pair m x y

def Extends (m : A → A → ℝ) (σ : Equiv.Perm (Pt r)) : Prop :=
  ∀ x y : Pt r, Pair m x y → σ x = y

omit [Fintype A] [DecidableEq A] in
theorem pt_eq {x y : Pt r} (h : x.1 = y.1) (hi : Same x y) : x = y := by
  cases x with
  | mk a i =>
    cases y with
    | mk b j =>
      change a = b at h
      subst b
      have : i = j := Fin.ext hi
      rw [this]

theorem complete (h : Coupling r m) : ∃ σ : Equiv.Perm (Pt r), Extends m σ := by
  let s := {x : Pt r // Matched m x}
  let f (x : s) : Pt r := Classical.choose x.property
  have hf (x : s) : Pair m x.val (f x) := Classical.choose_spec x.property
  have hi : Function.Injective f := by
    intro x y he
    have hx := hf x
    rw [he] at hx
    exact Subtype.ext (pt_eq (row_unique h hx.1 (hf y).1) (hx.2.trans (hf y).2.symm))
  let e := Equiv.ofInjective f hi
  refine ⟨e.extendSubtype, ?_⟩
  intro x y hxy
  have hx : Matched m x := ⟨y,hxy⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ hx]
  have hs := hf ⟨x,hx⟩
  exact pt_eq (col_unique h hs.1 hxy.1) (hs.2.symm.trans hxy.2)

omit [DecidableEq A] in
theorem mass_le (h : Coupling r m) (b a : A) :
    m b a ≤ (min (r a) (r b) : ℕ) := by
  rw [Nat.cast_min]
  apply le_min
  · rw [← h.col a]
    exact single_le_sum (f := fun b => m b a) (fun i _ => h.nn _ _) (mem_univ b)
  · rw [← h.row b]
    exact single_le_sum (f := m b) (fun i _ => h.nn _ _) (mem_univ a)

omit [DecidableEq A] in
theorem initial (h : Coupling r m) {a b : A} (hab : Hit r m b a) :
    m b a ≤ ∑ i : Fin (r a), if Matched m (⟨a,i⟩ : Pt r) then (1 : ℝ) else 0 := by
  rw [sum_boole]
  apply (mass_le h b a).trans
  apply Nat.cast_le.mpr
  have hc := card_le_card_of_injOn (s := univ)
    (t := univ.filter fun i : Fin (r a) => Matched m (⟨a,i⟩ : Pt r))
    (Fin.castLE (min_le_left (r a) (r b))) (fun i _ => mem_filter.mpr
      ⟨mem_univ _, ⟨b, Fin.castLE (min_le_right (r a) (r b)) i⟩, hab, rfl⟩)
    (Fin.castLE_injective _).injOn
  simpa only [card_univ,Fintype.card_fin] using hc

theorem kept (h : Coupling r m) (a : A) :
    (∑ b, if Hit r m b a then m b a else 0) ≤
      ∑ i : Fin (r a), if Matched m (⟨a,i⟩ : Pt r) then (1 : ℝ) else 0 := by
  by_cases he : ∃ b, Hit r m b a
  · obtain ⟨b,hb⟩ := he
    rw [sum_eq_single_of_mem b (mem_univ _), if_pos hb]
    · exact initial h hb
    · intro c _ hc
      exact if_neg fun h' => hc (col_unique h h' hb)
  · push_neg at he
    simp only [he,if_false,sum_const_zero]
    exact sum_nonneg fun _ _ => by split <;> simp

theorem left_over (h : Coupling r m) :
    (∑ x : Pt r, if Matched m x then (0 : ℝ) else 1) ≤ lost r m := by
  rw [Fintype.sum_sigma,lost,sum_comm (f := fun b a => if Hit r m b a then 0 else m b a)]
  apply sum_le_sum
  intro a _
  have h1 : (∑ i : Fin (r a), if Matched m (⟨a,i⟩ : Pt r) then (0 : ℝ) else 1) +
      (∑ i : Fin (r a), if Matched m (⟨a,i⟩ : Pt r) then (1 : ℝ) else 0) = r a := by
    rw [← sum_add_distrib]
    calc
      _ = (∑ _i : Fin (r a), (1 : ℝ)) := sum_congr rfl (fun _ _ => by split <;> simp)
      _ = _ := by simp
  have h2 : (∑ b, if Hit r m b a then 0 else m b a) +
      (∑ b, if Hit r m b a then m b a else 0) = r a := by
    rw [← sum_add_distrib,← h.col]
    apply sum_congr rfl
    intro b _
    split <;> simp
  linarith only [h1,h2,kept h a]

variable {σ : Equiv.Perm (Pt r)}

omit [Fintype A] [DecidableEq A] in
theorem point (hs : Extends m σ) {x : Pt r} (hx : Matched m x) : Pair m x (σ x) := by
  obtain ⟨y,hy⟩ := hx
  rw [hs x y hy]
  exact hy

theorem index_error (h : Coupling r m) (hs : Extends m σ) : Miss σ ≤ lost r m := by
  rw [Miss, ← sum_boole]
  refine le_trans (sum_le_sum ?_) (left_over h)
  intro x _
  by_cases hx : Matched m x
  · rw [if_pos hx,if_neg (not_not.mpr (point hs hx).2)]
  · rw [if_neg hx]
    split <;> simp

theorem action (h : Coupling r m) (f : A → ℂ) (hf : Small f) :
    ∃ g : A → ℂ, Small g ∧ ∀ b a, Hit r m b a → g b = f a := by
  let g (b : A) : ℂ := if he : ∃ a, Hit r m b a then f he.choose else 0
  refine ⟨g,?_,?_⟩
  · intro b
    unfold g
    split
    · exact hf _
    · simp
  · intro b a ha
    have he : ∃ a, Hit r m b a := ⟨a,ha⟩
    rw [show g b = f he.choose by simp [g,he],row_unique h he.choose_spec ha]

omit [Fintype A] [DecidableEq A] in
private theorem bounded {f g : A → ℂ} (hf : Small f) (hg : Small g) (a b : A) :
    ‖f a - g b‖ ^ 2 ≤ 4 := by
  have hv : ‖f a - g b‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith only [hf a, hg b])
  exact (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans (by norm_num)

theorem transport (h : Coupling r m) (hs : Extends m σ) (f : A → ℂ) (hf : Small f) :
    ∃ g : A → ℂ, Small g ∧ Cost m f g ≤ 4 * lost r m ∧ SumErr σ f g ≤ 4 * lost r m := by
  obtain ⟨g,hg,he⟩ := action h f hf
  refine ⟨g,hg,?_,?_⟩
  · unfold Cost lost
    rw [mul_sum]
    apply sum_le_sum
    intro b _
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    by_cases hx : Hit r m b a
    · simp [hx,he b a hx]
    · rw [if_neg hx,mul_comm (4:ℝ)]
      exact mul_le_mul_of_nonneg_left (bounded hf hg _ _) (h.nn _ _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (left_over h) (show (0:ℝ) ≤ 4 by norm_num))
    rw [SumErr,mul_sum]
    apply sum_le_sum
    intro x _
    by_cases hx : Matched m x
    · simp [hx,he _ _ (point hs hx).1]
    · rw [if_neg hx,mul_one]
      exact bounded hf hg _ _

omit [DecidableEq A] in
theorem reverse (h : Coupling r m) : Coupling r (flip m) :=
  ⟨fun b a => h.nn a b, h.col, h.row⟩

omit [Fintype A] [DecidableEq A] in
theorem extends_inv (hs : Extends m σ) : Extends (flip m) σ⁻¹ := by
  intro x y h
  exact σ.symm_apply_eq.mpr (hs y x ⟨⟨h.1.2,h.1.1⟩,h.2.symm⟩).symm

omit [DecidableEq A] in
theorem lost_flip (r : A → ℕ) (m : A → A → ℝ) : lost r (flip m) = lost r m := by
  unfold lost
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  by_cases hx : Hit r m b a
  · exact (if_pos (show Hit r (flip m) a b from ⟨hx.2,hx.1⟩)).trans (if_pos hx).symm
  · exact (if_neg (show ¬Hit r (flip m) a b from fun hu => hx ⟨hu.2,hu.1⟩)).trans (if_neg hx).symm

end Matching

open Matching

/-- The same matching is used for every contraction and the inverse. -/
theorem numbered_pair (h : Coupling r m) :
    ∃ σ : Equiv.Perm (Pt r),
      (Miss σ ≤ lost r m ∧ ∀ f : A → ℂ, Small f →
        ∃ g : A → ℂ, Small g ∧ Cost m f g ≤ 4 * lost r m ∧ SumErr σ f g ≤ 4 * lost r m) ∧
      (Miss σ⁻¹ ≤ lost r m ∧ ∀ f : A → ℂ, Small f →
        ∃ g : A → ℂ, Small g ∧ Cost (flip m) f g ≤ 4 * lost r m ∧
          SumErr σ⁻¹ f g ≤ 4 * lost r m) := by
  obtain ⟨σ,hs⟩ := complete h
  refine ⟨σ,⟨index_error h hs,transport h hs⟩,?_⟩
  rw [← lost_flip r m]
  exact ⟨index_error (Matching.reverse h) (extends_inv hs),
    transport (Matching.reverse h) (extends_inv hs)⟩

theorem numbered (h : Coupling r m) :
    ∃ σ : Equiv.Perm (Pt r), Miss σ ≤ lost r m ∧ ∀ f : A → ℂ, Small f →
      ∃ g : A → ℂ, Small g ∧ Cost m f g ≤ 4 * lost r m ∧ SumErr σ f g ≤ 4 * lost r m := by
  obtain ⟨σ,hs,_⟩ := numbered_pair h
  exact ⟨σ,hs⟩

end LinearTest.Atom
