import LinearTest.SumTest
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Uniform preservation of a partition under kernel shifts

Primary Lemma D.1 and Appendix I. We prove a finite quantitative form, counting
errors on points and allowing arbitrary part labels. The symmetric test below
uses approximate multiplication twice. Its inverse condition avoids having to
select a separate set of regular part labels. All constants are independent of
the order of the shift group and of the lengths of subgroup words.
-/

namespace LinearTest.Preservation

open Finset
open scoped Classical

variable {A X L : Type*} [Fintype A] [AddCommGroup A] [Fintype X]

/-- A threshold estimate with the order of averaging reversed. -/
theorem fiber_bound (T : X → A → Prop) (k E : ℕ)
    (h : ∀ a, failures (fun x => T x a) ≤ E) :
    failures (fun x => k * failures (T x) < Fintype.card A) ≤ k * E := by
  have hf : ∑ x, failures (T x) = ∑ a, failures (fun x => T x a) := by
    simp only [failures, card_filter]
    rw [sum_comm]
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := A))
  calc
    _ ≤ ∑ x, k * failures (T x) := by
      rw [failures, card_filter, sum_mul]
      apply sum_le_sum
      intro x _
      split_ifs <;> simp_all only [one_mul, zero_mul] <;> omega
    _ = k * ∑ a, failures (fun x => T x a) := by rw [← mul_sum, hf]
    _ ≤ k * ∑ _a : A, E := Nat.mul_le_mul_left _ (sum_le_sum fun a _ => h a)
    _ = _ := by rw [sum_const, card_univ, Nat.nsmul_eq_mul, Nat.mul_comm (Fintype.card A), mul_assoc]

omit [Fintype A] [AddCommGroup A] in
theorem all_bound (B : Finset A) (T : X → A → Prop) (E : ℕ)
    (h : ∀ b ∈ B, failures (fun x => T x b) ≤ E) :
    failures (fun x => ∀ b ∈ B, T x b) ≤ B.card * E := by
  induction B using Finset.induction_on with
  | empty => simp [failures]
  | @insert b B hb ih =>
    simp only [forall_mem_insert, card_insert_of_not_mem hb, Nat.succ_mul] at *
    have h₁ := failures_and (fun x => T x b) (fun x => ∀ a ∈ B, T x a)
    have h₂ := ih h.2
    have h₃ := h.1
    omega

/-- Relative Hamming distance multiplied by the cardinality of the domain. -/
noncomputable def cost (w : A → L) (k : A) : ℕ :=
  failures (fun a => w (a + k) = w a)

def check (f : A → L → L) (w : A → L) (h a : A) : Prop :=
  w (a + h) = f a (w h) ∧ w h = f (-a) (w (a + h))

def regular (f : A → L → L) (w : A → L) (h : A) : Prop :=
  8 * failures (check f w h) < Fintype.card A

def typical (f : A → L → L) (w : A → L) : Prop :=
  2 * failures (regular f w) < Fintype.card A

theorem cost_reindex (w : A → L) (k h : A) :
    failures (fun a => w (a + (h + k)) = w (a + h)) = cost w k := by
  simp only [← add_assoc]
  exact failures_equiv (Equiv.addRight h) (fun a => w (a + k) = w a)

theorem cost_add (w : A → L) (k l : A) :
    cost w (k + l) ≤ cost w k + cost w l := by
  rw [← cost_reindex w l k]
  refine le_trans (failures_mono ?_)
    (failures_and (fun a => w (a + k) = w a)
      (fun a => w (a + (k + l)) = w (a + k)))
  exact fun _ h => h.2.trans h.1

theorem cost_neg (w : A → L) (k : A) : cost w (-k) = cost w k := by
  rw [← cost_reindex w (-k) k]
  simp only [add_neg_cancel, add_zero, cost]
  simp_rw [eq_comm (a := w _) (b := w (_ + k))]

variable {f : A → L → L} {w : A → L}

/-- Two regular sites with the same part give nearly identical translates.
Sites with different parts give nearly disjoint translates. -/
theorem compare_sites (h k : A) (hh : regular f w h) (hk : regular f w (h + k)) :
    (w (h + k) = w h → 4 * cost w k ≤ Fintype.card A) ∧
    (w (h + k) ≠ w h → 3 * Fintype.card A ≤ 4 * cost w k) := by
  unfold regular at hh hk
  rw [← cost_reindex w k h]
  constructor
  · intro he
    have hb : failures (fun a => w (a + (h + k)) = w (a + h)) ≤
        failures (check f w h) + failures (check f w (h + k)) := by
      refine le_trans (failures_mono ?_) (failures_and _ _)
      rintro a ⟨ha,hb⟩
      exact hb.1.trans ((congrArg (f a) he).trans ha.1.symm)
    omega
  · intro he
    by_contra! hc
    have hs : failures (check f w h) + failures (check f w (h + k)) +
        failures (fun a => w (a + (h + k)) = w (a + h)) < Fintype.card A := by omega
    obtain ⟨a,ha,hb,hab⟩ := exists_good_three hs
    exact he (hb.2.trans ((congrArg (f (-a)) hab).trans ha.2.symm))

theorem dichotomy (ht : typical f w) (k : A) :
    4 * cost w k ≤ Fintype.card A ∨ 3 * Fintype.card A ≤ 4 * cost w k := by
  unfold typical at ht
  have hs : failures (regular f w) + failures (fun a => regular f w (a + k)) +
      failures (fun _ : A => True) < Fintype.card A := by
    rw [show failures (fun a => regular f w (a + k)) = failures (regular f w) from
      failures_equiv (Equiv.addRight k) (regular f w)]
    have hz : failures (fun _ : A => True) = 0 := by simp [failures]
    omega
  obtain ⟨h,hh,hk,_⟩ := exists_good_three hs
  obtain ⟨hclose,hfar⟩ := compare_sites h k hh hk
  exact (eq_or_ne (w (h+k)) (w h)).imp hclose hfar

theorem generated_small (ht : typical f w) {S : Set A}
    (hb : ∀ b ∈ S, 4 * cost w b ≤ Fintype.card A) {k : A}
    (hk : k ∈ AddSubgroup.closure S) : 4 * cost w k ≤ Fintype.card A := by
  induction hk using AddSubgroup.closure_induction with
  | mem b h => exact hb b h
  | one => simp [cost, failures]
  | inv b _ ih => rwa [cost_neg]
  | mul b c _ _ ihb ihc =>
    have h := dichotomy ht (b+c)
    have he := cost_add w b c
    omega

theorem generated_equal (ht : typical f w) {S : Set A}
    (hb : ∀ b ∈ S, regular f w b ∧ w b = w 0) (h0 : regular f w 0)
    {k : A} (hk : k ∈ AddSubgroup.closure S) (hr : regular f w k) :
    w k = w 0 := by
  have hsmall : ∀ b ∈ S, 4 * cost w b ≤ Fintype.card A := by
    intro b h
    obtain ⟨hrb,he⟩ := hb b h
    exact (compare_sites 0 b h0 (by rwa [zero_add])).1 (by rwa [zero_add])
  have hk' := generated_small ht hsmall hk
  by_contra h
  have hfar := (compare_sites 0 k h0 (by rwa [zero_add])).2 (by rwa [zero_add])
  have hp := Fintype.card_pos (α := A)
  omega

section Permutations

variable (u : A → Equiv.Perm X) (P : X → L) (F : A → L → L) {E : ℕ}
  (hm : ∀ a b, failures (fun x => u (a + b) x = u a (u b x)) ≤ E)
  (hp : ∀ a, failures (fun x => P (u a x) = F a (P x)) ≤ E)

/-- The actual part along the translated orbit of a point. -/
def profile (x : X) (a : A) : L := P (u a x)

include hm hp in
omit [Fintype A] in
theorem forward (a h : A) :
    failures (fun x => profile u P x (a + h) = F a (profile u P x h)) ≤ 2 * E := by
  have hh : failures (fun x => P (u a (u h x)) = F a (P (u h x))) ≤ E :=
    (failures_equiv (u h) (fun y => P (u a y) = F a (P y))).le.trans (hp a)
  rw [two_mul]
  refine le_trans ?_ (Nat.add_le_add (hm a h) hh)
  refine le_trans (failures_mono ?_) (failures_and _ _)
  exact fun _ hx => (congrArg P hx.1).trans hx.2

include hm hp in
theorem regular_bound (h : A) :
    failures (fun x => regular F (profile u P x) h) ≤ 32 * E := by
  have hb (a : A) : failures (fun x => check F (profile u P x) h a) ≤ 4 * E := by
    have h₁ := forward u P F hm hp a h
    have h₂ := forward u P F hm hp (-a) (a+h)
    rw [neg_add_cancel_left] at h₂
    exact (failures_and _ _).trans ((Nat.add_le_add h₁ h₂).trans (by omega))
  exact (fiber_bound (fun x a => check F (profile u P x) h a) 8 (4 * E) hb).trans (by omega)

include hm hp in
theorem typical_bound :
    failures (fun x => typical F (profile u P x)) ≤ 64 * E :=
  (fiber_bound (fun x => regular F (profile u P x)) 2 (32*E)
    (regular_bound u P F hm hp)).trans (by omega)

include hm in
omit [Fintype A] in
theorem origin_bound : failures (fun x => profile u P x 0 = P x) ≤ E := by
  have h := hm 0 0
  rw [zero_add] at h
  refine le_trans (failures_mono ?_) h
  intro x hx
  exact congrArg P ((u 0).injective hx).symm

include hm hp in
/-- **Uniform preservation of a partition** (D.1). If each multiplication,
prediction and generator-invariance error affects at most E points, then for
every generated shift at most (129 + 33 |B|) E points change part. The bound
has no dependence on the order of A. Taking a maximum error for the inputs
and dividing by the size of X gives the sequential version directly. -/
theorem uniform_preservation (B : Finset A)
    (hb : ∀ b ∈ B, failures (fun x => P (u b x) = P x) ≤ E)
    {k : A} (hk : k ∈ AddSubgroup.closure (B : Set A)) :
    failures (fun x => P (u k x) = P x) ≤ (129 + 33 * B.card) * E := by
  let gen : X → A → Prop := fun x b => regular F (profile u P x) b ∧ profile u P x b = P x
  have hgen : failures (fun x => ∀ b ∈ B, gen x b) ≤ B.card * (33 * E) := by
    apply all_bound
    intro b h
    exact (failures_and _ _).trans ((Nat.add_le_add (regular_bound u P F hm hp b) (hb b h)).trans
      (by omega))
  let G : X → Prop := fun x => (((typical F (profile u P x) ∧
    regular F (profile u P x) 0) ∧ regular F (profile u P x) k) ∧
    profile u P x 0 = P x) ∧ ∀ b ∈ B, gen x b
  have hG : failures G ≤ 64 * E + 32 * E + 32 * E + E + B.card * (33 * E) := by
    have h₁ := Nat.add_le_add (typical_bound u P F hm hp) (regular_bound u P F hm hp 0)
    have h₂ := Nat.add_le_add ((failures_and _ _).trans h₁) (regular_bound u P F hm hp k)
    have h₃ := Nat.add_le_add ((failures_and _ _).trans h₂) (origin_bound u P hm)
    exact (failures_and _ _).trans (Nat.add_le_add ((failures_and _ _).trans h₃) hgen)
  refine le_trans (failures_mono ?_) (hG.trans (by ring_nf; exact le_rfl))
  rintro x ⟨⟨⟨⟨ht,h0⟩,hr⟩,he⟩,hB⟩
  apply Eq.trans _ he
  apply generated_equal ht _ h0 hk hr
  intro b h
  exact ⟨(hB b h).1, (hB b h).2.trans he.symm⟩

end Permutations

/-- The sequential statement of D.1, in epsilon form. The number of generators
is fixed, while the groups, labels, points and generators may depend on n.
Each generator separately has vanishing failure. -/
theorem sequential_preservation {G Y D : ℕ → Type*}
    [∀ n, Fintype (G n)] [∀ n, AddCommGroup (G n)] [∀ n, Fintype (Y n)]
    (u : ∀ n, G n → Equiv.Perm (Y n)) (P : ∀ n, Y n → D n)
    (F : ∀ n, G n → D n → D n) {k : ℕ} (b : ∀ n, Fin k → G n)
    (hm : ∀ δ : ℝ, 0 < δ → ∃ N, ∀ n ≥ N, ∀ a c : G n,
      (failures (fun x => u n (a + c) x = u n a (u n c x)) : ℝ) ≤ δ * Fintype.card (Y n))
    (hp : ∀ δ : ℝ, 0 < δ → ∃ N, ∀ n ≥ N, ∀ a : G n,
      (failures (fun x => P n (u n a x) = F n a (P n x)) : ℝ) ≤ δ * Fintype.card (Y n))
    (hb : ∀ i : Fin k, ∀ δ : ℝ, 0 < δ → ∃ N, ∀ n ≥ N,
      (failures (fun x => P n (u n (b n i) x) = P n x) : ℝ) ≤ δ * Fintype.card (Y n)) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ h ∈ AddSubgroup.closure (Set.range (b n)),
      (failures (fun x => P n (u n h x) = P n x) : ℝ) ≤ ε * Fintype.card (Y n) := by
  intro ε hε
  let c := 129 + 33 * k
  have hc : 0 < (c : ℝ) := by exact_mod_cast (show 0 < c by unfold c; omega)
  let δ := ε / (c : ℝ)
  have hd : 0 < δ := div_pos hε hc
  obtain ⟨Nm,hNm⟩ := hm δ hd
  obtain ⟨Np,hNp⟩ := hp δ hd
  choose Nb hNb using fun i => hb i δ hd
  refine ⟨max (max Nm Np) (Finset.univ.sup Nb), ?_⟩
  intro n hn h hh
  obtain ⟨hmn,hbn⟩ := max_le_iff.mp hn
  obtain ⟨hnm,hnp⟩ := max_le_iff.mp hmn
  let B := Finset.univ.image (b n)
  have hB : B.card ≤ k := Finset.card_image_le.trans (by simp)
  have hmem : h ∈ AddSubgroup.closure (B : Set (G n)) := by simpa [B] using hh
  let E := ⌊δ * Fintype.card (Y n)⌋₊
  have hgen : ∀ a ∈ B, failures (fun x => P n (u n a x) = P n x) ≤ E := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact Nat.le_floor (hNb i n ((Finset.le_sup hi).trans hbn))
  have hm' := uniform_preservation (u n) (P n) (F n)
    (fun a d => Nat.le_floor (hNm n hnm a d)) (fun a => Nat.le_floor (hNp n hnp a))
    B hgen hmem
  have hb' : failures (fun x => P n (u n h x) = P n x) ≤ c * E :=
    hm'.trans (Nat.mul_le_mul_right E (by unfold c; omega))
  calc
    _ ≤ (c : ℝ) * E := by exact_mod_cast hb'
    _ ≤ (c : ℝ) * (δ * Fintype.card (Y n)) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hd.le (Nat.cast_nonneg _))) hc.le
    _ = _ := by rw [← mul_assoc, show (c : ℝ) * δ = ε from mul_div_cancel₀ _ hc.ne']

end LinearTest.Preservation
