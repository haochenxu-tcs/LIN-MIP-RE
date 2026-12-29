import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer and cycle cancellation, §10.3

All operators act on the joint state space. Complex-linear operators can be
regarded as real-linear here. Bounds on operators are pointwise, so the proof
also applies to any family with the stated contraction and commutation laws.
In the manuscript's normalization the incidence error η is 4√δ.
-/

noncomputable section
namespace PZK.Operators

abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →ₗ[ℝ] E

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
         {ι : Type*} {A B : ι → Op E} {ψ : E} {η : ℝ}

def Contraction (T : Op E) : Prop := ∀ x, ‖T x‖ ≤ ‖x‖

theorem Contraction.sub_le {T : Op E} (h : Contraction T) (x y : E) :
    ‖T x - T y‖ ≤ ‖x - y‖ := by
  rw [← map_sub]
  exact h _

theorem Contraction.mul {S T : Op E} (hs : Contraction S) (ht : Contraction T) :
    Contraction (S * T) := fun x => (hs (T x)).trans (ht x)

theorem contraction_prod (l : List ι) (hB : ∀ i, Contraction (B i)) :
    Contraction (l.map B).prod := by
  induction l with
  | nil => simpa only [List.map_nil, List.prod_nil] using
      (show Contraction (1 : Op E) from fun _ => le_rfl)
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    exact (hB i).mul ih

theorem prod_comm (D : Op E) (l : List ι) (h : ∀ j v, D (A j v) = A j (D v))
    (v : E) : D ((l.map A).prod v) = (l.map A).prod (D v) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.prod_cons, Module.End.mul_apply,
      Module.End.mul_apply, h, ih]

omit [NormedSpace ℝ E] in
theorem path_bound (x y z : E) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

/-- Equation (205). No commutation within either player's family is needed. -/
theorem word_transfer (l : List ι)
    (hA : ∀ i, Contraction (A i)) (hB : ∀ i, Contraction (B i))
    (hBA : ∀ i j v, B i (A j v) = A j (B i v))
    (herr : ∀ i, ‖B i ψ - A i ψ‖ ≤ η) :
    ‖(l.map B).prod ψ - (l.reverse.map A).prod ψ‖ ≤ (l.length : ℝ) * η := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton, Module.End.mul_apply,
      Module.End.mul_apply]
    refine (path_bound _ (B i ((l.reverse.map A).prod ψ)) _).trans ?_
    have h₁ := ((hB i).sub_le _ _).trans ih
    have h₂ := ((contraction_prod l.reverse hA).sub_le _ _).trans (herr i)
    rw [prod_comm _ _ (hBA i)]
    rw [prod_comm _ _ (hBA i)] at h₁
    apply (add_le_add h₁ h₂).trans
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- Equation (206) with any nonnegative upper bound K on the operator norm. -/
theorem suffix_bound (l : List ι) (D : Op E) (K : ℝ)
    (hK : 0 ≤ K) (hD : ∀ v, ‖D v‖ ≤ K * ‖v‖)
    (hDA : ∀ j v, D (A j v) = A j (D v))
    (hA : ∀ i, Contraction (A i)) (hB : ∀ i, Contraction (B i))
    (hBA : ∀ i j v, B i (A j v) = A j (B i v))
    (herr : ∀ i, ‖B i ψ - A i ψ‖ ≤ η) :
    ‖D ((l.map B).prod ψ)‖ ≤ ‖D ψ‖ + K * ((l.length : ℝ) * η) := by
  have ht := word_transfer l hA hB hBA herr
  have h := (hD _).trans (mul_le_mul_of_nonneg_left ht hK)
  rw [map_sub, prod_comm _ _ hDA] at h
  have hk := contraction_prod l.reverse hA (D ψ)
  have hp := path_bound (D ((l.map B).prod ψ)) ((l.reverse.map A).prod (D ψ)) 0
  rw [sub_zero, sub_zero] at hp
  rw [add_comm]
  exact hp.trans (add_le_add h hk)

theorem prod_abs_le_one {s : ι → ℝ} (l : List ι) (hs : ∀ i, |s i| ≤ 1) :
    |(l.map s).prod| ≤ 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, abs_mul]
    exact (mul_le_mul (hs i) ih (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- A product of contractions has an approximate eigenvector if each factor
does. No estimate is needed away from that vector. -/
theorem prod_eigen {s : ι → ℝ} (l : List ι)
    (hB : ∀ i, Contraction (B i)) (hs : ∀ i, |s i| ≤ 1)
    (herr : ∀ i, ‖B i ψ - s i • ψ‖ ≤ η) :
    ‖(l.map B).prod ψ - (l.map s).prod • ψ‖ ≤ (l.length : ℝ) * η := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_apply]
    refine (path_bound _ (B i ((l.map s).prod • ψ)) _).trans ?_
    have h₁ := ((hB i).sub_le _ _).trans ih
    have h₂ : ‖B i ((l.map s).prod • ψ) - (s i * (l.map s).prod) • ψ‖ ≤ η := by
      rw [map_smul, mul_comm (s i), mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (prod_abs_le_one l hs) (norm_nonneg _)).trans
        (by rw [one_mul]; exact herr i)
    apply (add_le_add h₁ h₂).trans
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- A single incidence, including commutation of Alice's partner with
each operator acting on Bob's tensor factor. `Bob` can be restricted to
the operators used in the block. -/
structure Partner (Bob : Op E → Prop) (ψ : E) (η : ℝ) (X Y : Op E) : Prop where
  bob : Bob X
  left : Contraction X
  right : Contraction Y
  comm : ∀ T, Bob T → ∀ v, T (Y v) = Y (T v)
  close : ‖X ψ - Y ψ‖ ≤ η

variable {Bob : Op E → Prop} {W X U Z Y : Op E} {σ : ℝ}

/-- Add a single paired incidence at the left of a transferred product. -/
theorem Partner.extend (h : Partner Bob ψ η X Y) {v : E} (P : Op E)
    (hP : Contraction P) (hXP : ∀ x, X (P x) = P (X x)) {r : ℝ}
    (hv : ‖v - P ψ‖ ≤ r) :
    ‖X v - (P * Y) ψ‖ ≤ r + η := by
  apply (path_bound _ (X (P ψ)) _).trans
  refine add_le_add ((h.left.sub_le _ _).trans hv) ?_
  rw [hXP, Module.End.mul_apply]
  exact (hP.sub_le _ _).trans h.close

/-- Equation (207), using just the two share observables in a common
pair row. -/
theorem pair_comm {a b : Op E}
    (ha : Partner Bob ψ η X a) (hb : Partner Bob ψ η U b)
    (hc : ∀ v, a (b v) = b (a v)) :
    ‖X (U ψ) - U (X ψ)‖ ≤ 4 * η := by
  have h₁ := ha.extend b hb.right (hb.comm X ha.bob) hb.close
  have h₂ := hb.extend a ha.right (ha.comm U hb.bob) ha.close
  rw [Module.End.mul_apply, hc, norm_sub_rev] at h₂
  rw [Module.End.mul_apply] at h₁
  exact ((path_bound _ _ _).trans (add_le_add h₁ h₂)).trans (by linarith)

/-- One cycle row, written in the order of Bob's product. The parity
identity uses the reverse order for Alice. -/
structure CycleRow (Bob : Op E → Prop) (ψ : E) (η : ℝ) (Z W X U : Op E)
    (s : ℝ) : Prop where
  invol : ∀ v, W (W v) = v
  sign : |s| ≤ 1
  witnesses : ∃ a b c d, Partner Bob ψ η W a ∧ Partner Bob ψ η X b ∧
    Partner Bob ψ η U c ∧ Partner Bob ψ η Z d ∧ ∀ v, d (c (b (a v))) = s • v

/-- The single-row error before combining any of the cycle rows. -/
theorem CycleRow.triple (h : CycleRow Bob ψ η Z W X U σ) (hz : ‖Z ψ - ψ‖ ≤ η) :
    ‖W (X (U ψ)) - σ • ψ‖ ≤ 5 * η := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hpar⟩ := h.witnesses
  have h₂ := hc.extend d hd.right (hd.comm U hc.bob) hd.close
  have h₃ := hb.extend (d * c) (hd.right.mul hc.right)
    (fun v => by rw [Module.End.mul_apply, Module.End.mul_apply,
      hd.comm X hb.bob, hc.comm X hb.bob]) h₂
  have h₄ := ha.extend (d * c * b) ((hd.right.mul hc.right).mul hb.right)
    (fun v => by simp only [Module.End.mul_apply, hd.comm W ha.bob,
      hc.comm W ha.bob, hb.comm W ha.bob]) h₃
  simp only [Module.End.mul_apply, hpar] at h₄
  have h₅ := (ha.left.sub_le _ _).trans ((hb.left.sub_le _ _).trans
    ((hc.left.sub_le _ _).trans hz))
  rw [norm_sub_rev] at h₅
  exact ((path_bound _ _ _).trans (add_le_add h₅ h₄)).trans (by linarith)

/-- A chain of cycle rows. Its endpoints are the two cycle operators
remaining after the intermediate pairs cancel, and the last index is
the product of all row signs. -/
inductive CyclePath (Bob : Op E → Prop) (ψ : E) (η : ℝ) (Z : Op E)
    (B : ι → Op E) : Op E → List ι → Op E → ℝ → Prop
  | nil {W : Op E} (h : ∀ v, W (W v) = v) : CyclePath Bob ψ η Z B W [] W 1
  | cons {i : ι} {l : List ι} {W U V : Op E} {s t : ℝ}
      (row : CycleRow Bob ψ η Z W (B i) U s)
      (tail : CyclePath Bob ψ η Z B U l V t) :
      CyclePath Bob ψ η Z B W (i :: l) V (s*t)

namespace CyclePath

variable {l : List ι} {V : Op E}

theorem invol (p : CyclePath Bob ψ η Z B W l V σ) : ∀ v, W (W v) = v := by
  cases p with
  | nil h => exact h
  | cons row _ => exact row.invol

theorem sign (p : CyclePath Bob ψ η Z B W l V σ) : |σ| ≤ 1 := by
  induction p with
  | nil => simp
  | cons row _ ih =>
    rw [abs_mul]
    exact (mul_le_mul row.sign ih (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- Telescoping needs no rearrangement of a share past a cycle operator. -/
theorem telescope (p : CyclePath Bob ψ η Z B W l V σ) (hz : ‖Z ψ - ψ‖ ≤ η) :
    ‖W ((l.map B).prod (V ψ)) - σ • ψ‖ ≤ 5 * (l.length : ℝ) * η := by
  induction p with
  | nil hi => simp [hi]
  | @cons i l W U V s t row tail ih =>
    obtain ⟨a,b,c,d,ha,hb,hc,hd,_⟩ := row.witnesses
    have he := (ha.left.sub_le _ _).trans ((hb.left.sub_le _ _).trans
      ((hc.left.sub_le _ _).trans ih))
    rw [tail.invol, map_smul, map_smul, map_smul] at he
    have he' : ‖t • W (B i (U ψ)) - (s*t) • ψ‖ ≤ 5 * η := by
      rw [mul_comm s, mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
      apply (mul_le_mul_of_nonneg_right tail.sign (norm_nonneg _)).trans
      rw [one_mul]
      exact row.triple hz
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    apply ((path_bound _ _ _).trans (add_le_add he he')).trans
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

/-- Remove the repeated boundary reflection using (206) with a one-letter
suffix. Here D is the product with both endpoint factors minus its target
scalar operator, so K = 2 is enough. -/
theorem unconjugate (p : CyclePath Bob ψ η Z B W l W σ) (hz : ‖Z ψ - ψ‖ ≤ η)
    (hB : ∀ i, Contraction (B i)) (hb : ∀ i, Bob (B i))
    (hw : Partner Bob ψ η W Y) :
    ‖(l.map B).prod ψ - σ • ψ‖ ≤ (5 * (l.length : ℝ) + 2) * η := by
  let D : Op E := W * (l.map B).prod * W - σ • (1 : Op E)
  have hDv (v : E) : D v = W ((l.map B).prod (W v)) - σ • v := rfl
  have hD (v : E) : ‖D v‖ ≤ 2 * ‖v‖ := by
    rw [hDv]
    apply (norm_sub_le _ _).trans
    rw [two_mul, norm_smul, Real.norm_eq_abs]
    exact add_le_add ((hw.left _).trans ((contraction_prod l hB _).trans (hw.left _)))
      ((mul_le_mul_of_nonneg_right p.sign (norm_nonneg _)).trans (by rw [one_mul]))
  have hc (v : E) : D (Y v) = Y (D v) := by
    rw [hDv, hDv, hw.comm W hw.bob, 
      ← prod_comm (A := B) Y l (fun j x => (hw.comm (B j) (hb j) x).symm) (W v),
      hw.comm W hw.bob, map_sub, map_smul]
  have h := suffix_bound (A := fun _ : Unit => Y) (B := fun _ => W)
    [()] D 2 (by norm_num) hD (fun _ => hc) (fun _ => hw.right) (fun _ => hw.left)
    (fun _ _ => hw.comm W hw.bob) (fun _ => hw.close)
  simp only [List.map_singleton, List.prod_singleton, List.length_singleton,
    Nat.cast_one, one_mul, hDv, p.invol] at h
  have h' := hw.left.sub_le ((W ((l.map B).prod ψ))) (σ • W ψ)
  rw [map_smul, p.invol, p.invol] at h'
  apply (h'.trans h).trans
  rw [add_mul]
  exact add_le_add (p.telescope hz) le_rfl


/-- Equation (208) with an explicit absolute constant for N ≤ 20. -/
theorem parity (p : CyclePath Bob ψ η Z B W l W σ) (hz : ‖Z ψ - ψ‖ ≤ η)
    (hB : ∀ i, Contraction (B i)) (hb : ∀ i, Bob (B i))
    (hlen : l.length ≤ 20) :
    ‖(l.map B).prod ψ - σ • ψ‖ ≤ 102 * η := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hz
  by_cases hl : l = []
  · subst l
    cases p
    simpa using mul_nonneg (show (0 : ℝ) ≤ 102 by norm_num) hη
  obtain ⟨Y, hw⟩ : ∃ Y, Partner Bob ψ η W Y := by
    cases p with
    | nil => exact (hl rfl).elim
    | cons row _ =>
      obtain ⟨a,_,_,_,ha,_⟩ := row.witnesses
      exact ⟨a,ha⟩
  apply (p.unconjugate hz hB hb hw).trans
  have hlen' : (l.length : ℝ) ≤ 20 := by exact_mod_cast hlen
  exact mul_le_mul_of_nonneg_right (by linarith) hη

end CyclePath

/-- Combining the pair rows and the closed cycle in a block. -/
theorem commutation_and_parity {l : List ι}
    (p : CyclePath Bob ψ η Z B W l W σ) (hz : ‖Z ψ - ψ‖ ≤ η)
    (hB : ∀ i, Contraction (B i)) (hb : ∀ i, Bob (B i))
    (hlen : l.length ≤ 20)
    (hpairs : ∀ i j, i ≠ j → ∃ a b, Partner Bob ψ η (B i) a ∧
      Partner Bob ψ η (B j) b ∧ ∀ v, a (b v) = b (a v)) :
    (∀ i j, ‖B i (B j ψ) - B j (B i ψ)‖ ≤ 4 * η) ∧
    ‖(l.map B).prod ψ - σ • ψ‖ ≤ 102 * η := by
  refine ⟨?_, p.parity hz hB hb hlen⟩
  intro i j
  by_cases h : i = j
  · subst j
    simpa using mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) ((norm_nonneg _).trans hz)
  obtain ⟨a,b,ha,hb',hc⟩ := hpairs i j h
  exact pair_comm ha hb' hc

end PZK.Operators
