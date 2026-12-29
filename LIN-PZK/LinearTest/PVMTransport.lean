import LinearTest.Measurement

/-!
# Extending projective measurements along isometries

For the common-space dilation and padding in the proof of primary Lemma 3.2.
The range of L carries the original measurement. Its orthogonal complement
is assigned to one chosen outcome, preserving the outcome set and totality.
-/

noncomputable section
namespace LinearTest.PVMTransport

open Matrix Measurement

variable {m W X : Type} [Fintype m] [Fintype W] [DecidableEq m] [DecidableEq W] [Fintype X]

/-- Coordinate inclusion for an embedding of indexing sets. -/
def incl (f : m ↪ W) : Matrix W m ℂ :=
  Matrix.of fun i j => if i = f j then 1 else 0

omit [Fintype m] [DecidableEq m] in
theorem incl_mul {n : Type} (f : m ↪ W) (A : Matrix n W ℂ) (i : n) (j : m) :
    (A * incl f) i j = A i (f j) := by
  simp [Matrix.mul_apply, incl]

omit [Fintype m] [DecidableEq m] in
theorem incl_adjoint_mul {n : Type} (f : m ↪ W) (A : Matrix W n ℂ) (i : m) (j : n) :
    ((incl f)ᴴ * A) i j = A (f i) j := by
  simp [Matrix.mul_apply, incl, Matrix.conjTranspose_apply]

omit [Fintype m] in
theorem incl_isometry (f : m ↪ W) : (incl f)ᴴ * incl f = 1 := by
  ext i j
  rw [incl_adjoint_mul]
  simp [incl, Matrix.one_apply, f.injective.eq_iff]

omit [Fintype m] [DecidableEq m] in
theorem compression (f : m ↪ W) (A : Mat W) (i j : m) :
    ((incl f)ᴴ * A * incl f) i j = A (f i) (f j) := by
  rw [incl_mul, incl_adjoint_mul]

/-- The matrix transported onto the range of L, with zero on the complement. -/
def transport (L : Matrix W m ℂ) (A : Mat m) : Mat W := L * A * Lᴴ

/-- The projection added to the chosen outcome. -/
def extra (L : Matrix W m ℂ) : Mat W := 1 - L * Lᴴ

variable {L : Matrix W m ℂ}

omit [DecidableEq W] in
theorem transport_action (hL : Lᴴ * L = 1) (A : Mat m) :
    transport L A * L = L * A := by
  rw [transport, Matrix.mul_assoc, hL, Matrix.mul_one]

omit [DecidableEq W] in
theorem transport_mul (hL : Lᴴ * L = 1) (A B : Mat m) :
    transport L A * transport L B = transport L (A * B) := by
  change transport L A * (L * B * Lᴴ) = L * (A * B) * Lᴴ
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, transport_action hL, Matrix.mul_assoc L A B]

theorem extra_action (hL : Lᴴ * L = 1) : extra L * L = 0 := by
  rw [extra, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hL, Matrix.mul_one, sub_self]

theorem extra_idem (hL : Lᴴ * L = 1) : extra L * extra L = extra L := by
  change extra L * (1 - L * Lᴴ) = extra L
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, extra_action hL, Matrix.zero_mul, sub_zero]

theorem extra_transport (hL : Lᴴ * L = 1) (A : Mat m) : extra L * transport L A = 0 := by
  rw [transport, ← Matrix.mul_assoc, ← Matrix.mul_assoc, extra_action hL,
    Matrix.zero_mul, Matrix.zero_mul]

theorem transport_extra (hL : Lᴴ * L = 1) (A : Mat m) : transport L A * extra L = 0 := by
  rw [extra, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, transport_action hL]
  exact sub_self _

/-- Extension of a PVM along an arbitrary isometry, with exact compression. -/
theorem lift {P : X → Mat m} (hp : PVM P) (x₀ : X) (L : Matrix W m ℂ) (hL : Lᴴ * L = 1) :
    ∃ Q : X → Mat W, PVM Q ∧ ∀ x, Lᴴ * Q x * L = P x := by
  classical
  let Q : X → Mat W := fun x => transport L (P x) + if x = x₀ then extra L else 0
  have hm (x y : X) :
      Q x * Q y = transport L (P x * P y) + if x = x₀ ∧ y = x₀ then extra L else 0 := by
    by_cases hx : x = x₀ <;> by_cases hy : y = x₀ <;>
      simp only [Q, hx, hy, if_true, if_false, and_self, true_and, and_true,
        false_and, and_false, Matrix.mul_add, Matrix.add_mul, Matrix.zero_mul, Matrix.mul_zero,
        transport_mul hL, extra_transport hL, transport_extra hL, extra_idem hL, add_zero, zero_add]
  refine ⟨Q, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    by_cases hx : x = x₀ <;>
      simp [Q, hx, transport, extra, hp.herm, Matrix.mul_assoc]
  · intro x
    rw [hm, hp.idem]
    simp only [and_self, Q]
  · intro x y hxy
    have hn : ¬ (x = x₀ ∧ y = x₀) := fun h => hxy (h.1.trans h.2.symm)
    rw [hm, hp.orth x y hxy, if_neg hn, add_zero, transport, Matrix.mul_zero, Matrix.zero_mul]
  · unfold Q transport
    rw [Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, hp.total, Matrix.mul_one]
    simp [extra]
  · intro x
    have h : Q x * L = L * P x := by
      by_cases hx : x = x₀ <;>
        simp [Q, hx, Matrix.add_mul, transport_action hL, extra_action hL]
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hL, Matrix.one_mul]

theorem lift_embedding {P : X → Mat m} (hp : PVM P) (x₀ : X) (f : m ↪ W) :
    ∃ Q : X → Mat W, PVM Q ∧ ∀ x i j, Q x (f i) (f j) = P x i j := by
  obtain ⟨Q, hQ, h⟩ := lift hp x₀ (incl f) (incl_isometry f)
  exact ⟨Q, hQ, fun x i j => by rw [← compression f (Q x) i j, h]⟩

end LinearTest.PVMTransport
