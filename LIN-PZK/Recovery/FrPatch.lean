import Recovery.FrWords

/-! Finite code transport under a change of coordinates. Both the minimum
distance and the maximum over shifts are preserved exactly. -/
noncomputable section
namespace LinearTest.Framing
open Finset Equiv ChartsRecovery BitGame Character
open scoped BigOperators Classical

variable {B Ω X K J : Type} [CommGroup B] {p : ℕ} [Fact p.Prime]

def turn (P : Patch Ω B p) (s : MulAut B) : Patch Ω B p :=
  { P with τ := P.τ.comp s.symm.toMonoidHom }

theorem turn_inv (P : Patch Ω B p) (s : MulAut B)
    (h : Invariant (pull _ P.τ) P.code) :
    Invariant (pull _ (turn P s).τ) (turn P s).code := by
  intro a y hy
  have he : pull (ZMod p) (turn P s).τ a y = pull (ZMod p) P.τ (s.symm a) y := by
    funext z
    change y (P.τ (s.symm (a⁻¹)) z) = y (P.τ ((s.symm a)⁻¹) z)
    rw [map_inv]
  rw [he]
  exact h _ y hy

theorem turn_mul (P : Patch Ω B p) (s t : MulAut B) :
    turn (turn P t) s = turn P (s * t) := by rfl

def patches (D : X → Patch Ω B p) (z : X × MulAut B) := turn (D z.1) z.2

def links (D : X → Patch Ω B p) (F : Links D) : Links (patches D) :=
  fun z v => F z.1 v.1

def name (lab : J → X → B) (j : J) (z : X × MulAut B) : B := z.2 (lab j z.1)

variable [Fintype B] (P Q : Patch Ω B p) (j : Fin P.size → Fin Q.size)

theorem shift_turn (s : MulAut B) :
    shiftDefect (turn P s) (turn Q s) j = shiftDefect P Q j := by
  let d (b : B) := ham (Q.τ b ∘ j) (j ∘ P.τ b)
  change univ.sup (fun b => d (s.symm b)) = univ.sup d
  apply le_antisymm
  · exact Finset.sup_le fun b _ => le_sup (f := d) (mem_univ (s.symm b))
  · refine Finset.sup_le fun b _ => ?_
    simpa only [MulEquiv.symm_apply_apply] using
      (le_sup (s := univ) (f := fun c => d (s.symm c)) (mem_univ (s b)))

theorem edge_turn (s : MulAut B) :
    edgeError (turn P s) (turn Q s) j = edgeError P Q j := by
  rw [edgeError,shift_turn]; rfl

def both (u : MulAut B) (j : Fin P.size → Fin Q.size) (i : Fin Q.size → Fin P.size) :=
  edgeError P (turn Q u) j + edgeError (turn Q u) P i

theorem both_nn (u : MulAut B) (j : Fin P.size → Fin Q.size) (i : Fin Q.size → Fin P.size) :
    0 ≤ both P Q u j i := add_nonneg (edge_nonneg ..) (edge_nonneg ..)

/-- `u` is the transport *from Q to P*. No equivariance of the chosen
character is required. The same profile in the same frame is required. -/
theorem bit_agrees (s u : MulAut B) (i : Fin Q.size → Fin P.size)
    {δ : ℝ} {n : ℕ}
    (hP : 0 < P.size) (rP : δ * P.size ≤ P.d)
    (cP : Invariant (pull _ P.τ) P.code) (mP : Minimum P.code P.d) (gP : P.g ∈ P.code)
    (hQ : 0 < Q.size) (rQ : δ * Q.size ≤ Q.d)
    (cQ : Invariant (pull _ Q.τ) Q.code) (mQ : Minimum Q.code Q.d) (gQ : Q.g ∈ Q.code)
    (he : (2:ℝ)^n * both P Q u j i < δ) {b c : B} (hb : u c = b) :
    readBit (chooseSign (p := p) (sig n (turn Q (s * u)))) ((s * u) c) =
    readBit (chooseSign (p := p) (sig n (turn P s))) (s b) := by
  have hf : (2:ℝ)^n * edgeError (turn P s) (turn Q (s*u)) j < δ := by
    change (2:ℝ)^n * edgeError (turn P s) (turn (turn Q u) s) j < δ
    rw [edge_turn]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (edge_nonneg (turn Q u) P i)) (by positivity)).trans_lt he
  have hr : (2:ℝ)^n * edgeError (turn Q (s*u)) (turn P s) i < δ := by
    change (2:ℝ)^n * edgeError (turn (turn Q u) s) (turn P s) i < δ
    rw [edge_turn]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (edge_nonneg P (turn Q u) j)) (by positivity)).trans_lt he
  have hs : sig n (turn Q (s*u)) = sig n (turn P s) := by
    funext w
    exact propext ⟨sig_pull (turn P s) (turn Q (s*u)) j hP rP (turn_inv P s cP) mP gP hf w,
      sig_pull (turn Q (s*u)) (turn P s) i hQ rQ (turn_inv Q (s*u) cQ) mQ gQ hr w⟩
  rw [hs,MulAut.mul_apply,hb]

end LinearTest.Framing
