import CarryProbe

/-!
# Completeness of the two carry checks

The same nearest mesh point at frequency x/1024 is used wherever the
register x occurs. Even repeated occurrences need no independent rounding.
-/

noncomputable section
namespace PZK.Carry
open LinearTest LinearTest.Probe Finset
open Coefficient (Near delta)
open scoped Classical BigOperators

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- Honest scalar table, first coordinate of the standard probe. -/
def honest (M : ℕ) (x : ℝ) : ZMod M → ℝ := Coefficient.probe (x / 1024)

omit [NeZero M] in
theorem honest_grid (x : ℝ) (t : ZMod M) : Coefficient.OnGrid (honest M x t) :=
  Coefficient.bin_grid _

omit [NeZero M] in
private theorem rounded (x : ℝ) (t : ZMod M) :
    Near (delta / 2) (honest M x t - (t.val : ℝ) * (x / 1024)) :=
  Coefficient.bin_error _

omit [NeZero M] in
/-- Four rounding errors of size at most Δ/2, modulo an integer. -/
theorem rounded_four {u v w D : ℝ} {k : ℕ} (hk : k ≤ 1)
    (he : u + v = w + k * D) (t : ZMod M) :
    Near (2 * delta) (honest M u t + honest M v t - honest M w t - k * honest M D t) := by
  obtain ⟨i,hi⟩ := rounded u t
  obtain ⟨j,hj⟩ := rounded v t
  obtain ⟨l,hl⟩ := rounded w t
  obtain ⟨s,hs⟩ := rounded D t
  have hb : 0 < delta := by norm_num [delta,Coefficient.mesh]
  have h := congrArg (fun x : ℝ => (t.val : ℝ) * (x / 1024)) he
  dsimp only at h
  refine ⟨i + j - l - (k : ℤ)*s,?_⟩
  rw [Int.cast_sub,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;>
    norm_num only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul] at h ⊢ <;>
    apply abs_le.mpr <;> constructor <;>
    linarith only [hb,h,abs_le.mp hi,abs_le.mp hj,abs_le.mp hl,abs_le.mp hs]

theorem honest_comparison (M : ℕ) [NeZero M] {u v w D : ℝ} {k : ℕ} (hk : k ≤ 1)
    (he : u + v = w + k * D) :
    comparison (honest M u) (honest M v) (honest M w) (honest M D) k = 0 := by
  have ok (t : ZMod M) : Near (10 * delta)
      (honest M u t + honest M v t - honest M w t - k * honest M D t) := by
    obtain ⟨i, hi⟩ := rounded_four hk he t
    exact ⟨i,hi.trans (by norm_num [delta,Coefficient.mesh])⟩
  simp [comparison,bad,ok]

def values (d : ℝ) (a : ZMod L) := d * a.val

theorem offset_zero (d : ℝ) (a : ZMod L) :
    offset (values d) (L*d) a = 0 := by
  have hn : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [offset,values,mul_div_cancel_left₀ _ hn,mul_comm,sub_self]

theorem honest_add (d : ℝ) (a c : ZMod L) :
    values d a + values d c = values d (a+c) + carry a c * (L*d) := by
  rw [addition_iff,offset_zero,offset_zero,offset_zero,add_zero]

theorem honest_inc (d : ℝ) (a : ZMod L) :
    values d a + d = values d (a+1) + ((a.val+1) / L : ℕ) * (L*d) := by
  have hn : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [increment_iff,offset_zero,offset_zero,mul_div_cancel_left₀ _ hn,sub_self,add_zero]

/-- Both tests accept every root, for every law of the second digit. -/
theorem honest_tests (M : ℕ) [NeZero M] (d : ℝ) {Ω : Type*} [Fintype Ω]
    (c : Ω → ZMod L) :
    addProbeError (fun i => honest M (values d i)) (honest M (L*d)) c = 0 ∧
    incProbeError (fun i : ZMod L => honest M (values d i)) (honest M d)
      (honest M (L*d)) = 0 := by
  constructor
  · unfold addProbeError
    have h (a j : ZMod L) := honest_comparison M (carry_le_one a j) (honest_add d a j)
    simp [h]
  · unfold incProbeError
    have h (a : ZMod L) := honest_comparison M (increment_le_one a) (honest_inc d a)
    simp [h]

end PZK.Carry
