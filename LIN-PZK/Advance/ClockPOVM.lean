import Advance.ClockMessage

/-! Relabelling answers on finite-dimensional measurements.
Singleton rows ignore the three unused bits even for arbitrary provers. -/
noncomputable section
namespace LinearTest.Time.Clock
open Game Finset Matrix
open scoped BigOperators Kronecker Classical ComplexOrder

variable {D E X Y Z : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    [Fintype X] [Fintype Y] [Fintype Z]

def push (A : POVM D X) (f : X → Z) : POVM D Z where
  effect z := ∑ x, if f x = z then A.effect x else 0
  positive z := by
    have aux (u : Finset X) :
        (∑ x ∈ u, if f x = z then A.effect x else 0).PosSemidef := by
      induction u using Finset.induction_on with
      | empty => simpa using (PosSemidef.zero (n:=D) (R:=ℂ))
      | insert x u hu ih =>
        rw [sum_insert hu]
        apply PosSemidef.add _ ih
        split
        · exact A.positive x
        · exact PosSemidef.zero
    exact aux univ
  complete := by
    rw [sum_comm]
    simp [A.complete]

theorem push_born (ρ : State (D × E)) (A : POVM D X) (B : POVM E Y)
    (f : X → Z) (z : Z) (y : Y) :
    born ρ (push A f) B z y = ∑ x, if f x = z then born ρ A B x y else 0 := by
  have hu : (push A f).effect z ⊗ₖ B.effect y =
      ∑ x, if f x = z then (A.effect x ⊗ₖ B.effect y) else 0 := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [push,Matrix.sum_apply,kronecker_apply,Finset.sum_mul]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp [kronecker_apply]
  simp only [born,hu,Finset.mul_sum,Matrix.trace_sum,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  split <;> simp

theorem push_win (ρ : State (D × E)) (A : POVM D X) (B : POVM E Y)
    (f : X → Z) (g : Z → Y → Bool) :
    win ρ (push A f) B g = win ρ A B (fun x y => g (f x) y) := by
  have hu (z : Z) (y : Y) :
      (if g z y then born ρ (push A f) B z y else 0) =
       ∑ x, if f x = z then (if g (f x) y then born ρ A B x y else 0) else 0 := by
    rw [push_born]
    split <;> rename_i h
    · apply sum_congr rfl
      intro x _
      split <;> simp_all only [ite_true]
    · symm
      apply sum_eq_zero
      intro x _
      split <;> simp_all
  simp only [win,hu]
  rw [sum_comm]
  simp only [show ∀ y, (∑ z, ∑ x, if f x = z then
      (if g (f x) y then born ρ A B x y else 0) else 0) =
      ∑ x, if g (f x) y then born ρ A B x y else 0 from fun y => by rw [sum_comm];simp]
  rw [sum_comm]

def takeAnswer (n : ℕ) (a : Digits 4) : Fin n → Bool :=
  fun i => if h : i.val < 4 then a ⟨i.val,h⟩ else false

theorem pad_take {n : ℕ} (h : n = 1 ∨ n = 4) (a : Digits 4) :
    pad (takeAnswer n a) = mask (decide (n = 1)) a := by
  rcases h with rfl | rfl
  · have he : takeAnswer 1 a = (fun i : Fin 1 => a ⟨i.val,by omega⟩) := by
      funext i
      rw [takeAnswer,dif_pos (by omega)]
    rw [he];rfl
  · funext i
    rw [pad,dif_pos i.isLt,takeAnswer,dif_pos i.isLt];rfl

theorem mask_pad {n : ℕ} (h : n = 1 ∨ n = 4) (a : Fin n → Bool) :
    mask (decide (n = 1)) (pad a) = pad a := by
  rw [← pad_take h]
  apply congrArg (@pad n)
  funext i
  simp only [takeAnswer,dif_pos (show i.val < 4 by omega),pad,dif_pos i.isLt]

structure Play (U V : Type) where
  leftDim : ℕ
  rightDim : ℕ
  leftPos : 0 < leftDim
  rightPos : 0 < rightDim
  state : State (Fin leftDim × Fin rightDim)
  first : U → POVM (Fin leftDim) (Digits 4)
  second : V → POVM (Fin rightDim) Bool

variable {T V : Type} {m b : ℕ}

abbrev Physical (T V : Type) (m b : ℕ) := Play (Bus (AKey T b) m) (Bus (Option V) m)

def round (hm : 0 < m) (P : Physical T V m b) (msg : Bus (Msg T V b) m) : ℝ :=
  win P.state (P.first (fun i => (msg i).1)) (P.second (fun i => (msg i).2.1))
    (fun a d => accepts (msg ⟨0,hm⟩).2.2 a d)

end LinearTest.Time.Clock
