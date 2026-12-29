import LinearTest.DrawLaw
import LinearTest.BitTable
import LinearTest.Sampling

/-! # Exact fair tapes for one and two external draws in P §6 -/
noncomputable section
namespace LinearTest.Draw
open Matrix Finset Parity
open scoped MatrixGroups Matrix BigOperators Classical

variable {m : ℕ}

def address (m : ℕ) : Bits m ≃ Residue m :=
  (Flat.bitsEquiv m).trans
    { toFun := fun k => (k.val : Residue m)
      invFun := fun r => ⟨r.val,r.val_lt⟩
      left_inv := fun k => Fin.ext (ZMod.val_cast_of_lt k.isLt)
      right_inv := fun r => ZMod.natCast_zmod_val r }

theorem address_bit (b : Bits m) (k : Fin m) : (address m b).val.testBit k.val = b k := by
  change ((↑(Flat.bitsEquiv m b).val : Residue m).val).testBit k.val = b k
  rw [ZMod.val_cast_of_lt (Flat.bitsEquiv m b).isLt]
  exact Flat.bitsEquiv_apply b k

def index (m : ℕ) : ((Fin 3 × Fin 3) × Fin m) ≃ Fin (9*m) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

def digits (b : Bits (9*m)) : Mat (Residue m) :=
  Matrix.of (fun i j => address m fun k => b (index m ((i,j),k)))

theorem digits_bit (b : Bits (9*m)) (i j : Fin 3) (k : Fin m) :
    (digits b i j).val.testBit k.val = b (index m ((i,j),k)) :=
  address_bit _ _

theorem bijective_digits (m : ℕ) : Function.Bijective (@digits m) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · intro a b hab
    funext l
    obtain ⟨⟨⟨i,j⟩,k⟩,rfl⟩ := (index m).surjective l
    rw [← digits_bit a i j k,← digits_bit b i j k,hab]
  · rw [bit_card]
    change 2 ^ (9*m) = Fintype.card (Fin 3 → Fin 3 → ZMod (2^m))
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul,← pow_mul]
    congr 1
    omega

def draw (b : Bits (9*m)) : Option (GroupAt m) := sample (digits b)

theorem draw_law (hm : 0 < m) (f : GroupAt m → ℝ) :
    (𝔼 b, (draw b).elim 0 f) = 21 / 64 * (𝔼 g, f g) :=
  (Fintype.expect_equiv (Equiv.ofBijective _ (bijective_digits m)) _
    (fun A => (sample A).elim 0 f) (fun _ => rfl)).trans (matrix_law hm f)

theorem draw_success (hm : 0 < m) :
    (𝔼 b : Bits (9*m), if (draw b).isSome then (1:ℝ) else 0) = 21/64 := by
  have h := draw_law hm (fun _ => 1)
  rw [Fintype.expect_const,mul_one] at h
  refine Eq.trans ?_ h
  apply expect_congr rfl
  intro b _
  cases draw b <;> rfl

theorem draw_point (hm : 0 < m) (g : GroupAt m) :
    (𝔼 b : Bits (9*m), if draw b = some g then (1:ℝ) else 0) =
      21/64 * (1/Fintype.card (GroupAt m)) := by
  have h := draw_law hm (fun y => if y = g then 1 else 0)
  rw [Fintype.expect_eq_sum_div_card (fun y : GroupAt m => if y = g then (1:ℝ) else 0)] at h
  simp only [sum_ite_eq',mem_univ,if_true] at h
  refine Eq.trans ?_ h
  apply expect_congr rfl
  intro b _
  cases draw b <;> simp

theorem pair_law (hm : 0 < m) (f : GroupAt m → GroupAt m → ℝ) :
    (𝔼 b : Bits (9*m), 𝔼 d : Bits (9*m), (draw b).elim 0
      (fun g => (draw d).elim 0 (f g))) = (21/64)^2 * (𝔼 g, 𝔼 h, f g h) := by
  have he (b : Bits (9*m)) :
      (𝔼 d : Bits (9*m), (draw b).elim 0 (fun g => (draw d).elim 0 (f g))) =
      21/64 * (draw b).elim 0 (fun g => 𝔼 h, f g h) := by
    cases draw b with
    | none => simp
    | some g => exact draw_law hm (f g)
  simp only [he,← mul_expect, draw_law hm]
  ring

theorem address_shift (c : Residue m) (f : Residue m → ℝ) :
    (𝔼 b, f (address m b + c)) = 𝔼 i, f i :=
  Fintype.expect_equiv ((address m).trans (Equiv.addRight c)) _ _ (fun _ => rfl)

theorem address_sum (f : Residue m → ℝ) :
    (𝔼 b, 𝔼 d, f (address m b + address m d)) = 𝔼 i, f i := by
  rw [expect_comm]
  simp only [address_shift,Fintype.expect_const]

end LinearTest.Draw
