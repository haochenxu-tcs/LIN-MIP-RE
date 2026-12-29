import LinearTest.DrawEuclid
import LinearTest.DrawLift
import LinearTest.DrawBits

/-! # Fixed generators and cyclic offsets in the external chart (P, G)
Twelve signed elementary generators are represented using four bits.
All of them occur, and they generate SL₃(ℤ). -/
noncomputable section
namespace LinearTest.Draw
open Matrix Parity
open scoped MatrixGroups Matrix

section
variable {R : Type} [CommRing R] {i j : Fin 3}

def shear (h : i ≠ j) (x : R) : SL(3,R) :=
  ⟨transvection i j x,det_transvection_of_ne _ _ h _⟩

theorem shear_add (h : i ≠ j) (x y : R) :
    shear h x * shear h y = shear h (x+y) :=
  Subtype.ext (transvection_mul_transvection_same _ _ h _ _)

theorem shear_zero (h : i ≠ j) : shear h (0:R) = 1 :=
  Subtype.ext (transvection_zero i j)

theorem shear_inv (h : i ≠ j) (x : R) : (shear h x)⁻¹ = shear h (-x) := by
  have he : shear h x * shear h (-x) = 1 := by rw [shear_add,add_neg_cancel,shear_zero]
  exact inv_eq_of_mul_eq_one_right he

theorem shear_pow (h : i ≠ j) (n : ℕ) : shear h (1:R) ^ n = shear h (n:R) := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,shear_zero]
  | succ n ih => rw [pow_succ,ih,shear_add,Nat.cast_succ]

theorem shear_injective (h : i ≠ j) : Function.Injective (shear (R := R) h) := by
  intro x y he
  have hij := congrArg (fun A : SL(3,R) => A.val i j) he
  simpa [shear,transvection,Matrix.one_apply,stdBasisMatrix,h] using hij

end

def indices (k : Fin 16) : Fin 3 × Fin 3 :=
  match k.val % 8 with
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (1,0)
  | 3 => (1,2)
  | 4 => (2,0)
  | _ => (2,1)

theorem indices_ne : ∀ k, (indices k).1 ≠ (indices k).2 := by decide

theorem indices_hit : ∀ i j : Fin 3, i ≠ j → ∀ d : Bool,
    ∃ k : Fin 16, indices k = (i,j) ∧ decide (k.val < 8) = d := by decide

def sign (k : Fin 16) : ℤ := if decide (k.val < 8) then 1 else -1

def choose (z : Bits 4) : Gamma :=
  let k := Flat.bitsEquiv 4 z
  shear (indices_ne k) (sign k)

theorem choose_mem {i j : Fin 3} (h : i ≠ j) (d : Bool) :
    shear h (if d then (1:ℤ) else -1) ∈ Set.range choose := by
  obtain ⟨k,hk,hd⟩ := indices_hit i j h d
  refine ⟨(Flat.bitsEquiv 4).symm k,?_⟩
  apply Subtype.ext
  simp only [choose,Equiv.apply_symm_apply,shear,sign,hk,hd]

theorem choose_symmetric (x : Gamma) (h : x ∈ Set.range choose) : x⁻¹ ∈ Set.range choose := by
  obtain ⟨z,rfl⟩ := h
  let k := Flat.bitsEquiv 4 z
  change (shear (indices_ne k) (sign k))⁻¹ ∈ Set.range choose
  rw [shear_inv]
  unfold sign
  split
  · exact choose_mem _ false
  · rw [neg_neg]
    exact choose_mem _ true

theorem choose_shear {i j : Fin 3} (h : i ≠ j) (x : ℤ) :
    shear h x ∈ Subgroup.closure (Set.range choose) := by
  have h1 : shear h (1:ℤ) ∈ Subgroup.closure (Set.range choose) :=
    Subgroup.subset_closure (choose_mem h true)
  have hn (n : ℕ) : shear h (n:ℤ) ∈ Subgroup.closure (Set.range choose) := by
    rw [← shear_pow]
    exact Subgroup.pow_mem _ h1 _
  cases x with
  | ofNat n => exact hn n
  | negSucc n =>
    rw [Int.negSucc_eq,← Nat.cast_succ,← shear_inv]
    exact Subgroup.inv_mem _ (hn _)

theorem choose_generates : Subgroup.closure (Set.range choose) = ⊤ := by
  let H := Subgroup.closure (Set.range choose)
  let P : Mat ℤ → Prop := fun A => ∃ x ∈ H, x.val = A
  have base : P 1 := ⟨1,H.one_mem,rfl⟩
  have step (i j : Fin 3) (h : i ≠ j) (c : ℤ) (M : Mat ℤ) (hp : P (transvection i j c * M)) :
      P M := by
    obtain ⟨x,hx,he⟩ := hp
    refine ⟨shear h (-c) * x,H.mul_mem (choose_shear _ _) hx,?_⟩
    change transvection i j (-c) * x.val = _
    rw [he,← mul_assoc,transvection_mul_transvection_same _ _ h,neg_add_cancel,
      transvection_zero,one_mul]
  apply H.eq_top_iff'.mpr
  intro x
  obtain ⟨y,hy,he⟩ := elementary_integer P base step x.val x.property
  exact (Subtype.ext he : y = x) ▸ hy

section
variable {m : ℕ}

def offset (a : Residue m) : GroupAt m := shear (i := 0) (j := 1) (by decide) a

def generator (m : ℕ) : GroupAt m := offset 1

theorem offset_mul (x y : Residue m) : offset x * offset y = offset (x+y) :=
  shear_add _ x y

theorem offset_injective : Function.Injective (@offset m) := shear_injective (by decide)

theorem generator_pow (n : ℕ) : generator m ^ n = offset n := shear_pow _ n

theorem generator_zmod (a : Residue m) : generator m ^ a.val = offset a := by
  rw [generator_pow,ZMod.natCast_zmod_val]

theorem generator_period (n : ℕ) : generator m ^ n = 1 ↔ 2^m ∣ n := by
  rw [generator_pow,← show offset (0 : Residue m) = 1 from shear_zero _,
    offset_injective.eq_iff,ZMod.natCast_zmod_eq_zero_iff_dvd]

theorem generator_order (m : ℕ) : orderOf (generator m) = 2^m := by
  rw [orderOf_eq_iff (by positivity)]
  refine ⟨(generator_period _).mpr dvd_rfl,?_⟩
  intro n hn hp he
  exact (not_le_of_gt hn) (Nat.le_of_dvd hp ((generator_period n).mp he))

end
end LinearTest.Draw
