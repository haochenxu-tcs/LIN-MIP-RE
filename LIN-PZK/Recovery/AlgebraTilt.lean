import Recovery.AlgebraBoost
import Recovery.AlgebraThreshold

/-! # Finite choices of diagonal weights

Independent integer parameters in a finite cube suffice. At an interior
point, shifting one coordinate multiplies the corresponding block by two.
The trace changes telescope on the cube, with a rank cost on its boundary.
-/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder

variable {n m I : Type} [Fintype n] [DecidableEq n] [Fintype m] [Fintype I] [DecidableEq I]

theorem range_projection (Y : Matrix n m ℂ) :
    ∃ P : Matrix n n ℂ, Projection P ∧ P*Y=Y ∧ ∃ Z : Matrix m n ℂ, Y*Z=P := by
  have hy := posSemidef_self_mul_conjTranspose Y
  let U := hy.isHermitian.eigenvectorUnitary
  let t := hy.isHermitian.eigenvalues
  have he : Y * Yᴴ = diagOp U t := hy.isHermitian.spectral_theorem
  let P := cutProj U (supp t)
  have hp : Projection P := ⟨(cut_herm U _).eq,cut_sq U _⟩
  have h1 : P * (Y*Yᴴ) = Y*Yᴴ := by
    unfold P
    rw [he,cutProj,diagOp,spectral_mul]
    apply congrArg (spectral U)
    funext i
    by_cases h : t i = 0 <;> simp [h,supp]
  have h2 : (1-P)*Y=0 := by
    have ht : (((1-P)*Y)ᴴ)ᴴ * ((1-P)*Y)ᴴ = 0 := by
      rw [conjTranspose_conjTranspose,conjTranspose_mul,← Matrix.mul_assoc,
        Matrix.mul_assoc (1-P) Y Yᴴ,Matrix.sub_mul,Matrix.one_mul,h1,sub_self,Matrix.zero_mul]
    simpa using congrArg conjTranspose (gram_zero ht)
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at h2
  refine ⟨P,hp,h2.symm,Yᴴ * diagOp U (fun i => (t i)⁻¹),?_⟩
  unfold P
  rw [← Matrix.mul_assoc,he,diagOp,diagOp,spectral_mul,cutProj]
  apply congrArg (spectral U)
  funext i
  by_cases h : t i = 0 <;> simp [h,supp]

variable {b : ℕ}

private theorem equidistributed [NeZero b] (i : I) (z : Fin b) (x : ℝ) :
    (b:ℝ) * (∑ a : I → Fin b, if a i = z then x else 0) =
      Fintype.card (I → Fin b) * x := by
  have ht (y : Fin b) :
      (∑ a : I → Fin b, if a i = z then x else 0) =
      (∑ a : I → Fin b, if a i = y then x else 0) := by
    apply Fintype.sum_equiv (Equiv.addRight (Pi.single i (y-z)))
    intro a
    have h : (a + (Pi.single i (y-z) : I → Fin b)) i = y ↔ a i = z := by
      rw [Pi.add_apply,Pi.single_eq_same]
      constructor
      · intro he
        calc a i = (a i + (y-z)) + z - y := by abel
             _ = z := by rw [he];abel
      · intro he;rw [he];abel
    change (if a i = z then x else 0) = (if (a + (Pi.single i (y-z) : I → Fin b)) i = y then x else 0)
    simp only [h]
  calc
    _ = ∑ _y : Fin b, (∑ a : I → Fin b, if a i = z then x else 0) := by simp
    _ = ∑ y : Fin b, (∑ a : I → Fin b, if a i = y then x else 0) :=
      sum_congr rfl fun y _ => ht y
    _ = _ := by rw [sum_comm];simp

def tilt (E : I → Matrix n n ℂ) (a : I → Fin b) :=
  ∑ i, ((2:ℝ) ^ (a i).val) • E i

private theorem tilt_shift (E : I → Matrix n n ℂ) (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (a : I → Fin (b+1))
    (i : I) (ha : a i ≠ Fin.last b) :
    tilt E (a + Pi.single i 1) = (1+E i) * tilt E a := by
  have h : ((a i)+1).val = (a i).val+1 := by
    have hlt : (a i).val < b := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (a i).isLt)
      (fun h => ha (Fin.ext h))
    exact Fin.val_add_one_of_lt hlt
  unfold tilt
  rw [Matrix.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul,Matrix.add_mul,Matrix.one_mul,Pi.add_apply]
  by_cases hji : j = i
  · subst j
    rw [Pi.single_eq_same,h,(he i).square,pow_succ,MulAction.mul_smul,two_smul]
  · rw [Pi.single_eq_of_ne hji,add_zero,ho i j (Ne.symm hji),add_zero]

private theorem grid_bound {b : ℕ} (i : I)
    (F G : (I → Fin (b+1)) → ℝ) (c : ℝ)
    (h : ∀ a : I → Fin (b+1), 3 * F a ≤ 4 * (G (a + Pi.single i 1) - G a) +
      (if a i = Fin.last b then c else 0)) :
    (3 * ((b:ℝ)+1)) * (∑ a : I → Fin (b+1), F a) ≤
      Fintype.card (I → Fin (b+1)) * c := by
  have h0 := sum_le_sum (s:=univ) (fun a _ => h a)
  have hshift : (∑ a : I → Fin (b+1), G (a + Pi.single i 1)) = ∑ a, G a := by
    exact Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : I → Fin (b+1))) G
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,sum_sub_distrib,hshift,
    sub_self,mul_zero,zero_add] at h0
  have hb := equidistributed (I:=I) i (Fin.last b) c
  rw [Nat.cast_succ] at hb
  rw [← hb,mul_comm 3,mul_assoc]
  exact mul_le_mul_of_nonneg_left h0 (by positivity)

theorem choose_tilt (E : I → Matrix n n ℂ) (he : ∀ i, Projection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (hu : ∑ i, E i = 1)
    (Y : Matrix n m ℂ) (b : ℕ) :
    ∃ (a : I → Fin (b+1)) (P : Matrix n n ℂ), Projection P ∧
    P * (tilt E a * Y) = tilt E a * Y ∧ (∃ Z : Matrix m n ℂ, tilt E a * Y * Z = P) ∧
    (3 * ((b:ℝ)+1)) * (∑ i, leakage (E i) P) ≤ 7 * Fintype.card n := by
  choose P hP hY hZ using fun a : I → Fin (b+1) => range_projection (tilt E a * Y)
  have h1 (i : I) (a : I → Fin (b+1)) :
      3 * leakage (E i) (P a) ≤
        4 * ((E i * P (a + Pi.single i 1)).trace.re - (E i * P a).trace.re) +
        (if a i = Fin.last b then 7 * (E i).trace.re else 0) := by
    split
    next h =>
      have hlow : 0 ≤ (E i * P (a + Pi.single i 1)).trace.re := by
        rw [(he i).overlap (hP _)]
        exact sq_nonneg _
      have hpos : 0 ≤ (E i * P a).trace.re := by
        rw [(he i).overlap (hP _)]
        exact sq_nonneg _
      have hhi := (hP a).overlap_le (he i)
      rw [trace_mul_comm] at hhi
      linarith only [hlow,hpos,hhi,leakage_le (he i) (hP a)]
    next h =>
      rw [add_zero]
      apply double_gain (he i) (hP a) (hP _)
      obtain ⟨Z,hz⟩ := hZ a
      rw [← hz,← Matrix.mul_assoc (1+E i) _ Z,← Matrix.mul_assoc (1+E i) _ Y,
        ← tilt_shift E he ho a i h,← Matrix.mul_assoc,hY]
  have h2 (i : I) := grid_bound (b:=b) i
    (fun a => leakage (E i) (P a)) (fun a => (E i * P a).trace.re)
    (7 * (E i).trace.re) (h1 i)
  have h := sum_le_sum (s:=univ) (fun i _ => h2 i)
  rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,← Complex.re_sum,← trace_sum,
    hu,trace_one,Complex.natCast_re,sum_comm] at h
  by_contra! hbad
  have ht : (∑ _a : I → Fin (b+1), 7 * (Fintype.card n : ℝ)) <
      ∑ a : I → Fin (b+1), (3 * ((b:ℝ)+1)) * ∑ i, leakage (E i) (P a) := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    exact fun a _ => hbad a (P a) (hP a) (hY a) (hZ a)
  rw [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum] at ht
  exact (not_lt.mpr h) ht

end LinearTest.Internal.Improvement
