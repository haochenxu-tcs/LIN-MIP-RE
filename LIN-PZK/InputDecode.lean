import AddressDigits
import Carry

/-!
## Simultaneous decoding of positions and symbols (§3.4)

No independence between the seventeen digits is used. For each position digit
we transfer the error bound by exact uniformity. The symbol digits retain their
individual laws. The union bound also includes failure of the local certificate.
-/
namespace PZK.Input
open PZK.AddressDigits PZK.Carry Finset
open scoped BigOperators Classical

private theorem all_miss {X : Type} [Fintype X] (A : X → Prop) :
    miss (∀ i, A i) ≤ ∑ i, miss (A i) := by
  by_cases h : ∀ i, A i
  · simpa only [miss,if_pos h] using
      (sum_nonneg (s := univ) (fun i _ => miss_nonneg (A i)))
  · obtain ⟨i,hi⟩ := not_forall.mp h
    calc
      _ = miss (A i) := by simp [miss,h,hi]
      _ ≤ _ := single_le_sum (fun j _ => miss_nonneg (A j)) (mem_univ i)

private theorem three_miss (P Q R : Prop) :
    miss (P ∧ Q ∧ R) ≤ miss P + miss Q + miss R := by
  by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;>
    norm_num [miss,hp,hq,hr]

private theorem union_bound {Ω : Type} [Fintype Ω] {m : ℕ} (A : Ω → Fin m → Prop)
    (h : ∀ i, (𝔼 j, miss (A j i)) ≤ 1 / 1000) :
    (𝔼 j, miss (∀ i, A j i)) ≤ (m : ℝ) * (1 / 1000) := by
  apply (expect_le_expect (s := univ) (fun j _ => all_miss (A j))).trans
  rw [expect_sum_comm]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => h i)

private theorem majority {N : ℕ} [NeZero N] (P : Fin N → Prop) [DecidablePred P]
    (h : (𝔼 j, miss (P j)) < 1 / 2) : (univ.filter P).card > N / 2 := by
  have he : (𝔼 j, if P j then (1 : ℝ) else 0) + (𝔼 j, miss (P j)) = 1 := by
    rw [← expect_add_distrib]
    have eq (j) : (if P j then (1 : ℝ) else 0) + miss (P j) = 1 := by
      by_cases hp : P j <;> simp [miss,hp]
    simp only [eq,Fintype.expect_const]
  have hm : 1 / 2 < 𝔼 j, if P j then (1 : ℝ) else 0 := by linarith
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, sum_boole] at hm
  have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hc := (lt_div_iff₀ hN).mp hm
  have hc' : N < 2 * (univ.filter P).card := by
    exact_mod_cast (show (N : ℝ) < 2 * (univ.filter P).card by linarith)
  omega

theorem many_digits {L : ℕ} [NeZero L] {m : ℕ} (hm : m ≤ 9)
    (s : Fin (L^8) → Fin m → ZMod L) (P : Fin (L^8) → Prop)
    (z : ZMod L → ℝ) (d : ℝ)
    (hp : (𝔼 j, miss (P j)) ≤ 1 / 1000)
    (hdigit : digitError z d id ≤ 1 / 1000)
    (hsym : ∀ i : Fin m, digitError z d (fun j => s j i) ≤ 1 / 1000) :
    (univ.filter (fun j => P j ∧
      (∀ i, z (digit j i) = d * (digit j i).val) ∧
      (∀ i, z (s j i) = d * (s j i).val))).card
      > L^8 / 2 := by
  let A (j : Fin (L^8)) (i : Fin 8) := z (digit j i) = d * (digit j i).val
  let B (j : Fin (L^8)) (i : Fin m) :=
    z (s j i) = d * (s j i).val
  have ha := union_bound A (fun i =>
    (uniform i (fun a : ZMod L => miss (z a = d * a.val))).trans_le hdigit)
  have hb := union_bound B hsym
  apply majority
  apply (expect_le_expect (s := univ)
    (fun j _ => three_miss (P j) (∀ i, A j i) (∀ i, B j i))).trans_lt
  rw [expect_add_distrib,expect_add_distrib]
  have hm' : (m : ℝ) ≤ 9 := by exact_mod_cast hm
  norm_num at ha
  linarith

theorem many {L : ℕ} [NeZero L] (s : Fin (L^8) → ℕ) (P : Fin (L^8) → Prop)
    (z : ZMod L → ℝ) (d : ℝ)
    (hp : (𝔼 j, miss (P j)) ≤ 1 / 1000)
    (hdigit : digitError z d id ≤ 1 / 1000)
    (hsym : ∀ i : Fin 9, digitError z d (fun j => symbolDigit (L:=L) (s j) i) ≤ 1 / 1000) :
    (univ.filter (fun j => P j ∧
      (∀ i, z (digit j i) = d * (digit j i).val) ∧
      (∀ i, z (symbolDigit (L:=L) (s j) i) = d * (symbolDigit (L:=L) (s j) i).val))).card
      > L^8 / 2 :=
  many_digits (m := 9) le_rfl (fun j => symbolDigit (L:=L) (s j)) P z d hp hdigit hsym

end PZK.Input
