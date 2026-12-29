import AddressSize
import MessageCode

/-! Integer capacity of equation (9), and (23) specialized to that choice. -/

noncomputable section
namespace PZK.Message
open PZK.Address Finset

theorem count_even (m : ℕ) : 2 ∣ count m := by
  apply dvd_pow_self
  have := first m
  omega

theorem capacity (m : ℕ) : 2^m ≤ (count m)^(count m/2) := by
  have hx := enough m
  have h : m ≤ 8 * level m * (count m / 2) := by
    have hm : count m * (8 * level m) = 2 * (8 * level m * (count m / 2)) := by
      rw [mul_comm (8 * level m), ← mul_assoc 2 (count m / 2), Nat.mul_div_cancel' (count_even m)]
    rw [hm] at hx
    omega
  calc
    2^m ≤ 2^(8 * level m * (count m / 2)) := Nat.pow_le_pow_right (by decide) h
    _ = (count m)^(count m/2) := pow_mul _ _ _

theorem side_power (m : ℕ) : ∃ d : ℕ, 0 < d ∧ side m = 2^d :=
  ⟨level m, first m, rfl⟩

theorem input_bound {m E : ℕ} (hE : E < 2^m) :
    E < ((side m)^8)^((side m)^8/2) := by
  rw [← count_eq]
  exact lt_of_lt_of_le hE (capacity m)

theorem bind_input {m Y E : ℕ} (hY : Y < (count m)^(count m/2)) (hE : E < 2^m)
    (s : Finset (Fin ((side m)^8))) (hmany : count m/2 ≤ s.card)
    (hs : ∀ j ∈ s, code (side m) (side_power m) Y j = code (side m) (side_power m) E j) :
    Y = E := by
  rw [count_eq] at hY hmany
  exact bind_on (side m) (side_power m) hY (input_bound hE) s hmany hs

end PZK.Message
