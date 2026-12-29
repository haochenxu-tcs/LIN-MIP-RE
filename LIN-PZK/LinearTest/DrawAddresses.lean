import LinearTest.DrawNames
import LinearTest.TestCoverage

/-! # The five possible external addresses of a non-table test (P §6)
Two independent m-bit addresses are followed by an arbitrary tape.
Every source word may reuse any address arbitrarily, omit any address,
or use no external letters. Zero offsets have no external letter. -/
noncomputable section
namespace LinearTest.Draw
open Finset Parity Test
open scoped BigOperators Classical

variable {m t : ℕ}

def site (E a b : Residue m) (j : Fin 5) : Residue m :=
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => a + b
  | 3 => a + 1
  | _ => a + E

def locate (E : Residue m) (j : Fin 5) (z : Bits (m+(m+t))) : Residue m :=
  let x := divide m (m+t) z
  let y := divide m t x.2
  site E (address m x.1) (address m y.1) j

def pool (E : Residue m) (j : Fin 5) (z : Bits (m+(m+t))) : Option (GroupAt m) :=
  if locate E j z = 0 then none else some (offset (locate E j z))

theorem divide_law {a b : ℕ} (f : Bits a → Bits b → ℝ) :
    (𝔼 z, f (divide a b z).1 (divide a b z).2) = 𝔼 x, 𝔼 y, f x y := by
  refine (Fintype.expect_equiv (divide a b) _
    (fun p => f p.1 p.2) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ,expect_product]

theorem site_mean (E : Residue m) (j : Fin 5) (f : Residue m → ℝ) :
    (𝔼 a, 𝔼 b, f (site E (address m a) (address m b) j)) = 𝔼 a, f a := by
  have hu : (𝔼 a, f (address m a)) = 𝔼 a, f a :=
    Fintype.expect_equiv (address m) _ _ (fun _ => rfl)
  have hc : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
  rcases hc j with rfl|rfl|rfl|rfl|rfl
  · change (𝔼 a, 𝔼 _b : Bits m, f (address m a)) = _
    simp only [Fintype.expect_const,hu]
  · change (𝔼 _a : Bits m, 𝔼 b, f (address m b)) = _
    simp only [Fintype.expect_const,hu]
  · exact address_sum f
  · change (𝔼 a, 𝔼 _b : Bits m, f (address m a + 1)) = _
    simp only [Fintype.expect_const,address_shift]
  · change (𝔼 a, 𝔼 _b : Bits m, f (address m a + E)) = _
    simp only [Fintype.expect_const,address_shift]

theorem locate_law (E : Residue m) (j : Fin 5) (f : Residue m → ℝ) :
    (𝔼 z : Bits (m+(m+t)), f (locate E j z)) = 𝔼 a, f a := by
  have hu (a : Bits m) :
      (𝔼 y : Bits (m+t), f (site E (address m a) (address m (divide m t y).1) j)) =
        𝔼 b, f (site E (address m a) (address m b) j) := by
    rw [divide_law (fun (b : Bits m) (_ : Bits t) =>
      f (site E (address m a) (address m b) j))]
    simp only [Fintype.expect_const]
  refine (divide_law (fun (a : Bits m) (y : Bits (m+t)) =>
    f (site E (address m a) (address m (divide m t y).1) j))).trans ?_
  simp only [hu,site_mean]

theorem offset_law (f : GroupAt m → ℝ) :
    (𝔼 a, f (offset a)) = 𝔼 b : Bits m, f (generator m ^ (slot m b).val) := by
  let e : Bits m ≃ Residue m := ((slot m).trans (Flat.bitsEquiv m).symm).trans (address m)
  symm
  apply Fintype.expect_equiv e
  intro b
  rw [generator_pow]
  have he : e b = ((slot m b).val : Residue m) := by
    change ((Flat.bitsEquiv m ((Flat.bitsEquiv m).symm (slot m b))).val : Residue m) = _
    rw [Equiv.apply_symm_apply]
  rw [he]

theorem pool_le (E : Residue m) (j : Fin 5) (h : GroupAt m) :
    (𝔼 z : Bits (m+(m+t)), if pool E j z = some h then (1:ℝ) else 0) ≤
      powerLaw m (generator m) h := by
  have he := locate_law (t := t) E j (fun a => if offset a = h then (1:ℝ) else 0)
  rw [offset_law (fun g => if g = h then (1:ℝ) else 0)] at he
  refine le_trans ?_ (le_of_eq he)
  apply expect_le_expect
  intro z _
  unfold pool
  split
  · simp;split <;> norm_num
  · simp

variable {I : Type}

/-- A syntactic check on the unexpanded source words only. -/
def UsesSites (E : Residue m) (v : Bits (m+(m+t)) → Test (Label I m)) : Prop :=
  ∀ z, ∀ w ∈ reads (fun _ => true) (v z), ∀ a ∈ w,
    ∀ h, parse a.1 = some h → ∃ j, pool E j z = some h

theorem site_occurrence {n L : ℕ} (E : Residue m)
    (v : Bits (m+(m+t)) → Test (Label I m)) (hn : ∀ z, Bounded n L (v z))
    (hc : UsesSites E v) (p : ℕ) [Fact p.Prime] (y : I) (h : GroupAt m) :
    Test.occurrence parse p (.inl y) v h ≤
      ((bound p n L : ℝ) * 5) * ∑ j, laws m j h := by
  have hu : powerLaw m (generator m) h ≤ ∑ j, laws m j h :=
    single_le_sum (f := fun j => laws m j h) (fun j _ => firstLaw_nn _ _ _ _ j h)
      (mem_univ (.inl true : TestIndex))
  have ho := Test.occurrence_bound (y := Sum.inl y) p parse (pool E)
    (fun _ => powerLaw m (generator m)) rfl hn hc (pool_le E) h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at ho
  rw [← mul_assoc] at ho
  exact ho.trans (mul_le_mul_of_nonneg_left hu (by positivity))

end LinearTest.Draw
