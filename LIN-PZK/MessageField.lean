import MessagePolynomial
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot

/-! The field presentation of §3.1. The candidate number lists the coefficients
below the leading 1 in binary, most significant coefficient first in comparisons.
The coordinate indexed by i always represents the coefficient of X^i. -/

noncomputable section
namespace PZK.Message

open Polynomial Finset

def bitVector (n : ℕ) : Fin (2^n) ≃ (Fin n → ZMod 2) :=
  Equiv.ofBijective (fun a i => (digit 2 a.val i.val : ZMod 2)) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Fintype.card_fun, ZMod.card]⟩
    intro a b h
    apply Fin.ext
    apply digits_ext a.isLt b.isLt
    intro i hi
    have eq := congrArg ZMod.val (congrFun h ⟨i,hi⟩)
    have ha : digit 2 a.val i < 2 := Nat.mod_lt _ (by decide)
    have hb : digit 2 b.val i < 2 := Nat.mod_lt _ (by decide)
    exact (ZMod.val_natCast_of_lt ha).symm.trans (eq.trans (ZMod.val_natCast_of_lt hb))

/-- The lower n bits of a give the coefficients of degrees 0 through n-1. -/
def candidate (n a : ℕ) : (ZMod 2)[X] :=
  X^n + poly (fun b : Fin 2 => (b.val : ZMod 2)) n a

theorem candidate_coeff (n a i : ℕ) :
    (candidate n a).coeff i = (if i = n then 1 else 0) +
      (if i < n then (digit 2 a i : ZMod 2) else 0) := by
  rw [candidate, coeff_add, coeff_X_pow, poly_coeff]
  rfl

@[simp] theorem candidate_degree (n a : ℕ) : (candidate n a).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [candidate_coeff, hi.ne', not_lt_of_ge hi.le]
  · simp [candidate_coeff]

theorem candidate_monic (n a : ℕ) : (candidate n a).Monic := by
  change (candidate n a).coeff (candidate n a).natDegree = 1
  simp [candidate_coeff]

theorem candidate_inj {n a b : ℕ} (ha : a < 2^n) (hb : b < 2^n)
    (heq : candidate n a = candidate n b) : a = b := by
  have ev : bitVector n ⟨a,ha⟩ = bitVector n ⟨b,hb⟩ := by
    funext i
    have h := congrArg (fun p : (ZMod 2)[X] => p.coeff i.val) heq
    simp only [candidate_coeff, if_neg i.isLt.ne, if_pos i.isLt, zero_add] at h
    exact h
  exact congrArg Fin.val ((bitVector n).injective ev)

theorem candidate_surj (n : ℕ) {p : (ZMod 2)[X]} (hm : p.Monic) (hd : p.natDegree = n) :
    ∃ a < 2^n, candidate n a = p := by
  obtain ⟨a, ha⟩ := (bitVector n).surjective (fun i => p.coeff i.val)
  refine ⟨a.val, a.isLt, ?_⟩
  ext i
  rw [candidate_coeff]
  rcases lt_trichotomy i n with hi | hi | hi
  · rw [if_neg hi.ne, if_pos hi, zero_add]
    exact congrFun ha ⟨i,hi⟩
  · subst i
    simp [← hd, hm.coeff_natDegree]
  · rw [if_neg hi.ne', if_neg (not_lt_of_ge hi.le), zero_add,
        coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]

/-- The bounded test for irreducibility uses only monic divisors up to n/2. -/
theorem candidate_test {n : ℕ} (hn : 0 < n) (a : ℕ) :
    Irreducible (candidate n a) ↔
      ∀ d ∈ Ioc 0 (n/2), ∀ b < 2^d, ¬ candidate d b ∣ candidate n a := by
  have hne : candidate n a ≠ 1 := by
    intro eq
    apply hn.ne'
    rw [← candidate_degree n a, eq, natDegree_one]
  rw [(candidate_monic n a).irreducible_iff_lt_natDegree_lt hne, candidate_degree]
  constructor
  · intro h d hd b _
    exact h _ (candidate_monic d b) (by simpa using hd)
  · intro h q hm hd
    obtain ⟨b,hb,eq⟩ := candidate_surj q.natDegree hm rfl
    rw [← eq]
    exact h q.natDegree hd b hb

theorem exists_candidate {n : ℕ} (hn : 0 < n) :
    ∃ a < 2^n, Irreducible (candidate n a) := by
  let b := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 n)
  have hi : IsIntegral (ZMod 2) b.gen := Algebra.IsIntegral.isIntegral _
  have hd : (minpoly (ZMod 2) b.gen).natDegree = n :=
    b.natDegree_minpoly.trans (b.finrank.symm.trans (GaloisField.finrank 2 hn.ne'))
  obtain ⟨a,ha,eq⟩ := candidate_surj n (minpoly.monic hi) hd
  exact ⟨a,ha,eq.symm ▸ minpoly.irreducible hi⟩

open scoped Classical in
def firstIndex (n : ℕ) (hn : 0 < n) : ℕ := Nat.find (exists_candidate hn)

open scoped Classical in
theorem firstIndex_spec (n : ℕ) (hn : 0 < n) :
    firstIndex n hn < 2^n ∧ Irreducible (candidate n (firstIndex n hn)) :=
  Nat.find_spec (exists_candidate hn)

open scoped Classical in
theorem firstIndex_le (n : ℕ) (hn : 0 < n) {a : ℕ} (ha : a < 2^n)
    (hirr : Irreducible (candidate n a)) : firstIndex n hn ≤ a :=
  Nat.find_min' (exists_candidate hn) ⟨ha,hirr⟩

def modulus (n : ℕ) (hn : 0 < n) : (ZMod 2)[X] := candidate n (firstIndex n hn)

instance modulus_irreducible (n : ℕ) (hn : 0 < n) : Fact (Irreducible (modulus n hn)) :=
  ⟨(firstIndex_spec n hn).2⟩

theorem modulus_monic (n : ℕ) (hn : 0 < n) : (modulus n hn).Monic :=
  candidate_monic _ _

theorem modulus_degree (n : ℕ) (hn : 0 < n) : (modulus n hn).natDegree = n :=
  candidate_degree _ _

abbrev BinaryField (n : ℕ) (hn : 0 < n) := AdjoinRoot (modulus n hn)

/-- The ordered polynomial basis in the quotient by the first irreducible. -/
def powers (n : ℕ) (hn : 0 < n) : Basis (Fin n) (ZMod 2) (BinaryField n hn) :=
  (AdjoinRoot.powerBasis' (modulus_monic n hn)).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis'_dim _).trans (modulus_degree n hn)))

theorem powers_apply (n : ℕ) (hn : 0 < n) (i : Fin n) :
    powers n hn i = AdjoinRoot.root (modulus n hn) ^ i.val := by
  rw [powers, Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  rfl

def iota (n : ℕ) (hn : 0 < n) : Fin (2^n) ≃ BinaryField n hn :=
  (bitVector n).trans (powers n hn).equivFun.symm.toEquiv

theorem iota_apply (n : ℕ) (hn : 0 < n) (a : Fin (2^n)) :
    iota n hn a = ∑ i : Fin n, (digit 2 a.val i.val : ZMod 2) •
      (AdjoinRoot.root (modulus n hn) ^ i.val) := by
  change (powers n hn).equivFun.symm (bitVector n a) = _
  rw [Basis.equivFun_symm_apply]
  exact sum_congr rfl fun i _ => congrArg ((bitVector n a i) • ·) (powers_apply n hn i)

end PZK.Message
