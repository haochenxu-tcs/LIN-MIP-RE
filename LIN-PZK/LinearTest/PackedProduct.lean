import LinearTest.PackedSmall
import LinearTest.PackMul

/-!
# Diophantine characterization of coordinatewise multiplication

The second operand is expanded with stride n+1. Reduction modulo b^n−1
recovers its ordinary packing and uniquely determines this expansion
under the data-bit bound. The selected diagonal products have stride
n+2 and can be compared directly to the output modulo b^(n+1)−1.
-/
namespace LinearTest.DPRM
open Dioph Finset

/-- Compress a packing of stride m+1 by reducing modulo b^m−1. -/
theorem sparse_mod (n m : ℕ) {b : ℕ} (hb : 1 < b) (x : ℕ → ℕ) :
    pack n (b^(m+1)) x ≡ pack n b x [MOD b^m - 1] := by
  have hm : b^m ≡ 1 [MOD b^m - 1] :=
    ((Nat.modEq_iff_dvd' (one_le_pow₀ hb.le)).mpr (dvd_refl _)).symm
  have hs : b^(m+1) ≡ b [MOD b^m - 1] := by
    rw [pow_succ]
    simpa only [one_mul] using hm.mul_right b
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [pack_succ, pack_succ]
    exact ih.add ((hs.pow n).mul_left _)

private theorem strict_pack {n b c : ℕ} (hc : c < b) (hb : 1 < b)
    (x : ℕ → ℕ) (hx : ∀ i < n+1, x i < c) : pack (n+1) b x < b^(n+1) - 1 := by
  have ht := pack_lt (n := n) (x := fun i => x (i+1)) hb
    (fun i hi => (hx (i+1) (Nat.succ_lt_succ hi)).trans hc)
  have hu := Nat.mul_le_mul_left b ht
  rw [Nat.mul_succ] at hu
  rw [pack_cons, pow_succ']
  have hh := hx 0 (Nat.zero_lt_succ _)
  omega

private theorem pack_unique {n b c : ℕ} (hc : c < b) (hb : 1 < b)
    (x y : ℕ → ℕ) (hx : ∀ i < n, x i < c) (hy : ∀ i < n, y i < c)
    (he : pack n b x ≡ pack n b y [MOD b^n - 1]) :
    ∀ i < n, x i = y i := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.ModEq, Nat.mod_eq_of_lt (strict_pack hc hb x hx),
      Nat.mod_eq_of_lt (strict_pack hc hb y hy)] at he
    intro i hi
    rw [← digit_pack hb (x := x) (fun j hj => (hx j hj).trans hc) hi,
      he, digit_pack hb (x := y) (fun j hj => (hy j hj).trans hc) hi]

private theorem sparse_fits {n k Y : ℕ} :
    Fits n (base k^(n+1)) (2^k) Y ↔
      Y < (base k^(n+1))^n ∧ ∀ i < n, digit (base k^(n+1)) Y i < 2^k := by
  have hm : 0 < (k+k+1) * (n+1) := Nat.mul_pos (by omega) (by omega)
  have he : base k^(n+1) = 2^((k+k+1) * (n+1)) := (pow_mul _ _ _).symm
  apply fits_iff he (k := k) rfl hm
  rw [he]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

/-- The stride n+1 witness is uniquely encoded, also for empty tuples. -/
theorem sparse_iff {n k y Y : ℕ} (hy : Small n k y) :
    Fits n (base k^(n+1)) (2^k) Y ∧ Y ≡ y [MOD base k^n - 1] ↔
      Y = pack n (base k^(n+1)) (digit (base k) y) := by
  obtain ⟨hy,hd⟩ := small_iff.mp hy
  let b := base k
  let B := b^(n+1)
  have hb : 1 < b := base_gt _
  have hB : 1 < B := Nat.one_lt_pow (by omega) hb
  have hk : 2^k < b := base_big _
  have hkb : 2^k < B := hk.trans_le (by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < b)
      (show 1 ≤ n+1 by omega))
  have he : pack n b (digit b y) = y := pack_digit hb hy
  rw [sparse_fits]
  constructor
  · rintro ⟨⟨hu,hv⟩,hm⟩
    have hs := sparse_mod n n hb (digit B Y)
    rw [pack_digit hB hu] at hs
    have hm' : pack n b (digit B Y) ≡ pack n b (digit b y) [MOD b^n - 1] := by
      rw [he]
      exact hs.symm.trans hm
    have eq := pack_unique hk hb _ _ hv hd hm'
    refine (pack_digit hB hu).symm.trans ?_
    exact sum_congr rfl fun i hi => by rw [eq i (mem_range.mp hi)]
  · rintro rfl
    have hlt (i) (hi : i < n) : digit b y i < B := (hd i hi).trans hkb
    refine ⟨⟨pack_lt hB hlt, fun i hi => ?_⟩, ?_⟩
    · rw [digit_pack hB hlt hi]
      exact hd i hi
    · simpa only [he] using sparse_mod n n hb (digit b y)

private theorem product_check {n k x y z : ℕ}
    (hx : Small n k x) (hy : Small n k y) (hz : Small n k z) :
    let b := base k
    ((x * pack n (b^(n+1)) (digit b y)) &&& ((b-1)*ones n (b^(n+2))) ≡
      z [MOD b^(n+1) - 1]) ↔ Product n k x y z := by
  let b := base k
  have hb : 1 < b := base_gt _
  obtain ⟨hx,hd⟩ := small_iff.mp hx
  obtain ⟨_,he⟩ := small_iff.mp hy
  have hz' := (small_iff.mp hz).1
  let u (i : ℕ) := digit b x i * digit b y i
  have hu (i) (hi : i < n) : u i < b := by
    refine (Nat.mul_le_mul (hd i hi).le (he i hi).le).trans_lt ?_
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have hm : (x * pack n (b^(n+1)) (digit b y)) &&& ((b-1)*ones n (b^(n+2))) =
      pack n (b^(n+2)) u := by
    have h := pack_mul (x := digit b x) (y := digit b y) hd he
    change (pack n b (digit b x) * _) &&& _ = _ at h
    rw [pack_digit hb hx] at h
    exact h
  dsimp only
  rw [hm]
  have hs := sparse_mod n (n+1) hb u
  constructor
  · intro hc
    have hcmp := hs.symm.trans hc
    have hB : b^n ≤ b^(n+1)-1 := Nat.le_sub_one_of_lt
      (Nat.pow_lt_pow_right hb (Nat.lt_succ_self _))
    rw [Nat.ModEq, Nat.mod_eq_of_lt ((pack_lt hb hu).trans_le hB),
      Nat.mod_eq_of_lt (hz'.trans_le hB)] at hcmp
    intro i hi
    rw [← hcmp]
    exact digit_pack hb hu hi
  · intro hp
    have heq : pack n b u = z := by
      refine Eq.trans ?_ (pack_digit hb hz')
      exact sum_congr rfl fun i hi => by rw [show u i = digit b z i from (hp i (mem_range.mp hi)).symm]
    rwa [heq] at hs

private def witness (n k x y z Y : ℕ) : Prop :=
  let b := base k
  (Fits n (b^(n+1)) (2^k) Y ∧ Y ≡ y [MOD b^n - 1]) ∧
    (x * Y) &&& ((b-1) * ones n (b^(n+2))) ≡ z [MOD b^(n+1) - 1]

private theorem product_iff {n k x y z : ℕ} (hx : Small n k x) (hy : Small n k y)
    (hz : Small n k z) : (∃ Y, witness n k x y z Y) ↔ Product n k x y z := by
  simp only [witness,sparse_iff hy,exists_eq_left]
  exact product_check hx hy hz

variable {α : Type} {n k x y z Y : (α → ℕ) → ℕ}

private theorem witness_dioph (hn : DiophFn n) (hk : DiophFn k)
    (hx : DiophFn x) (hy : DiophFn y) (hz : DiophFn z) (hY : DiophFn Y) :
    Dioph (fun a => witness (n a) (k a) (x a) (y a) (z a) (Y a)) := by
  have db := base_dioph hk
  have dB := pow_dioph db (add_dioph hn (const_dioph 1))
  have dC := pow_dioph db (add_dioph hn (const_dioph 2))
  have ds := fits_dioph hn dB (pow_dioph (const_dioph 2) hk) hY
    (fun a => Nat.one_lt_pow (Nat.succ_ne_zero (n a)) (base_gt (k a)))
  have dm := modEq_dioph hY hy (sub_dioph (pow_dioph db hn) (const_dioph 1))
  have dc := ones_dioph hn dC
    (fun a => Nat.one_lt_pow (Nat.succ_ne_zero (n a+1)) (base_gt (k a)))
  have dd := land_dioph (mul_dioph hx hY) (mul_dioph (sub_dioph db (const_dioph 1)) dc)
  exact (ds.inter dm).inter (modEq_dioph dd hz (sub_dioph dB (const_dioph 1)))

/-- Simultaneous multiplication in all n blocks, including the data bounds. -/
theorem product_dioph (hn : DiophFn n) (hk : DiophFn k) (hx : DiophFn x)
    (hy : DiophFn y) (hz : DiophFn z) :
    Dioph (fun v => Small (n v) (k v) (x v) ∧ Small (n v) (k v) (y v) ∧
      Small (n v) (k v) (z v) ∧ Product (n v) (k v) (x v) (y v) (z v)) := by
  have dw : Dioph (fun v => ∃ Y, witness (n v) (k v) (x v) (y v) (z v) Y) :=
    ex1_dioph (witness_dioph (reindex_diophFn some hn) (reindex_diophFn some hk)
      (reindex_diophFn some hx) (reindex_diophFn some hy) (reindex_diophFn some hz)
      (proj_dioph none))
  apply Dioph.ext ((small_dioph hn hk hx).inter
    ((small_dioph hn hk hy).inter ((small_dioph hn hk hz).inter dw)))
  intro v
  exact and_congr_right fun u => and_congr_right fun w => and_congr_right fun t =>
    product_iff u w t

end LinearTest.DPRM
