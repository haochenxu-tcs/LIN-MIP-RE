import Driver
import ResampleGame

/-!
# A unary implementation of the resampling table

At most one row per old tape has to be stored. Row comparisons and copies
are charged a width `w`, a bound on their digit cost. The remaining numbers
are unary counters, including the quotient and the remainder in division.
This keeps even the intermediate products polynomially bounded in the size
of the old enumeration. The error and distribution lemmas can therefore use
the extensional `lookup`, with no oracle for the support or its weights.
-/

namespace PZK.ResampleList
open Binary
variable {R : Type*} [DecidableEq R]

theorem dedup_bound (xs : List R) : xs.dedup.length ≤ xs.length :=
  xs.dedup_sublist.length_le

private theorem clog_bound (n : ℕ) : Nat.clog 2 n ≤ n :=
  (Nat.le_pow_iff_clog_le (by decide : 1 < (2 : ℕ))).mp (Nat.lt_two_pow_self.le)

private theorem power_bound (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2*n + 1 := by
  cases h : Nat.clog 2 n with
  | zero => simp
  | succ k =>
    have hk : ¬ n ≤ 2^k := fun he =>
      Nat.not_succ_le_self k (h.symm.le.trans ((Nat.le_pow_iff_clog_le (by decide : 1 < (2 : ℕ))).mp he))
    rw [pow_succ]
    omega

theorem scale_bound (xs : List R) : scale xs ≤ 2*xs.length + 1 :=
  (power_bound _).trans (by have := dedup_bound xs; omega)

theorem bits_bound (xs : List R) : bits xs ≤ xs.length + 1 :=
  Nat.succ_le_succ ((clog_bound _).trans (dedup_bound xs))

theorem slots_bound (xs : List R) : 2 ^ bits xs ≤ 4*xs.length + 2 := by
  rw [slots]
  have := scale_bound xs
  omega

/-- One comparison with the target and at most one doubling per round. -/
def doubling (target : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | k+1 =>
    let p := doubling target k
    if target ≤ p.2 then p else (p.1+1,p.2+p.2)

theorem doubling_eq (n k : ℕ) :
    doubling n k = (min k (Nat.clog 2 n),2 ^ min k (Nat.clog 2 n)) := by
  induction k with
  | zero => simp [doubling]
  | succ k ih =>
    rw [doubling,ih]
    by_cases h : Nat.clog 2 n ≤ k
    · rw [min_eq_right h,min_eq_right (h.trans (Nat.le_succ _))]
      exact if_pos (Nat.le_pow_clog (by decide) _)
    · have h' : ¬ n ≤ 2^k := fun he =>
        h ((Nat.le_pow_iff_clog_le (by decide : 1 < (2 : ℕ))).mp he)
      rw [min_eq_left (by omega : k ≤ Nat.clog 2 n),
          min_eq_left (by omega : k+1 ≤ Nat.clog 2 n)]
      simp [h',pow_succ,mul_two]

theorem doubling_end (n : ℕ) :
    doubling n n = (Nat.clog 2 n,2 ^ Nat.clog 2 n) := by
  rw [doubling_eq,min_eq_right (clog_bound n)]

theorem doubling_size (n k : ℕ) : (doubling n k).2 ≤ 2*n+1 := by
  rw [doubling_eq]
  exact (Nat.pow_le_pow_right (by decide) (min_le_right _ _)).trans (power_bound _)

/-- Count one complete block each time a running remainder reaches the divisor. -/
def blocks (d : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let p := blocks d n
    if p.2 + 1 = d then (p.1+1,0) else (p.1,p.2+1)

private theorem blocks_inv (d : ℕ) (hd : 0 < d) (n : ℕ) :
    (blocks d n).2 + d * (blocks d n).1 = n ∧ (blocks d n).2 < d := by
  induction n with
  | zero => simp [blocks,hd]
  | succ n ih =>
    rw [blocks]
    split <;> simp only [Nat.mul_succ] <;> omega

theorem blocks_eq (d n : ℕ) : (blocks d n).1 = n / d := by
  by_cases hd : 0 < d
  · exact ((Nat.div_mod_unique hd).mpr (blocks_inv d hd n)).1.symm
  · have h : d = 0 := by omega
    subst d
    induction n with
    | zero => rfl
    | succ n ih => simpa [blocks] using ih

/-- Repeated unary addition, charging one traversal of the multiplicand
for each tick of the multiplier. -/
def times (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => times a i + a

theorem times_eq (a b : ℕ) : times a b = a*b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [times,ih,Nat.mul_succ]

def countScan (w : ℕ) (r : R) : List R → ℕ × ℕ
  | [] => (0,1)
  | a :: xs =>
    let p := countScan w r xs
    (p.1 + (if a = r then 1 else 0),p.2+w+3)

def scanCost (n w : ℕ) := 1 + n*(w+3)

theorem countScan_eq (w : ℕ) (r : R) (xs : List R) :
    countScan w r xs = (xs.count r,scanCost xs.length w) := by
  induction xs with
  | nil => simp [countScan,scanCost]
  | cons a xs ih =>
    simp only [countScan,ih,List.count_cons,beq_iff_eq,List.length_cons,scanCost,Nat.succ_mul]
    congr 1
    omega

/-- A second scan on each tail detects whether to retain its preceding cell. -/
def unique (w : ℕ) : List R → List R × ℕ
  | [] => ([],1)
  | a :: xs =>
    let p := unique w xs
    let c := countScan w a xs
    (if c.1 = 0 then a :: p.1 else p.1, p.2+c.2+w+4)

theorem unique_eq (w : ℕ) (xs : List R) : (unique w xs).1 = xs.dedup := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [unique,ih,countScan_eq,List.count_eq_zero]
    by_cases h : a ∈ xs
    · rw [if_neg (not_not.mpr h),List.dedup_cons_of_mem h]
    · rw [if_pos h,List.dedup_cons_of_not_mem h]

def uniqueCost (n w : ℕ) := 1 + n*(scanCost n w + w + 4)

theorem unique_le (w : ℕ) (xs : List R) : (unique w xs).2 ≤ uniqueCost xs.length w := by
  induction xs with
  | nil => simp [unique,uniqueCost]
  | cons a xs ih =>
    simp only [unique,countScan_eq,List.length_cons]
    unfold uniqueCost at *
    rw [Nat.succ_mul]
    have he : scanCost xs.length w ≤ scanCost (xs.length+1) w := by
      unfold scanCost
      gcongr
      omega
    have h := Nat.mul_le_mul_left xs.length
      (show scanCost xs.length w + w + 4 ≤ scanCost (xs.length+1) w + w + 4 by omega)
    omega

/-- Charge separately for counting occurrences, forming a scaled count,
adding the rounding offset, doing unary division and copying output rows. -/
def rowCost (n w t c num q : ℕ) :=
  scanCost n w + (t+3)*(c+1) + (n+3) + (num+1)*(n+5) + (q+1)*(w+4)

def emit (w t n : ℕ) (xs : List R) : List R → List R × ℕ
  | [] => ([],1)
  | a :: rs =>
    let p := emit w t n xs rs
    let c := countScan w a xs
    let num := times t c.1 + (n-1)
    let q := (blocks n num).1
    (List.replicate q a ++ p.1,
      p.2 + (c.2 + (t+3)*(c.1+1) + (n+3) + (num+1)*(n+5) + (q+1)*(w+4)))

theorem emit_eq (w : ℕ) (xs rs : List R) :
    (emit w (scale xs) xs.length xs rs).1 =
      rs.flatMap fun a => List.replicate (copies xs a) a := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    simp only [emit,countScan_eq,times_eq,blocks_eq,List.flatMap_cons,ih,copies]

def capacity (n : ℕ) := (2*n+1)*n + n

def rowMax (n w : ℕ) := rowCost n w (2*n+1) n (capacity n) (capacity n)

theorem emit_le (w : ℕ) (xs rs : List R) :
    (emit w (scale xs) xs.length xs rs).2 ≤ 1 + rs.length * rowMax xs.length w := by
  induction rs with
  | nil => simp [emit]
  | cons a rs ih =>
    simp only [emit,countScan_eq,times_eq,blocks_eq,List.length_cons]
    rw [Nat.succ_mul rs.length,← add_assoc 1]
    apply Nat.add_le_add ih
    have hs := scale_bound xs
    have hc : xs.count a ≤ xs.length := List.count_le_length
    let num := scale xs * xs.count a + (xs.length-1)
    have hn : num ≤ capacity xs.length := Nat.add_le_add (Nat.mul_le_mul hs hc) (Nat.sub_le _ _)
    have hq : num / xs.length ≤ capacity xs.length := (Nat.div_le_self _ _).trans hn
    change rowCost xs.length w (scale xs) (xs.count a) num (num / xs.length) ≤ _
    unfold rowMax rowCost
    gcongr

/-- The bit count and expanded table, together with the cost of constructing
them. The first two linear scans read the old and distinct list lengths.
Each of the doubling passes has unary operands at most `2*m+1`. -/
def prepare (w : ℕ) (xs : List R) : (ℕ × List R) × ℕ :=
  let u := unique w xs
  let m := u.1.length
  let p := doubling m m
  let r := emit w p.2 xs.length xs u.1
  ((p.1+1,r.1),u.2 + (xs.length+1)*(w+3) + (m+1)*(8*m+w+12) + r.2)

theorem prepare_eq (w : ℕ) (xs : List R) :
    (prepare w xs).1 = (bits xs,packed xs) := by
  simp only [prepare,unique_eq,doubling_end]
  exact Prod.ext rfl (emit_eq w xs xs.dedup)

def prepareCost (n w : ℕ) :=
  uniqueCost n w + (n+1)*(w+3) + (n+1)*(8*n+w+12) + (1+n*rowMax n w)

theorem prepare_le (w : ℕ) (xs : List R) :
    (prepare w xs).2 ≤ prepareCost xs.length w := by
  simp only [prepare,unique_eq,doubling_end]
  have hd := dedup_bound xs
  unfold prepareCost
  apply Nat.add_le_add
  · have hu := unique_le w xs
    gcongr
  · exact (emit_le w xs xs.dedup).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _)

/-- A list walk that returns the padding row after the last populated slot. -/
def selectRow (w : ℕ) (z : R) : List R → ℕ → R × ℕ
  | [], _ => (z,w+2)
  | a :: _, 0 => (a,w+2)
  | _ :: xs, j+1 =>
    let p := selectRow w z xs j
    (p.1,p.2+w+3)

omit [DecidableEq R] in
theorem selectRow_eq (w : ℕ) (z : R) (xs : List R) (j : ℕ) :
    (selectRow w z xs j).1 = xs[j]?.getD z ∧ (selectRow w z xs j).2 ≤ (j+1)*(w+3) := by
  induction j generalizing xs with
  | zero => cases xs <;> simp [selectRow]
  | succ j ih =>
    cases xs with
    | nil =>
      simp only [selectRow,List.getElem?_nil,Option.getD_none,true_and,Nat.succ_mul]
      omega
    | cons a ys =>
      simp only [selectRow,List.getElem?_cons_succ]
      rw [Nat.succ_mul]
      constructor
      · exact (ih ys).1
      · have := (ih ys).2
        omega

/-- Resample at a given unary index. -/
def timed (w : ℕ) (xs : List R) (z : R) (j : ℕ) : R × ℕ :=
  let p := prepare w xs
  let r := selectRow w z p.1.2 j
  (r.1,p.2+r.2)

theorem timed_eq (w : ℕ) (xs : List R) (z : R) (j : ℕ) :
    (timed w xs z j).1 = lookup xs z j := by
  simp only [timed,prepare_eq]
  exact (selectRow_eq w z (packed xs) j).1

def budget (n w : ℕ) := prepareCost n w + (4*n+2)*(w+3)

theorem timed_le (w : ℕ) (xs : List R) (z : R) (j : ℕ) (hj : j < 2 ^ bits xs) :
    (timed w xs z j).2 ≤ budget xs.length w :=
  Nat.add_le_add (prepare_le w xs)
    ((selectRow_eq w z _ j).2.trans (Nat.mul_le_mul_right _ (hj.trans_le (slots_bound xs))))

/-- Convert a binary tape to a unary counter, paying for doubling at every bit. -/
def decode : B → ℕ × ℕ
  | [] => (0,1)
  | a :: t =>
    let p := decode t
    (a.toNat + (p.1 + p.1),p.2 + (2*p.1+4))

theorem decode_eq (t : B) :
    (decode t).1 = val t ∧ (decode t).2 ≤ (t.length+1)*(2^t.length+4) := by
  induction t with
  | nil => simp [decode,val]
  | cons a t ih =>
    simp only [decode,ih.1,val,List.length_cons]
    constructor
    · rw [two_mul]
    · have hv := val_lt t
      have hs : 2^t.length+4 ≤ 2^(t.length+1)+4 := by rw [pow_succ]; omega
      have h := ih.2.trans (Nat.mul_le_mul_left _ hs)
      rw [Nat.succ_mul (t.length+1),pow_succ] at *
      omega

/-- Everything after the old rows have been enumerated, on the new random bits. -/
def run (w : ℕ) (xs : List R) (z : R) (t : B) : R × ℕ :=
  let j := decode t
  let p := timed w xs z j.1
  (p.1,j.2+p.2)

def clock (n w : ℕ) := (n+2)*(4*n+2+4) + budget n w

theorem run_eq (w : ℕ) (xs : List R) (z : R) (t : B) :
    (run w xs z t).1 = lookup xs z (val t) := by
  simp only [run,(decode_eq t).1,timed_eq]

theorem run_le (w : ℕ) (xs : List R) (z : R) (t : B) (ht : t.length = bits xs) :
    (run w xs z t).2 ≤ clock xs.length w := by
  apply Nat.add_le_add
  · refine (decode_eq t).2.trans ?_
    rw [ht]
    exact Nat.mul_le_mul (Nat.succ_le_succ (bits_bound xs))
      (Nat.add_le_add_right (slots_bound xs) _)
  · apply timed_le
    rw [(decode_eq t).1,← ht]
    exact val_lt t

private theorem bounded_mul {f g : Word → ℕ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun x => f x * g x) := by
  obtain ⟨C,d,hf⟩ := hf
  obtain ⟨K,e,hg⟩ := hg
  refine ⟨C*K,d+e,fun x => ?_⟩
  rw [pow_add]
  exact (Nat.mul_le_mul (hf x) (hg x)).trans_eq (by ring)

theorem clock_bounded {N W : Word → ℕ} (hn : Bounded N) (hw : Bounded W) :
    Bounded (fun x => clock (N x) (W x)) := by
  have hc (k : ℕ) : Bounded (fun _ => k) := ⟨k,0,fun _ => by simp⟩
  have hs := (hn.scale 2).add (hc 1)
  have ht := (hn.scale 4).add (hc 2)
  have hm := (bounded_mul hs hn).add hn
  have hscan := (hc 1).add (bounded_mul hn (hw.add (hc 3)))
  have hu := (hc 1).add (bounded_mul hn ((hscan.add hw).add (hc 4)))
  have hr := (((hscan.add (bounded_mul (hs.add (hc 3)) (hn.add (hc 1)))).add
    (hn.add (hc 3))).add (bounded_mul (hm.add (hc 1)) (hn.add (hc 5)))).add
      (bounded_mul (hm.add (hc 1)) (hw.add (hc 4)))
  have hp := ((hu.add (bounded_mul (hn.add (hc 1)) (hw.add (hc 3)))).add
    (bounded_mul (hn.add (hc 1)) (((hn.scale 8).add hw).add (hc 12)))).add
      ((hc 1).add (bounded_mul hn hr))
  exact (bounded_mul (hn.add (hc 2)) (ht.add (hc 4))).add
    (hp.add (bounded_mul ht (hw.add (hc 3))))

theorem polynomial {X : Word → List R} {W : Word → ℕ}
    (hn : Bounded (fun x => (X x).length)) (hw : Bounded W) :
    ∃ C D : ℕ, ∀ x z t, t.length = bits (X x) →
      (run (W x) (X x) z t).2 ≤ C*(x.length+1)^D := by
  obtain ⟨C,D,h⟩ := clock_bounded hn hw
  exact ⟨C,D,fun x z t ht => (run_le (W x) (X x) z t ht).trans (h x)⟩

end PZK.ResampleList

theorem PZK.ResampleList.val_eq (t : Binary.B) :
    Binary.val t = (BitVec.ofBoolListLE t).toNat := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [Binary.val,BitVec.ofBoolListLE,BitVec.toNat_concat,ih]
    omega

namespace PZK.ResampleGame
open LinearTest.Game

theorem run_draw (G : LCS) (w : ℕ) (t : Fin (game G).tape → Bool) :
    (ResampleList.run w (rows G) (initial G) (List.ofFn t)).1 = (game G).draw t := by
  rw [ResampleList.run_eq,ResampleList.val_eq]
  rfl

theorem run_cost (G : LCS) (w : ℕ) (t : Fin (game G).tape → Bool) :
    (ResampleList.run w (rows G) (initial G) (List.ofFn t)).2 ≤
      ResampleList.clock (2 ^ G.tape) w := by
  rw [← rows_length]
  exact ResampleList.run_le _ _ _ _ List.length_ofFn

end PZK.ResampleGame
