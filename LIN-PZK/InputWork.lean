import InputComputation
import Mathlib.Data.Nat.Size

/-! ## Costed evaluation of the prime-field code

Each call reports its output, the number of arithmetic register instructions
and the maximum operand length in bits. A frame includes the input registers,
the intermediate arithmetic results, the output and every subcall. The local
instruction counts allow for comparisons, branching, copying, counter updates,
addition, multiplication, division and remainder. The final cost weights
each instruction by the square of one plus the peak bit length. This is an
arithmetic cost model, independent of the runtime of Lean's evaluator.
No powering, primality oracle or unbounded search is a single instruction. -/

namespace PZK.Input.Work
open PZK.Address Finset

structure Run where
  out : ℕ
  steps : ℕ
  width : ℕ

def frame (out localSteps : ℕ) (args : List ℕ) (calls : List Run) : Run where
  out := out
  steps := calls.foldr (fun c n => c.steps + n) localSteps
  width := calls.foldr (fun c n => max c.width n)
    ((out :: args).foldr (fun x n => max x.size n) 0)

def Run.charge (r : Run) : ℕ := r.steps * (r.width + 1)^2

private theorem small (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

private theorem prod (x y : ℕ) : (x*y).size ≤ x.size + y.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

private theorem plus (x y : ℕ) : (x+y).size ≤ x.size + y.size + 1 := by
  rw [Nat.size_le, pow_succ, mul_two]
  exact Nat.add_lt_add ((Nat.lt_size_self x).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))) ((Nat.lt_size_self y).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega)))

def power (b : ℕ) : ℕ → Run
  | 0 => frame 1 3 [b,0] []
  | k+1 =>
    let r := power b k
    frame (r.out * b) 5 [b,k+1,k] [r]

theorem power_eq (b k : ℕ) : (power b k).out = b^k := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [power,frame,ih] using (pow_succ b k).symm

theorem power_steps (b k : ℕ) : (power b k).steps ≤ 5*k + 3 := by
  induction k <;> simp only [power,frame,List.foldr_cons,List.foldr_nil] <;> omega

theorem power_width (b k : ℕ) : (power b k).width ≤ (b.size+1)*(k+1) := by
  induction k with
  | zero => simp [power,frame,Nat.size_one]
  | succ k ih =>
    have : (b^k).size ≤ (power b k).width := by
      rw [← power_eq]
      cases k <;> simp [power,frame]
    have hp := prod (b^k) b
    have hk := small (k+1)
    have hk' := small k
    have hmul := Nat.le_mul_of_pos_left (k+1) (show 0 < b.size + 1 by omega)
    simp only [power,frame,List.foldr_cons,List.foldr_nil,max_le_iff,power_eq]
    rw [Nat.mul_succ (b.size + 1) (k+1)]
    omega

/-- Enumerate all insufficient levels up to k. -/
def levels (m : ℕ) : ℕ → Run
  | 0 => frame 0 3 [m,0] []
  | k+1 =>
    let r := levels m k
    let a := 8*(k+1)
    let t := power 2 a
    let w := t.out * a
    frame (if w < 2*m then k+1 else r.out) 12 [m,k+1,k,a,w,2*m,8] [r,t]

theorem levels_eq (m k : ℕ) : (levels m k).out =
    Nat.findGreatest (fun i => 2^(8*i) * (8*i) < 2*m) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [levels,frame,power_eq,ih,Nat.findGreatest_succ]

theorem levels_correct (m : ℕ) : (levels m m).out + 1 = level m := by
  rw [levels_eq]
  exact boundedLevel_eq m

theorem levels_steps (m k : ℕ) : (levels m k).steps ≤ 64*(k+1)^2 := by
  induction k with
  | zero => simp [levels,frame]
  | succ k ih =>
    simp only [levels,frame,List.foldr_cons,List.foldr_nil]
    nlinarith [power_steps 2 (8*(k+1))]

theorem levels_width (m k : ℕ) : (levels m k).width ≤ 64*(m+k+1) := by
  induction k with
  | zero => simp [levels,frame]; have := small m; omega
  | succ k ih =>
    have ho := Nat.findGreatest_le (P := fun i => 2^(8*i) * (8*i) < 2*m) (k+1)
    rw [← levels_eq] at ho
    have hv := small (levels m (k+1)).out
    have ht := power_width 2 (8*(k+1))
    rw [show Nat.size 2 = 2 from Nat.size_pow (n:=1)] at ht
    have hmul := prod (2^(8*(k+1))) (8*(k+1))
    rw [Nat.size_pow] at hmul
    have ha := small (8*(k+1))
    have hm := small m
    have hm' := small (2*m)
    have hk := small k
    have hk' := small (k+1)
    have he := small 8
    simp only [levels,frame,List.foldr_cons,List.foldr_nil,max_le_iff,power_eq] at ho hv ⊢
    omega

/-- Trial division scans possible nontrivial divisors, retaining the last. -/
def bad (n d : ℕ) : Prop := 2 ≤ d ∧ d < n ∧ n % d = 0
instance (n d : ℕ) : Decidable (bad n d) := by unfold bad; infer_instance

def trial (n : ℕ) : ℕ → Run
  | 0 => frame 0 3 [n,0] []
  | d+1 =>
    let r := trial n d
    frame (if bad n (d+1) then d+1 else r.out) 12 [n,d+1,d,n%(d+1),2] [r]

theorem trial_eq (n d : ℕ) : (trial n d).out = Nat.findGreatest (bad n) d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [trial,frame,ih,Nat.findGreatest_succ]

theorem prime_iff (n : ℕ) : (2 ≤ n ∧ (trial n n).out = 0) ↔ n.Prime := by
  rw [trial_eq, Nat.findGreatest_eq_zero_iff, Nat.prime_def_lt']
  exact and_congr_right fun _ => ⟨fun h d hd he hdiv =>
    h (by omega : 0 < d) he.le ⟨hd,he,Nat.mod_eq_zero_of_dvd hdiv⟩,
    fun h d _ _ g => h d g.1 g.2.1 (Nat.dvd_of_mod_eq_zero g.2.2)⟩

theorem trial_steps (n d : ℕ) : (trial n d).steps ≤ 12*d+3 := by
  induction d <;> simp only [trial,frame,List.foldr_cons,List.foldr_nil] <;> omega

theorem trial_width (n d : ℕ) : (trial n d).width ≤ n+d+2 := by
  induction d with
  | zero => simp [trial,frame]; have := small n; omega
  | succ d ih =>
    have ho := Nat.findGreatest_le (P := bad n) (d+1)
    rw [← trial_eq] at ho
    have hv := small (trial n (d+1)).out
    have hn := small n
    have hd := small d
    have hd' := small (d+1)
    have hr := (small (n%(d+1))).trans (Nat.mod_le _ _)
    have h2 := small 2
    simp only [trial,frame,List.foldr_cons,List.foldr_nil,max_le_iff] at ho hv ⊢
    omega

def scan : ℕ → Run
  | 0 => frame 0 3 [0] []
  | n+1 =>
    let r := scan n
    let c := trial (n+1) (n+1)
    frame (if 2 ≤ n+1 ∧ c.out = 0 then n+1 else r.out) 10 [n+1,n,2] [r,c]

theorem scan_eq (n : ℕ) : (scan n).out = Nat.findGreatest Nat.Prime n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [scan,frame,ih,Nat.findGreatest_succ,prime_iff]

theorem scan_steps (n : ℕ) : (scan n).steps ≤ 32*(n+1)^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [scan,frame,List.foldr_cons,List.foldr_nil]
    nlinarith [trial_steps (n+1) (n+1)]

theorem scan_width (n : ℕ) : (scan n).width ≤ 2*n+2 := by
  induction n with
  | zero => simp [scan,frame]
  | succ n ih =>
    have ho := Nat.findGreatest_le (P := Nat.Prime) (n+1)
    rw [← scan_eq] at ho
    have hv := small (scan (n+1)).out
    have hn := small n
    have hn' := small (n+1)
    have ht := trial_width (n+1) (n+1)
    have h2 := small 2
    simp only [scan,frame,List.foldr_cons,List.foldr_nil,max_le_iff] at ho hv ⊢
    omega

/-- A low-end split of the input, followed by one Horner step on the return
path. The product is reduced modulo p at every step. -/
def horner (N p j : ℕ) : ℕ → ℕ → Run
  | 0, E => frame 0 3 [N,p,j,E,0] []
  | k+1, E =>
    let q := E / N
    let d := E % N
    let r := horner N p j k q
    let b := j * r.out
    let z := b + d
    frame (z % p) 12 [N,p,j,E,k+1,k,q,d,b,z] [r]

theorem horner_eq (N p j k E : ℕ) :
    (horner N p j k E).out = Message.evalNat N p k E j := by
  induction k generalizing E with
  | zero => simp [horner,frame,Message.evalNat]
  | succ k ih =>
    have h (i : ℕ) : E/N^(i+1)%N * j^(i+1) = j * (E/N/N^i%N * j^i) := by
      rw [pow_succ', pow_succ', Nat.div_div_eq_div_mul]
      ring
    simp only [horner,frame,ih,Message.evalNat]
    rw [sum_range_succ', pow_zero, pow_zero, Nat.div_one, mul_one]
    simp_rw [h]
    rw [← mul_sum, ← Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_add_mod]

theorem horner_steps (N p j k E : ℕ) :
    (horner N p j k E).steps ≤ 12*k+3 := by
  induction k generalizing E with
  | zero => simp [horner,frame]
  | succ k ih =>
    simp only [horner,frame,List.foldr_cons,List.foldr_nil]
    have := ih (E/N)
    omega

theorem horner_width {N p j k : ℕ} (hp : 0 < p) (hp' : p ≤ 2*N) (hj : j < N)
    (hk : k ≤ N) (E : ℕ) : (horner N p j k E).width ≤ E.size + 5*N+2 := by
  have hN := small N
  have hpw := small p
  have hjw := small j
  induction k generalizing E with
  | zero => simp [horner,frame]; omega
  | succ k ih =>
    have hq := Nat.size_le_size (Nat.div_le_self E N)
    have hd := Nat.size_le_size (Nat.mod_le E N)
    have hr := ih (by omega) (E/N)
    have hk' := small k
    have hk'' := small (k+1)
    have hout : (horner N p j k (E/N)).out < p := by
      rw [horner_eq]; exact Message.evalNat_lt hp _ _ _ _
    have hro := small (horner N p j k (E/N)).out
    have hb := prod j (horner N p j k (E/N)).out
    have hz := plus (j * (horner N p j k (E/N)).out) (E%N)
    have hv := Nat.size_le_size (Nat.mod_le (j * (horner N p j k (E/N)).out + E%N) p)
    simp only [horner,frame,List.foldr_cons,List.foldr_nil,max_le_iff]
    omega

/-- Compute either the radix (factor 1) or the count (factor 8). -/
def param (m f : ℕ) : Run :=
  let r := levels m m
  let k := r.out+1
  let a := power 2 (f*k)
  frame a.out 8 [m,f,k,f*k,2] [r,a]

theorem param_eq (m f : ℕ) : (param m f).out = 2^(f * level m) := by
  simp only [param,frame,power_eq,levels_correct]

theorem param_side (m : ℕ) : (param m 1).out = side m := by
  rw [param_eq,one_mul]; rfl

theorem param_count (m : ℕ) : (param m 8).out = count m := param_eq _ _

theorem param_steps (m : ℕ) {f : ℕ} (hf : f ≤ 8) :
    (param m f).steps ≤ 128*(m+1)^2 := by
  have h := Nat.mul_le_mul hf (level_upper m)
  simp only [param,frame,List.foldr_cons,List.foldr_nil,levels_correct]
  have hm : m+1 ≤ (m+1)^2 := Nat.le_pow (by decide)
  have := levels_steps m m
  have := power_steps 2 (f * level m)
  omega

theorem param_width (m : ℕ) {f : ℕ} (hf : f ≤ 8) :
    (param m f).width ≤ 128*(m+1) := by
  have h := Nat.mul_le_mul hf (level_upper m)
  have ht := levels_width m m
  have hp := power_width 2 (f * level m)
  rw [show Nat.size 2 = 2 from Nat.size_pow (n:=1)] at hp
  have hm := small m
  have hf' := small f
  have hl := (small (level m)).trans (level_upper m)
  have hx := small (f * level m)
  have h2 := small 2
  simp only [param,frame,List.foldr_cons,List.foldr_nil,levels_correct,power_eq,
    Nat.size_pow,max_le_iff]
  omega

def evalN (N E j : ℕ) : Run :=
  let p := scan (2*N)
  let v := horner N p.out j (N/2) E
  frame v.out 8 [N,E,j,2*N,N/2,2] [p,v]

theorem evalN_eq (N E j : ℕ) :
    (evalN N E j).out = Message.evalNat N (modulus N) (N/2) E j := by
  simp only [evalN,frame,horner_eq,scan_eq,modulus]

theorem evalN_lt {N : ℕ} (hN : 0 < N) (E j : ℕ) : (evalN N E j).out < 2*N := by
  obtain ⟨hp,_,hu⟩ := modulus_spec hN
  rw [evalN_eq]
  exact (Message.evalNat_lt hp.pos _ _ _ _).trans_le hu

theorem evalN_steps (N E j : ℕ) : (evalN N E j).steps ≤ 160*(N+1)^2 := by
  simp only [evalN,frame,List.foldr_cons,List.foldr_nil]
  have := scan_steps (2*N)
  have := horner_steps N (scan (2*N)).out j (N/2) E
  nlinarith [Nat.div_le_self N 2]

theorem evalN_width {N j : ℕ} (hj : j < N) (E : ℕ) :
    (evalN N E j).width ≤ E.size + 5*N + 2 := by
  obtain ⟨hp,_,hu⟩ := modulus_spec (show 0 < N by omega)
  have he : (scan (2*N)).out = modulus N := scan_eq _
  have hv := horner_width hp.pos hu hj (Nat.div_le_self N 2) E
  have hs := scan_width (2*N)
  have hn := small N
  have hj' := small j
  have hd := (small (N/2)).trans (Nat.div_le_self _ _)
  have h2 := small 2
  have ht := small (2*N)
  have hw := (small (evalN N E j).out).trans (evalN_lt (by omega) E j).le
  simp only [evalN,frame,List.foldr_cons,List.foldr_nil,max_le_iff,he] at hw ⊢
  omega

/-- Linear bound on N, including the two shortest input lengths. -/
theorem count_upper (m : ℕ) : count m ≤ 1024*(m+1) := by
  by_cases hm : 2 ≤ m
  · have h : (count m : ℝ) ≤ 1024*(m : ℝ) :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (bits_one (count_bound m))).trans
        (capacity_upper hm)
    have hn : count m ≤ 1024*m := by exact_mod_cast h
    omega
  · have h : level m ≤ 1 := minimal le_rfl (by norm_num; omega)
    have e : level m = 1 := le_antisymm h (first m)
    rw [count,e]
    norm_num
    omega

def compute (m E j : ℕ) : Run :=
  let N := param m 8
  let v := evalN N.out E j
  frame v.out 4 [m,E,j,8] [N,v]

theorem compute_eq (m E j : ℕ) :
    (compute m E j).out = symbol (side m) E j := by
  simp only [compute,frame,param_count,evalN_eq,count_eq,symbol]

theorem compute_steps (m E j : ℕ) :
    (compute m E j).steps ≤ 170000000*(m+1)^2 := by
  have h1 := param_steps m (f:=8) le_rfl
  have h2 := evalN_steps (count m) E j
  have hN : count m + 1 ≤ 1025*(m+1) := by have := count_upper m; omega
  have hb := Nat.pow_le_pow_left hN 2
  rw [mul_pow] at hb
  have hm : 1 ≤ (m+1)^2 := Nat.pow_pos (by omega)
  simp only [compute,frame,param_count,List.foldr_cons,List.foldr_nil]
  omega

theorem compute_width {m E j : ℕ} (hE : E < 2^m) (hj : j < count m) :
    (compute m E j).width ≤ 5200*(m+1) := by
  have hN := count_upper m
  have hE' := Nat.size_le.mpr hE
  have hm := small m
  have hj' := small j
  have h8 := small 8
  have h1 := param_width m (f:=8) le_rfl
  have h2 := evalN_width hj E
  have h3 := (small (evalN (count m) E j).out).trans (evalN_lt (by omega) E j).le
  simp only [compute,frame,param_count,List.foldr_cons,List.foldr_nil,max_le_iff]
  omega

end PZK.Input.Work
