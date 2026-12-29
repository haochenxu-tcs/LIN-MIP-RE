import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! A fixed syntax for computation relative to the source row sampler.
    A program has two integer arguments. An oracle answers queries about
    the *input* sampler only, never about transformed rows or their names.
    No information about the input length is built into the program. -/

namespace PZK.LastMile

structure Oracle where
  N : ℕ
  single : ℕ → Bool
  rhs : ℕ → Bool
  sameRow : ℕ → ℕ → Bool
  samePort : ℕ → ℕ → Bool

inductive Op
  | add | mul | div | mod | pair | low | high | eq | lt | sameRow | samePort

inductive Term
  | a | b | lit (n : ℕ)
  | bin (op : Op) (x y : Term)
  | single (x : Term)
  | rhs (x : Term)
  | branch (k : ℕ) (x : Term) (cases : Fin (k+1) → Term)
  | last (k : ℕ) (test arg : Term)

def Op.eval (o : Oracle) (a b : ℕ) : Op → ℕ
  | .add => a+b
  | .mul => a*b
  | .div => a/b
  | .mod => a%b
  | .pair => Nat.pair a b
  | .low => min a b
  | .high => max a b
  | .eq => (decide (a = b)).toNat
  | .lt => (decide (a < b)).toNat
  | .sameRow => (o.sameRow a b).toNat
  | .samePort => (o.samePort a b).toNat

/- The second component counts arithmetic or oracle instructions with
   an extra linear allowance for the register values. In particular it
   dominates every operand, result and loop counter. -/
def scan (f : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n+1 =>
    let r := scan f n
    let y := f n
    (if y.1 = 1 then n else r.1, r.2 + y.2 + (n+1))

def Term.run (o : Oracle) (a b : ℕ) : Term → ℕ × ℕ
  | .a => (a,a+1)
  | .b => (b,b+1)
  | .lit n => (n,n+1)
  | .bin op x y =>
    let p := x.run o a b
    let q := y.run o a b
    let z := op.eval o p.1 q.1
    (z, p.2+q.2+z+1)
  | .single x =>
    let p := x.run o a b
    ((o.single p.1).toNat,p.2+2)
  | .rhs x =>
    let p := x.run o a b
    ((o.rhs p.1).toNat,p.2+2)
  | .branch k x cases =>
    let p := x.run o a b
    let r := (cases ⟨p.1%(k+1),Nat.mod_lt _ (by omega)⟩).run o a b
    (r.1,p.2+r.2+(k+1))
  | .last k test arg =>
    let p := arg.run o a b
    let r := scan (fun i => test.run o i p.1) (k*o.N)
    (r.1,p.2+r.2+k*o.N+1)

def Term.eval (o : Oracle) (a b : ℕ) (e : Term) := (e.run o a b).1

theorem scan_bound (f : ℕ → ℕ × ℕ) (n : ℕ) :
    (scan f n).1 ≤ n ∧ n ≤ (scan f n).2 := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    simp only [scan]
    split <;> omega

theorem scan_time (f : ℕ → ℕ × ℕ) (n m : ℕ) (h : ∀ i, i < n → (f i).2 ≤ m) :
    (scan f n).2 ≤ 1+n*(m+n) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    have hi := ih (fun i hi => h i (by omega))
    simp only [scan]
    nlinarith [h n (Nat.lt_succ_self _)]

theorem Term.value_le (o : Oracle) (a b : ℕ) (e : Term) :
    e.eval o a b ≤ (e.run o a b).2 := by
  unfold eval
  induction e generalizing a b with
  | branch k x cases _ ih =>
    simp only [run]
    exact le_trans (ih _ a b) ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  | last k test arg _ _ =>
    simp only [run]
    exact (scan_bound _ _).1.trans ((Nat.le_add_left _ _).trans (Nat.le_succ _))
  | single x _ =>
    simp only [run]
    cases o.single (x.run o a b).1 <;> simp
  | rhs x _ =>
    simp only [run]
    cases o.rhs (x.run o a b).1 <;> simp
  | _ => simp only [run]; omega

def Small (f : ℕ → ℕ) : Prop := ∃ C D : ℕ, ∀ n, f n ≤ C*(n+1)^D

theorem Small.lit (k : ℕ) : Small (fun _ => k) := ⟨k,0,by simp⟩

theorem Small.add {f g : ℕ → ℕ} (hf : Small f) (hg : Small g) :
    Small (fun i => f i + g i) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  refine ⟨a+c,b+d,fun i => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((h i).trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))
    ((k i).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))

theorem Small.mul {f g : ℕ → ℕ} (hf : Small f) (hg : Small g) :
    Small (fun i => f i * g i) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  refine ⟨a*c,b+d,fun i => ?_⟩
  rw [Nat.pow_add,mul_mul_mul_comm]
  exact Nat.mul_le_mul (h i) (k i)

theorem Small.finite {n : ℕ} (f : Fin n → ℕ → ℕ) (h : ∀ i, Small (f i)) :
    ∃ q, Small q ∧ ∀ i j, f i j ≤ q j := by
  induction n with
  | zero => exact ⟨_,lit 0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨q,hq,u⟩ := ih (fun i => f i.succ) (fun i => h i.succ)
    refine ⟨_,(h 0).add hq,fun i j => ?_⟩
    exact Fin.cases (Nat.le_add_right _ _) (fun k => (u k j).trans (Nat.le_add_left _ _)) i

theorem Op.bound (o : Oracle) (x y : ℕ) (op : Op) :
    op.eval o x y ≤ (x+y+1)*(x+y+1) := by
  have hb (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  cases op <;> simp only [Op.eval]
  · nlinarith
  · nlinarith
  · nlinarith [Nat.div_le_self x y]
  · nlinarith [Nat.mod_le x y]
  · unfold Nat.pair
    split <;> nlinarith
  · nlinarith [min_le_left x y]
  · rw [max_le_iff]; constructor <;> nlinarith
  all_goals exact (hb _).trans (by nlinarith)


/-- A single polynomial for a whole term, independent of the data and
    the answers of the source oracle. The induction allows polynomially
    enlarged parameters on entry into a nested search. -/
theorem Term.bound (e : Term) (z : ℕ → ℕ) (hz : Small z) :
    ∃ p, Small p ∧ ∀ (n : ℕ) (o : Oracle) (a b : ℕ),
      o.N ≤ z n → a ≤ z n → b ≤ z n → (e.run o a b).2 ≤ p n := by
  induction e generalizing z with
  | a => exact ⟨_,hz.add (.lit 1),fun _ _ _ _ _ h _ => Nat.succ_le_succ h⟩
  | b => exact ⟨_,hz.add (.lit 1),fun _ _ _ _ _ _ h => Nat.succ_le_succ h⟩
  | lit k => exact ⟨_,.lit (k+1),fun _ _ _ _ _ _ _ => le_rfl⟩
  | single x ih | rhs x ih =>
    obtain ⟨p,hp,h⟩ := ih z hz
    exact ⟨_,hp.add (.lit 2),fun n o a b u v w => Nat.add_le_add_right (h n o a b u v w) _⟩
  | bin op x y ih ik =>
    obtain ⟨p,hp,h⟩ := ih z hz
    obtain ⟨q,hq,k⟩ := ik z hz
    have hs := (hp.add hq).add (.lit 1)
    refine ⟨_,((hp.add hq).add (hs.mul hs)).add (.lit 1),fun n o a b u v w => ?_⟩
    have hx := h n o a b u v w
    have hy := k n o a b u v w
    have hv := Nat.succ_le_succ (Nat.add_le_add
      ((x.value_le o a b).trans hx) ((y.value_le o a b).trans hy))
    exact Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add hx hy)
      ((op.bound o _ _).trans (Nat.mul_le_mul hv hv)))
  | branch k x cases ih ik =>
    obtain ⟨p,hp,h⟩ := ih z hz
    choose q hq hq' using fun i => ik i z hz
    obtain ⟨r,hr,g⟩ := Small.finite q hq
    refine ⟨_,(hp.add hr).add (.lit (k+1)),fun n o a b u v w => ?_⟩
    simp only [run]
    exact Nat.add_le_add_right (Nat.add_le_add (h n o a b u v w)
      ((hq' _ n o a b u v w).trans (g _ _))) _
  | last k test arg ih ik =>
    obtain ⟨p,hp,h⟩ := ik z hz
    have hs := (Small.lit k).mul hz
    obtain ⟨q,hq,hq'⟩ := ih _ ((hz.add hp).add hs)
    have ht := (Small.lit 1).add (hs.mul (hq.add hs))
    refine ⟨_,((hp.add ht).add hs).add (.lit 1),fun n o a b u v w => ?_⟩
    have h₁ := h n o a b u v w
    have h₂ := (arg.value_le o a b).trans h₁
    have hr := Nat.mul_le_mul_left k u
    have hs' := scan_time (fun i => test.run o i (arg.eval o a b)) (k*o.N) (q n)
      (fun i hi => hq' n o _ _ (by omega) (by omega) (by omega))
    exact Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add h₁
      (hs'.trans (Nat.add_le_add_left
        (Nat.mul_le_mul hr (Nat.add_le_add_left hr _)) _))) hr)

theorem Term.polynomial (e : Term) :
    ∃ C D : ℕ, ∀ (o : Oracle) (a b : ℕ),
      (e.run o a b).2 ≤ C*(o.N+a+b+1)^D := by
  obtain ⟨_,⟨C,D,hp⟩,h⟩ := e.bound id ⟨1,1,by simp⟩
  exact ⟨C,D,fun o a b =>
    (h (o.N+a+b) o a b (by simp only [id]; omega)
      (by simp only [id]; omega) (by simp only [id]; omega)).trans (hp _)⟩

/-- Uniformly replace a unit oracle instruction by a subroutine of
    polynomial cost. The source routine may depend on the original word,
    but its time bound must be uniform over numerical queries. -/
theorem Term.subroutine (e : Term) (z c : ℕ → ℕ) (hz : Small z) (hc : Small c) :
    ∃ C D : ℕ, ∀ n (o : Oracle) a b,
      o.N ≤ z n → a ≤ z n → b ≤ z n →
      (e.run o a b).2 * (c n + 1) ≤ C * (n+1)^D := by
  obtain ⟨p,hp,h⟩ := e.bound z hz
  obtain ⟨C,D,g⟩ := hp.mul (hc.add (.lit 1))
  exact ⟨C,D,fun n o a b u v w =>
    (Nat.mul_le_mul_right _ (h n o a b u v w)).trans (g n)⟩

end PZK.LastMile
