import LinearTest.Gadgets
import LinearTest.Words
import Mathlib.Tactic.Ring

/-!
# Expanded parity rows for a sampled reflection word

We list rows with multiplicity, using their values under an arbitrary assignment
of involutions. No product or commutation is assumed. The shared variables and
the variables private to a word have separate records. This is the deterministic
estimate before averaging over words, row-list entries and the pin branch.
-/

namespace LinearTest.Parity

open Gadgets Words

variable {I G : Type*} [Group G]

abbrev Triple (G : Type*) := G × G × G

/-- Original letter with its shared split variables. -/
structure Letter (G : Type*) [Group G] where
  x : G
  p : Port G
  hx : x * x = 1
  hy : p.y * p.y = 1
  hz : p.z * p.z = 1
  hw : p.w * p.w = 1
  hswap : p.swapWitness.Involutive

/-- Private letters of a conjugacy, separate from the shared split variables. -/
structure Aux (G : Type*) [Group G] where
  slack : G
  hslack : slack * slack = 1
  r : Seven G
  hr : r.Involutive

def six (a b c : G) (r : Seven G) : List (Triple G) :=
  [(a,r.r₁,r.r₂), (b,r.r₂,r.r₃), (r.r₃,r.r₄,r.r₅), (a,r.r₅,r.r₆),
    (c,r.r₆,r.r₇), (r.r₁,r.r₄,r.r₇)]

def shared (f : G) (a : Letter G) : List (Triple G) :=
  (a.x,a.p.y,a.p.z) :: (a.x,f,a.p.w) :: six f a.p.y a.p.z a.p.swapWitness

def expand (f : G) (a b c : Letter G) (t : Aux G) : List (Triple G) :=
  shared f a ++ shared f b ++ shared f c ++
    ((b.p.y,c.p.z,t.slack) :: six a.p.w b.p.y c.p.z t.r)

/-- The native letters, their common split data, and the two conjugacies
Q Zᵢ Q = Kᵢ and P Kᵢ P = Xᵢ, shared across occurrences of i. -/
structure Global (I G : Type*) [Group G] where
  Y : I → Letter G
  Z : I → Letter G
  X : I → Letter G
  K : I → Letter G
  P : Letter G
  Q : Letter G
  f : G
  hf : f * f = 1
  qAux : I → Aux G
  pAux : I → Aux G

structure Path (G : Type*) [Group G] where
  v : ℕ → Letter G
  t : ℕ → Aux G

/-- Endpoint chains and cross-commutation slack letters private to a word.
Indices count positions from the right. -/
structure Local (G : Type*) [Group G] where
  p : Path G
  q : Path G
  s : ℕ → ℕ → G
  hs : ∀ i j, s i j * s i j = 1

variable (A : Global I G) (B : Local G)

def crossings (z : G) (k : ℕ) : List I → List (Triple G)
  | [] => []
  | i :: t => ((A.Y i).x, z, B.s k t.length) :: crossings z k t

def ports : List I → List (Triple G)
  | [] => []
  | i :: t =>
      crossings A B (A.Z i).x t.length t ++
      [((A.X i).x,(A.Y i).x,(A.Z i).x)] ++
      expand A.f A.Q (A.Z i) (A.K i) (A.qAux i) ++
      expand A.f A.P (A.K i) (A.X i) (A.pAux i) ++ ports t

def steps (C : Path G) : List I → List (Triple G)
  | [] => []
  | i :: t =>
      expand A.f (A.Z i) (C.v t.length) (C.v (t.length + 1)) (C.t t.length) ++ steps C t

def rows (w : List I) : List (Triple G) :=
  ports A B w ++ steps A B.p w ++ steps A B.q w

theorem expand_length (f : G) (a b c : Letter G) (t : Aux G) :
    (expand f a b c t).length = 31 := rfl

theorem crossings_length (z : G) (k : ℕ) (w : List I) :
    (crossings A B z k w).length = w.length := by
  induction w with
  | nil => rfl
  | cons i t ih => simp only [crossings, List.length_cons, ih]

/-- Four 31-row gadgets per letter, one native triple per letter,
and one crossing for each pair of distinct positions. -/
theorem rows_length (w : List I) :
    2 * (rows A B w).length = w.length * (w.length + 249) := by
  induction w with
  | nil => simp [rows, ports, steps]
  | cons i t ih =>
    simp only [rows, List.length_append] at ih
    simp only [rows, ports, steps, List.length_append, crossings_length, expand_length,
      List.length_cons, List.length_nil]
    nlinarith only [ih]

def cost (d : G → G → ℝ) (l : List (Triple G)) : ℝ :=
  (l.map fun r => err d r.1 r.2.1 r.2.2).sum

def padded (d : G → G → ℝ) (o : G) (r : Triple G) : ℝ :=
  d (r.1 * r.2.1 * r.2.2 * o) 1

variable {d : G → G → ℝ}

theorem cost_append (l m : List (Triple G)) :
    cost d (l ++ m) = cost d l + cost d m := by simp [cost]

theorem cost_cons (x y z : G) (l : List (Triple G)) :
    cost d ((x,y,z) :: l) = err d x y z + cost d l := rfl

theorem cost_six (a b c : G) (r : Seven G) :
    cost d (six a b c r) = sixErr d a b c r := by
  simp only [cost, six, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sixErr]
  ring

theorem cost_shared (f : G) (a : Letter G) :
    cost d (shared f a) = err d a.x a.p.y a.p.z + err d a.x f a.p.w +
      sixErr d f a.p.y a.p.z a.p.swapWitness := by
  rw [shared, cost_cons, cost_cons, cost_six, add_assoc]

variable (hd : BiInvariant d)
include hd

theorem cost_nonneg (l : List (Triple G)) : 0 ≤ cost d l := by
  induction l with
  | nil => exact le_rfl
  | cons r t ih => exact add_nonneg (hd.nonneg _ _) ih

theorem expand_bound (f : G) (hf : f * f = 1) (a b c : Letter G) (t : Aux G) :
    d (conj a.x b.x) c.x ≤ 4 * cost d (expand f a b c t) := by
  have h := split_bound hd (pa := a.p) (pb := b.p) (pc := c.p)
    a.hx b.hx c.hx hf a.hw b.hy b.hz c.hy c.hz b.hswap c.hswap t.hr
  have nn (x y z : G) : 0 ≤ err d x y z := hd.nonneg _ _
  have ns (u v w : G) (r : Seven G) : 0 ≤ sixErr d u v w r := by
    rw [← cost_six]; exact cost_nonneg hd _
  rw [conj, inv_eq_of_mul_eq_one_right a.hx, expand, cost_append, cost_append,
    cost_append, cost_cons, cost_six, cost_shared, cost_shared, cost_shared]
  linarith only [h, nn a.x a.p.y a.p.z, ns f a.p.y a.p.z a.p.swapWitness,
    nn b.x b.p.y b.p.z, nn b.x f b.p.w, ns f b.p.y b.p.z b.p.swapWitness,
    nn c.x c.p.y c.p.z, nn c.x f c.p.w, ns f c.p.y c.p.z c.p.swapWitness,
    nn b.p.y c.p.z t.slack, ns a.p.w b.p.y c.p.z t.r]

theorem slack_bound {x y z : G} (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1) :
    d (x * y) (y * x) ≤ 2 * err d x y z := by
  have h := hd.triangle (x * y) z (y * x)
  rw [hd.symm z, reverse_pair hd hx hy hz, err_third hd _ _ hz] at h
  linarith only [h]

theorem crossings_bound (z : G) (hz : z * z = 1) (k : ℕ) (w : List I) :
    swapCost d (fun i => (A.Y i).x) z w ≤ 4 * cost d (crossings A B z k w) := by
  induction w with
  | nil => simp [swapCost, crossings, cost]
  | cons i t ih =>
    rw [swapCost, crossings, cost_cons]
    have he : 0 ≤ err d (A.Y i).x z (B.s k t.length) := hd.nonneg _ _
    linarith only [ih, slack_bound hd (A.Y i).hx hz (B.hs k t.length), he]

theorem ports_bound (w : List I) :
    portCost d (fun i => (A.Y i).x) (fun i => (A.Z i).x) (fun i => (A.X i).x)
      (A.P.x * A.Q.x) w ≤ 4 * cost d (ports A B w) := by
  induction w with
  | nil => simp [portCost, ports, cost]
  | cons i t ih =>
    rw [portCost, ports, cost_append, cost_append, cost_append, cost_append,
      cost_cons, conj_comp]
    have h₁ := expand_bound hd A.f A.hf A.Q (A.Z i) (A.K i) (A.qAux i)
    have h₂ := expand_bound hd A.f A.hf A.P (A.K i) (A.X i) (A.pAux i)
    have h₃ := hd.triangle (conj A.P.x (conj A.Q.x (A.Z i).x)) (conj A.P.x (A.K i).x) (A.X i).x
    rw [under_conj hd, hd.symm _ (A.X i).x] at h₃
    have h₄ := crossings_bound A B hd (A.Z i).x (A.Z i).hx t.length t
    have h₅ : 0 ≤ err d (A.X i).x (A.Y i).x (A.Z i).x := hd.nonneg _ _
    rw [hd.symm ((A.Y i).x * (A.Z i).x), err_first hd (A.X i).hx]
    linarith only [ih, h₁, h₂, h₃, h₄, h₅, cost_nonneg hd []]

theorem steps_bound (C : Path G) (w : List I) :
    chainCost d (fun i => (A.Z i).x) (fun n => (C.v n).x) w ≤
      4 * cost d (steps A C w) := by
  induction w with
  | nil => simp [chainCost, steps, cost]
  | cons i t ih =>
    rw [chainCost, steps, cost_append]
    linarith only [ih, expand_bound hd A.f A.hf (A.Z i) (C.v t.length)
      (C.v (t.length + 1)) (C.t t.length)]

/-- The assigned endpoint values are the same variables as P and Q.
Every other entry of the paths may be arbitrary. -/
theorem unpadded_bound (w : List I)
    (hp : B.p.v 0 = A.P) (hp' : B.p.v w.length = A.P)
    (hq : B.q.v 0 = A.Q) (hq' : B.q.v w.length = A.Q) :
    d (word (fun i => (A.Y i).x) w) 1 ≤ 4 * cost d (rows A B w) := by
  have h := native_word_bound (fun i => (A.Y i).x) (fun i => (A.Z i).x)
    (fun i => (A.X i).x) hd A.P.x A.Q.x (fun n => (B.p.v n).x) (fun n => (B.q.v n).x)
    w (congrArg Letter.x hp) (congrArg Letter.x hp') (congrArg Letter.x hq) (congrArg Letter.x hq')
  rw [rows, cost_append, cost_append]
  linarith only [h, ports_bound A B hd w, steps_bound A hd B.p w, steps_bound A hd B.q w]


/-- Cost of removing the common fourth variable o from each padded row. -/
theorem padding_bound (o : G) (l : List (Triple G)) :
    cost d l ≤ (l.map (padded d o)).sum + (l.length : ℝ) * d o 1 := by
  induction l with
  | nil => simp [cost]
  | cons r l ih =>
    rcases r with ⟨x,y,z⟩
    rw [cost_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h : err d x y z ≤ padded d o (x,y,z) + d o 1 := by
      unfold err padded
      dsimp only
      rw [← hd.right o (x * y * z) 1, one_mul, hd.symm o 1]
      exact hd.triangle _ _ _
    linarith only [h, ih]

omit hd in
private theorem moments {α : Type*} (f : α → ℝ) (l : List α) (x : ℝ) :
    2 * x * (l.map f).sum ≤ l.length * x ^ 2 + (l.map fun a => f a ^ 2).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih, sq_nonneg (x - f a)]

omit hd in
private theorem cauchy {α : Type*} (f : α → ℝ) (l : List α) :
    (l.map f).sum ^ 2 ≤ l.length * (l.map fun a => f a ^ 2).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih, moments f l (f a)]

/-- Deterministic squared error for the expanded word. The last term
charges the common zero pin. The bound holds for the empty word as well. -/
theorem squared_bound (w : List I) (o : G)
    (hp : B.p.v 0 = A.P) (hp' : B.p.v w.length = A.P)
    (hq : B.q.v 0 = A.Q) (hq' : B.q.v w.length = A.Q) :
    let l := rows A B w
    let n : ℝ := l.length
    d (word (fun i => (A.Y i).x) w) 1 ^ 2 ≤
      32 * (n * (l.map fun r => padded d o r ^ 2).sum + n ^ 2 * d o 1 ^ 2) := by
  intro l n
  have h : d (word (fun i => (A.Y i).x) w) 1 ≤
      4 * ((l.map (padded d o)).sum + n * d o 1) :=
    (unpadded_bound A B hd w hp hp' hq hq').trans
      (mul_le_mul_of_nonneg_left (padding_bound hd o l) (by norm_num))
  apply (pow_le_pow_left₀ (hd.nonneg _ _) h 2).trans
  have hc : (l.map (padded d o)).sum ^ 2 ≤
      n * (l.map fun r => padded d o r ^ 2).sum := cauchy (padded d o) l
  linarith only [hc, sq_nonneg ((l.map (padded d o)).sum - n * d o 1)]

end LinearTest.Parity
