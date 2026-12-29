import Operators
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Module
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Sequential measurement branches (Section 10.3)

A binary measurement with real-linear reflection T uses the maps (1 ± T)/2.
Here E is the ambient state space, which can also be a complex Hilbert space
viewed as a real normed space. The bounds never divide by branch probability.
The state-dependent hypotheses on a row are (204), (207) and (208), with η
denoting the single-incidence *norm* error, e.g. 4 times the square root of δ.
-/
noncomputable section
namespace PZK.Branches
open PZK.Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ}

def sign (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem sign_abs (b : Bool) : |sign b| = 1 := by
  cases b <;> simp [sign]

@[simp] theorem norm_sign (b : Bool) (x : E) : ‖sign b • x‖ = ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, sign_abs, one_mul]

def project (T : Op E) (b : Bool) : Op E :=
  (1 / 2 : ℝ) • (1 + sign b • T)

theorem project_apply (T : Op E) (b : Bool) (x : E) :
    project T b x = (1 / 2 : ℝ) • (x + sign b • T x) := rfl

private theorem half_norm (b : Bool) (x : E) :
    ‖(1 / 2 : ℝ) • (sign b • x)‖ = (1 / 2 : ℝ) * ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), norm_sign]

theorem project_contraction {T : Op E} (hT : Contraction T) (b : Bool) :
    Contraction (project T b) := by
  intro x
  rw [project_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h := norm_add_le x (sign b • T x)
  rw [norm_sign] at h
  linarith [hT x]

theorem project_comm {S T : Op E} (hc : ∀ x, S (T x) = T (S x)) (b : Bool) (x : E) :
    S (project T b x) = project T b (S x) := by
  rw [project_apply, project_apply, map_smul, map_add, map_smul, hc]

theorem project_comm₂ {S T : Op E} (hc : ∀ x, S (T x) = T (S x))
    (a b : Bool) (x : E) :
    project S a (project T b x) = project T b (project S a x) := by
  apply project_comm
  exact fun y => (project_comm (fun z => (hc z).symm) a y).symm

theorem project_eigen {T : Op E} (hinv : ∀ x, T (T x) = x) (b : Bool) (x : E) :
    T (project T b x) = sign b • project T b x := by
  rw [project_apply, map_smul, map_add, map_smul, hinv]
  cases b <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] <;> module

theorem project_dist (S T : Op E) (b : Bool) (x : E) :
    ‖project S b x - project T b x‖ = (1 / 2 : ℝ) * ‖S x - T x‖ := by
  rw [project_apply, project_apply, ← smul_sub, add_sub_add_left_eq_sub, ← smul_sub,
      half_norm]

theorem project_comm_dist (S T : Op E) (b : Bool) (x : E) :
    ‖S (project T b x) - project T b (S x)‖ =
      (1 / 2 : ℝ) * ‖S (T x) - T (S x)‖ := by
  rw [project_apply, project_apply, map_smul, map_add, map_smul, ← smul_sub,
      add_sub_add_left_eq_sub, ← smul_sub, half_norm]

/-- The amplitude of the unexpected answer is controlled by the eigenvector error. -/
theorem project_delta (T : Op E) (a b : Bool) (x : E) :
    ‖project T b x - (if b = a then (1:ℝ) else 0) • x‖ =
      (1 / 2 : ℝ) * ‖T x - sign a • x‖ := by
  rw [← half_norm b, project_apply]
  congr 1
  cases a <;> cases b <;> simp [sign] <;> module


private theorem diff_bound {S T : Op E} (hS : Contraction S) (hT : Contraction T)
    (v : E) : ‖S (T v) - T (S v)‖ ≤ 2 * ‖v‖ := by
  apply (norm_sub_le _ _).trans
  linarith [hS (T v), hT (S v), hT v, hS v]

/-- The share reflections in a single block and the estimates proved in Section 10.3.
No commutation between different Bob measurements away from the state is imposed. -/
structure Block (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) where
  A : Fin n → Op E
  B : Fin n → Op E
  ψ : E
  σ : ℝ
  η : ℝ
  size : n ≤ 20
  sigma : σ = 1 ∨ σ = -1
  nonneg : 0 ≤ η
  aContract : ∀ i, Contraction (A i)
  bContract : ∀ i, Contraction (B i)
  aInv : ∀ i x, A i (A i x) = x
  bInv : ∀ i x, B i (B i x) = x
  cross : ∀ i j v, B i (A j v) = A j (B i v)
  incident : ∀ i, ‖B i ψ - A i ψ‖ ≤ η
  shares : ∀ i j, ‖B i (B j ψ) - B j (B i ψ)‖ ≤ 4 * η
  cycle : ‖((List.finRange n).map B).prod ψ - σ • ψ‖ ≤ 102 * η

namespace Block
variable (g : Block E n) (a : Fin n → Bool)

def P (i : Fin n) : Op E := project (g.B i) (a i)
def Q (i : Fin n) : Op E := project (g.A i) (a i)
def K : Op E := ((List.finRange n).reverse.map (g.Q a)).prod
def ξ : E := g.K a g.ψ

theorem Pc (i : Fin n) : Contraction (g.P a i) :=
  project_contraction (g.bContract i) _
theorem Qc (i : Fin n) : Contraction (g.Q a i) :=
  project_contraction (g.aContract i) _
theorem Kc : Contraction (g.K a) := contraction_prod _ (g.Qc a)
theorem BPQ (i j : Fin n) (x : E) : g.B i (g.Q a j x) = g.Q a j (g.B i x) :=
  project_comm (g.cross i j) _ x
theorem PQ (i j : Fin n) (x : E) : g.P a i (g.Q a j x) = g.Q a j (g.P a i x) :=
  project_comm₂ (g.cross i j) _ _ x

theorem close (i : Fin n) : ‖g.P a i g.ψ - g.Q a i g.ψ‖ ≤ g.η := by
  unfold P Q
  rw [project_dist]
  linarith [g.incident i, g.nonneg]

/-- Transferring a sequence of Alice projections reverses the measurement order. -/
theorem transfer :
    ‖((List.finRange n).map (g.P a)).prod g.ψ - g.ξ a‖ ≤ 20 * g.η := by
  apply (word_transfer (List.finRange n) (g.Qc a) (g.Pc a) (g.PQ a) (g.close a)).trans
  apply mul_le_mul_of_nonneg_right _ g.nonneg
  rw [List.length_finRange]
  exact_mod_cast g.size

/-- Cost of commuting one Bob reflection through the projection immediately before
a suffix of length at most 20. The commutator on the bare state comes from (207). -/
theorem commute_on_suffix (i j : Fin n) (l : List (Fin n)) (hl : l.length ≤ 20) :
    let x := (l.map (g.P a)).prod g.ψ
    ‖g.B i (g.P a j x) - g.P a j (g.B i x)‖ ≤ 42 * g.η := by
  let D := g.B i * g.P a j - g.P a j * g.B i
  have hb : ∀ v, ‖D v‖ ≤ 2 * ‖v‖ := diff_bound (g.bContract i) (g.Pc a j)
  have hd : ∀ k v, D (g.Q a k v) = g.Q a k (D v) := by
    intro k v
    change g.B i (g.P a j (g.Q a k v)) - g.P a j (g.B i (g.Q a k v)) =
      g.Q a k (g.B i (g.P a j v) - g.P a j (g.B i v))
    rw [g.PQ, g.BPQ, g.BPQ, g.PQ, map_sub]
  have hzero : ‖D g.ψ‖ ≤ 2 * g.η := by
    change ‖g.B i (project (g.B j) (a j) g.ψ) - project (g.B j) (a j) (g.B i g.ψ)‖ ≤ _
    rw [project_comm_dist]
    linarith [g.shares i j]
  apply (suffix_bound l D 2 (by norm_num) hb hd (g.Qc a) (g.Pc a) (g.PQ a)
    (g.close a)).trans
  have hlt : (l.length : ℝ) ≤ 20 := by exact_mod_cast hl
  linarith [mul_le_mul_of_nonneg_right hlt g.nonneg]

/-- Move a reflection to its own spectral projection. The induction stops at
the first matching position, so it does not cost the length of any later prefix. -/
theorem projected_eigen (i : Fin n) (l : List (Fin n)) (hi : i ∈ l) (hl : l.length ≤ 20) :
    let x := (l.map (g.P a)).prod g.ψ
    ‖g.B i x - sign (a i) • x‖ ≤ (l.length : ℝ) * (42 * g.η) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    let x := (l.map (g.P a)).prod g.ψ
    change ‖g.B i (g.P a j x) - sign (a i) • g.P a j x‖ ≤ _
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases List.mem_cons.mp hi with rfl | hin
    · rw [show g.B i (g.P a i x) = sign (a i) • g.P a i x from
        project_eigen (g.bInv i) _ _, sub_self, norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) g.nonneg)
    · have hl' : l.length ≤ 20 := by simp only [List.length_cons] at hl; omega
      have step : ‖g.P a j (g.B i x) - sign (a i) • g.P a j x‖ ≤
          (l.length : ℝ) * (42 * g.η) := by
        rw [← map_smul, ← map_sub]
        exact (g.Pc a j _).trans (ih hin hl')
      apply (path_bound _ (g.P a j (g.B i x)) _).trans
      apply (add_le_add (g.commute_on_suffix a i j l hl') step).trans
      exact le_of_eq (by ring)

/-- Equation (209), with an explicit absolute constant. -/
theorem branch_eigen (i : Fin n) :
    ‖g.B i (g.ξ a) - sign (a i) • g.ξ a‖ ≤ 880 * g.η := by
  let x := ((List.finRange n).map (g.P a)).prod g.ψ
  have hx : ‖x - g.ξ a‖ ≤ 20 * g.η := g.transfer a
  have hx' : ‖g.ξ a - x‖ ≤ 20 * g.η := (norm_sub_rev _ _).le.trans hx
  have h₁ : ‖g.B i (g.ξ a) - g.B i x‖ ≤ 20 * g.η := by
    rw [← map_sub]
    exact (g.bContract i _).trans hx'
  have h₂ : ‖g.B i x - sign (a i) • x‖ ≤ 840 * g.η := by
    apply (g.projected_eigen a i _ (List.mem_finRange i) (by simpa using g.size)).trans
    rw [List.length_finRange]
    have hn : (n : ℝ) ≤ 20 := by exact_mod_cast g.size
    linarith [mul_le_mul_of_nonneg_right hn g.nonneg]
  have h₃ : ‖sign (a i) • x - sign (a i) • g.ξ a‖ ≤ 20 * g.η := by
    rw [← smul_sub, norm_sign]
    exact hx
  apply (path_bound _ (g.B i x) _).trans
  apply (add_le_add h₁ ((path_bound _ (sign (a i) • x) _).trans (add_le_add h₂ h₃))).trans
  exact le_of_eq (by ring)

theorem product_cross (v : E) :
    ((List.finRange n).map g.B).prod (g.K a v) =
      g.K a (((List.finRange n).map g.B).prod v) := by
  apply prod_comm
  intro j x
  exact (prod_comm _ _ (fun i y => (g.BPQ a i j y).symm) x).symm

/-- On a branch, the full product of Bob reflections acts almost by the
same sign as it does on the initial state. -/
theorem branch_cycle :
    ‖((List.finRange n).map g.B).prod (g.ξ a) - g.σ • g.ξ a‖ ≤ 102 * g.η := by
  rw [ξ, g.product_cross, ← map_smul, ← map_sub]
  exact (g.Kc a _).trans g.cycle

end Block

/-- Report the product of the observed signs. -/
def decode (a : Fin n → Bool) : ℝ := ∏ i, sign (a i)

theorem decode_sign (a : Fin n → Bool) : decode a = 1 ∨ decode a = -1 := by
  have h : |decode a| = 1 := by
    unfold decode
    rw [Finset.abs_prod]
    simp
  exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h

namespace Block
variable (g : Block E n) (a : Fin n → Bool)

theorem branch_parity :
    ‖((List.finRange n).map g.B).prod (g.ξ a) - decode a • g.ξ a‖ ≤ 17600 * g.η := by
  have h := prod_eigen (s := fun i => sign (a i)) (List.finRange n) g.bContract
    (fun i => (sign_abs _).le) (g.branch_eigen a)
  rw [← List.ofFn_eq_map (f := fun i => sign (a i)), List.prod_ofFn, List.length_finRange] at h
  apply h.trans
  have hn : (n : ℝ) ≤ 20 := by exact_mod_cast g.size
  linarith [mul_le_mul_of_nonneg_right hn g.nonneg]

/-- A branch reporting a parity different from the required row sign has small norm. -/
theorem parity_failure (bad : decode a ≠ g.σ) : ‖g.ξ a‖ ≤ 8851 * g.η := by
  have hdiff : |decode a - g.σ| = 2 := by
    rcases decode_sign a with h|h <;> rcases g.sigma with hs|hs <;>
      norm_num [h, hs] at bad ⊢
  have h := path_bound (decode a • g.ξ a) (((List.finRange n).map g.B).prod (g.ξ a))
    (g.σ • g.ξ a)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, hdiff, norm_sub_rev (decode a • _)] at h
  linarith [g.branch_parity a, g.branch_cycle a]

variable (f : Fin 5 → Fin n) (b : Fin 5 → Bool)

/-- Sequential Bob measurement on the five shares of the queried variable. -/
def L : Op E :=
  ((List.finRange 5).reverse.map fun j => project (g.B (f j)) (b j)).prod

theorem Lc : Contraction (g.L f b) :=
  contraction_prod _ (fun j => project_contraction (g.bContract (f j)) (b j))

theorem agreement_estimate :
    ‖g.L f b (g.ξ a) - (if b = a ∘ f then (1:ℝ) else 0) • g.ξ a‖ ≤ 2200 * g.η := by
  let t (i : Fin 5) : ℝ := if b i = a (f i) then 1 else 0
  let F (i : Fin 5) : Op E := project (g.B (f i)) (b i)
  have he (i : Fin 5) : ‖F i (g.ξ a) - t i • g.ξ a‖ ≤ 440 * g.η := by
    unfold t F
    rw [project_delta]
    linarith [g.branch_eigen a (f i)]
  have hprod : ((List.finRange 5).reverse.map t).prod =
      (if b = a ∘ f then (1:ℝ) else 0) := by
    by_cases h : b = a ∘ f
    · simp [h, t]
    · rw [if_neg h]
      apply List.prod_eq_zero
      have hx : ∃ i, b i ≠ a (f i) := by
        by_contra! hh
        exact h (funext hh)
      obtain ⟨i,hi⟩ := hx
      exact List.mem_map.mpr ⟨i, List.mem_reverse.mpr (List.mem_finRange i), if_neg hi⟩
  have h := prod_eigen (B := F) (s := t) (List.finRange 5).reverse
    (fun j => project_contraction (g.bContract (f j)) (b j))
    (fun i => by unfold t; split <;> norm_num) he
  rw [hprod, List.length_reverse, List.length_finRange] at h
  exact h.trans (le_of_eq (by ring))

theorem agreement_failure (bad : decode b ≠ decode (a ∘ f)) :
    ‖g.L f b (g.ξ a)‖ ≤ 2200 * g.η := by
  have h : b ≠ a ∘ f := fun e => bad (congrArg decode e)
  simpa only [if_neg h, zero_smul, sub_zero] using g.agreement_estimate a f b

def Accept : Prop := decode a = g.σ ∧ decode b = decode (a ∘ f)

/-- The joint branch weight uses the unnormalized Alice vector. -/
def weight : ℝ := ‖g.L f b (g.ξ a)‖ ^ 2

theorem bad_weight (bad : ¬ g.Accept a f b) :
    g.weight a f b ≤ 9000 ^ 2 * g.η ^ 2 := by
  have h : ‖g.L f b (g.ξ a)‖ ≤ 9000 * g.η := by
    by_cases h : decode a = g.σ
    · have hbad : decode b ≠ decode (a ∘ f) := fun e => bad ⟨h, e⟩
      linarith [g.agreement_failure a f b hbad, g.nonneg]
    · apply (g.Lc f b _).trans
      linarith [g.parity_failure a h, g.nonneg]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

open scoped Classical in
/-- Rejection probability on a single incidence after decoding. -/
def rejection : ℝ :=
  ∑ p : (Fin n → Bool) × (Fin 5 → Bool),
    if g.Accept p.1 f p.2 then 0 else g.weight p.1 f p.2

theorem rejection_eta : g.rejection f ≤ 2 ^ 25 * (9000 ^ 2 * g.η ^ 2) := by
  classical
  unfold rejection
  apply (Finset.sum_le_card_nsmul _ _ (9000 ^ 2 * g.η ^ 2) ?_).trans
  · rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, ← pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.add_le_add_right g.size 5)
  · intro p _
    split
    · positivity
    · exact g.bad_weight _ _ _ (by assumption)

end Block

/-- The absolute incidence-loss multiplier in the proof of Theorem 10.2(ii). -/
def C₀ : ℝ := 2 ^ 25 * (9000 ^ 2 * 16)

theorem rejection_bound (g : Block E n) (f : Fin 5 → Fin n) {δ : ℝ}
    (hδ : g.η ^ 2 ≤ 16 * δ) : g.rejection f ≤ C₀ * δ := by
  apply (g.rejection_eta f).trans
  unfold C₀
  rw [mul_assoc, mul_assoc (9000 ^ 2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ (by norm_num)) (by norm_num)

end PZK.Branches

namespace PZK.Branches.Block
open PZK.Operators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {Bob : Op E → Prop} {ψ : E} {η σ : ℝ} {Z : Op E} {A B W : Fin n → Op E}

/-- Starting at zero and following every edge of (200) once. -/
theorem indexed_path [NeZero n]
    (edges : ∀ i : Fin n, CycleRow Bob ψ η Z (W i) (B i) (W (i+1))
      (if i.val + 1 = n then σ else 1)) :
    CyclePath Bob ψ η Z B (W 0) (List.finRange n) (W 0) σ := by
  have walk (k : ℕ) (hk : k ≤ n) :
      CyclePath Bob ψ η Z B (W k) ((List.finRange n).drop k) (W 0)
        (if k = n then 1 else σ) := by
    induction hk using Nat.decreasingInduction with
    | self =>
      rw [if_pos rfl, Fin.natCast_self, List.drop_eq_nil_of_le (by simp)]
      exact .nil (edges 0).invol
    | of_succ k hk ih =>
      have len : k < (List.finRange n).length := by simpa
      have he : (List.finRange n)[k] = (k : Fin n) := by
        apply Fin.ext
        rw [List.getElem_finRange, Fin.val_natCast, Nat.mod_eq_of_lt hk]
        rfl
      rw [List.drop_eq_getElem_cons len, he, if_neg hk.ne]
      rw [Nat.cast_add, Nat.cast_one] at ih
      have p := CyclePath.cons (edges (k : Fin n)) ih
      rw [Fin.val_natCast, Nat.mod_eq_of_lt hk] at p
      split at p <;> simp_all only [if_pos, if_neg, one_mul, mul_one]
  simpa [NeZero.ne' n] using walk 0 (Nat.zero_le n)

/-- Form a block of hypotheses directly from the incidence partners. -/
def ofIndexed [NeZero n] (hn : n ≤ 20) (hσ : σ = 1 ∨ σ = -1)
    (hz : ‖Z ψ - ψ‖ ≤ η)
    (hA : ∀ i, Partner Bob ψ η (B i) (A i))
    (hInv : ∀ i v, A i (A i v) = v) (hInvB : ∀ i v, B i (B i v) = v)
    (edges : ∀ i : Fin n, CycleRow Bob ψ η Z (W i) (B i) (W (i+1))
      (if i.val + 1 = n then σ else 1))
    (hpairs : ∀ i j, i ≠ j → ∃ a b, Partner Bob ψ η (B i) a ∧
      Partner Bob ψ η (B j) b ∧ ∀ v, a (b v) = b (a v)) :
    Block E n :=
  let h := commutation_and_parity (indexed_path edges) hz (fun i => (hA i).left)
      (fun i => (hA i).bob) (by simpa using hn) hpairs
  ⟨A, B, ψ, σ, η, hn, hσ, (norm_nonneg _).trans hz, fun i => (hA i).right,
    fun i => (hA i).left, hInv, hInvB, fun i j => (hA j).comm (B i) (hA i).bob,
    fun i => (hA i).close, h.1, h.2⟩

end PZK.Branches.Block
