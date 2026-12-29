import Advance.ControlMass

/-! One common tolerance for the whole family of fixed-word comparisons.
The limit is taken separately at each fixed word, not uniformly over
unbounded paths. -/
noncomputable section
namespace LinearTest.Expand.Tower
open Test Atom Equiv Hamming ExpanderMass Decomp Filter
open Words (word)
open scoped Classical Topology

variable {Γ I D : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    (T : Tower a h X l) (U : ∀ i, D → Perm (X i)) (δ : ℕ → ℝ)

structure Matching : Prop where
  positive : ∀ i, 0 < δ i
  vanishes : Tendsto δ l (𝓝 0)
  edges : ∀ᶠ i in l, δ i ≤ 1/2 ∧ ∀ j, density ((T.S i).missed (U i j) (δ i)) ≤ δ i

def EqualAtLimit (l : Filter ℕ) (U : ∀ i, D → Perm (X i)) (v w : W D) : Prop :=
  Near l (fun i => word (orient (U i)) v) (fun i => word (orient (U i)) w)

def Returns (l : Filter ℕ) (U : ∀ i, D → Perm (X i)) (w : W D) : Prop :=
  Near l (fun i => word (orient (U i)) w) (fun _ => 1)

variable {T U δ}

theorem Matching.loss (hm : T.Matching U δ) (w : W D) :
    Tendsto (fun i => density ((T.S i).loss (U i) (δ i) w)) l (𝓝 0) := by
  have ht := T.cover.add (hm.vanishes.const_mul (w.length : ℝ))
  simp only [mul_zero,add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => density_nonneg _) ?_ ht
  exact hm.edges.mono (fun i hi => (T.S i).loss_bound (U i) (δ i) hi.2 w)

theorem Matching.skipped (hm : T.Matching U δ) (w : W D) :
    Tendsto (fun i => density ((T.S i).skipped (U i) (δ i) w)) l (𝓝 0) :=
  squeeze_zero (fun _ => density_nonneg _) (fun i =>
    mono ((T.S i).skipped_sub (U i) (δ i) w)) (hm.loss w)

theorem Matching.disagree (hm : T.Matching U δ) {v w : W D} (e : EqualAtLimit l U v w) :
    Tendsto (fun i => density ((T.S i).disagree (U i) (δ i) v w)) l (𝓝 0) := by
  have ht := ((hm.loss v).add (hm.loss w)).add (show Tendsto (fun i =>
    d (word (orient (U i)) v) (word (orient (U i)) w)) l (𝓝 0) from e)
  simp only [add_zero] at ht
  exact squeeze_zero (fun _ => density_nonneg _) (fun i =>
    (T.S i).disagree_bound _ _ v w) ht

theorem Matching.noReturn (hm : T.Matching U δ) {w : W D} (e : Returns l U w) :
    Tendsto (fun i => density ((T.S i).noReturn (U i) (δ i) w)) l (𝓝 0) := by
  have ht := (hm.loss w).add (show Tendsto (fun i =>
    d (word (orient (U i)) w) 1) l (𝓝 0) from e)
  rw [add_zero] at ht
  exact squeeze_zero (fun _ => density_nonneg _) (fun i =>
    (T.S i).noReturn_bound _ _ w) ht

end LinearTest.Expand.Tower
