import Advance.TransWord
import Advance.ControlLimits
/-! # Fixed-word convergence after signal restriction and rank regrouping.
The cell sets, the rank spaces and their sizes all vary with the stage. -/
noncomputable section
namespace LinearTest.Expand.Stage.Cut
open Equiv ExpanderMass Finset Regroup Hamming Decomp Test Atom Filter
open Words (word)
open scoped Classical BigOperators Topology
variable {G I D : Type} [Fintype I] {a : I → G} {h : ℝ} {p : ℕ}
    {Ω R : ℕ → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (R i)] {l : Filter ℕ}
    (s : ∀ i, Stage a h (Ω i)) (f : ∀ i, Ω i → ZMod p) (α : ℝ)
    (r : ∀ i, Cut.Signal (s i) (f i) α → R i)
    (U : ∀ i, D → Perm (Ω i)) (δ : ℕ → ℝ)
    (π : ∀ i j, D → Perm (Copies (s i) (f i) α (r i) j))

def EdgeLimit (l : Filter ℕ) := ∀ d, Tendsto (fun i =>
  moveCost (s i) (f i) α (r i) (U i d) (δ i) (fun j => π i j d)) l (𝓝 0)

theorem edge_limit (ha : 0 < α) (hδ : Tendsto δ l (𝓝 0))
    (hg : ∀ᶠ i in l, 1/288 ≤ Cut.signalTotal (s i) (f i) α ∧
      Gap (s i) (f i) α ∧ 0 ≤ δ i)
    (hr : ∀ d, ∀ᶠ i in l, Preserves (s i) (f i) α (r i) (U i d) (δ i))
    (hp : ∀ d, ∀ᶠ i in l, Extends (s i) (f i) α (r i) (U i d) (δ i) (fun j => π i j d))
    (hm : ∀ d, Tendsto (fun i => density ((s i).missed (U i d) (δ i))) l (𝓝 0))
    (hf : ∀ d, Tendsto (fun i => density {x | f i (U i d x) ≠ f i x}) l (𝓝 0)) :
    EdgeLimit s f α r U δ π l := by
  intro d
  have hb := hδ.add (((hm d).add ((hf d).const_mul (2/α))).const_mul 288)
  simp only [mul_zero,add_zero] at hb
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    sum_nonneg (fun _ _ => mul_nonneg (weight_nonneg ..) (density_nonneg _))) ?_ hb
  filter_upwards [hg,hr d,hp d,hδ.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    hδ.eventually_lt_const (by positivity : (0:ℝ) < α/4)] with i hgi hri hpi hd he
  exact moveCost_bound _ _ _ _ _ _ _ hpi hri hgi.1 ha hgi.2.1 hgi.2.2 hd.le he.le

theorem walk_limit (hp : EdgeLimit s f α r U δ π l) (w : W D) :
    Tendsto (fun i => walkCost (s i) (f i) α (r i) (U i) (δ i) (π i) w) l (𝓝 0) := by
  induction w with
  | nil => simp only [walkCost_nil]; exact tendsto_const_nhds
  | cons z w ih =>
    have hb := ih.add (hp z.1)
    rw [add_zero] at hb
    exact squeeze_zero (fun _ => sum_nonneg fun _ _ =>
      mul_nonneg (weight_nonneg ..) (density_nonneg _))
      (fun _ => walkCost_cons _ _ _ _ _ _ _ _ _) hb

theorem compare_limit (hp : EdgeLimit s f α r U δ π l) (v w : W D)
    (he : ∀ᶠ i in l, ∀ A B C, (s i).Chain (U i) (δ i) v A B ∧
        (s i).Chain (U i) (δ i) w A C → B = C) :
    Tendsto (fun i => ∑ j, weight (r i) (Cut.signalSize (s i) (f i) α) j *
      d (word (orient (π i j)) v) (word (orient (π i j)) w)) l (𝓝 0) := by
  have hb := (walk_limit s f α r U δ π hp v).add (walk_limit s f α r U δ π hp w)
  rw [add_zero] at hb
  exact squeeze_zero' (Eventually.of_forall fun _ => sum_nonneg fun _ _ =>
      mul_nonneg (weight_nonneg ..) (density_nonneg _))
    (he.mono fun _ hh => compare_words _ _ _ _ _ _ _ _ _ hh) hb

end LinearTest.Expand.Stage.Cut
