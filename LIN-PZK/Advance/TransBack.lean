import Advance.TransLimit
import Advance.PathTrace

/-! # The full sequence of matching edges for words read backwards.
Pulling each step through its permutation loses precisely its edge
cost, irrespective of the number of copies of its source component. -/
noncomputable section
set_option maxHeartbeats 90000
namespace LinearTest.Expand.Stage.Cut
open Equiv ExpanderMass Finset Regroup Hamming Decomp Test Atom Filter Path
open scoped Classical BigOperators Topology

private theorem inverse_step {X : Type} [Fintype X] (v : Perm X) (P : X → X → Prop)
    (Q : X → Prop) (A : Set X) (ha : ∀ x, P (v⁻¹ x) x → Q (v⁻¹ x) → x ∉ A) :
    density A ≤ density {x | ¬ P x (v x)} + density {x | ¬ Q x} := by
  rw [← pull_perm v A]
  apply density_union_bound
  intro x hx
  by_contra he
  have h₁ : P x (v x) := not_not.mp fun h => he (Or.inl h)
  have h₂ : Q x := not_not.mp fun h => he (Or.inr h)
  exact ha (v x) (by rw [Perm.inv_apply_self]; exact h₁)
    (by rw [Perm.inv_apply_self]; exact h₂) hx

section Finite
variable {G I Ω R D K : Type} [Fintype I] [Fintype Ω] [DecidableEq R]
    {a : I → G} {h : ℝ} {p : ℕ}
    (s : Stage a h Ω) (f : Ω → ZMod p) (α : ℝ)
    (r : Cut.Signal s f α → R) (U : D → Perm Ω) (δ : ℝ)
    (π : ∀ j, D → Perm (Copies s f α r j)) (ι : K → D)

def traceCost (w : W K) : ℝ := ∑ j, weight r (Cut.signalSize s f α) j *
  density {x | ¬Trace s U δ ι (π j ∘ ι) (fun y => y.1.val.val) w x}

theorem traceCost_nil : traceCost s f α r U δ π ι [] = 0 := by
  have he {X : Type} [Fintype X] : density {x : X | ¬ True} = 0 := by
    simp [density,points]
  unfold traceCost
  refine sum_eq_zero fun j _ => ?_
  exact mul_eq_zero_of_right _ (he (X := Copies s f α r j))

theorem traceCost_cons (z : K × Bool) (w : W K) :
    traceCost s f α r U δ π ι (z::w) ≤
      moveCost s f α r (U (ι z.1)) δ (fun j => π j (ι z.1)) +
      traceCost s f α r U δ π ι w := by
  rw [← moveCost_orient s f α r U δ π (ι z.1,z.2)]
  unfold traceCost moveCost
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg ..)
  refine inverse_step (orient (π j) (ι z.1,z.2))
    (numbered s f α r (orient U (ι z.1,z.2)) δ j)
    (Trace s U δ ι (π j ∘ ι) (fun y => y.1.val.val) w) _ ?_
  exact fun _ hp ht hn => hn ⟨hp.1,ht⟩

theorem traceCost_bound (w : W K) :
    traceCost s f α r U δ π ι w ≤
      (w.map fun z => moveCost s f α r (U (ι z.1)) δ (fun j => π j (ι z.1))).sum := by
  induction w with
  | nil => rw [traceCost_nil]; exact le_rfl
  | cons z w ih =>
    rw [List.map_cons,List.sum_cons]
    exact (traceCost_cons s f α r U δ π ι z w).trans (add_le_add le_rfl ih)

end Finite

variable {G I D K : Type} [Fintype I] {a : I → G} {h : ℝ} {p : ℕ}
    {Ω R : ℕ → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (R i)] {l : Filter ℕ}
    (s : ∀ i, Stage a h (Ω i)) (f : ∀ i, Ω i → ZMod p) (α : ℝ)
    (r : ∀ i, Cut.Signal (s i) (f i) α → R i)
    (U : ∀ i, D → Perm (Ω i)) (δ : ℕ → ℝ)
    (π : ∀ i j, D → Perm (Copies (s i) (f i) α (r i) j)) (ι : K → D)

theorem trace_limit (hp : EdgeLimit s f α r U δ π l) (w : W K) :
    Tendsto (fun i => traceCost (s i) (f i) α (r i) (U i) (δ i) (π i) ι w) l (𝓝 0) := by
  induction w with
  | nil => simp only [traceCost_nil]; exact tendsto_const_nhds
  | cons z w ih =>
    have hb := (hp (ι z.1)).add ih
    rw [add_zero] at hb
    exact squeeze_zero (fun _ => sum_nonneg fun _ _ =>
      mul_nonneg (weight_nonneg ..) (density_nonneg _))
      (fun _ => traceCost_cons _ _ _ _ _ _ _ _ _ _) hb

end LinearTest.Expand.Stage.Cut
