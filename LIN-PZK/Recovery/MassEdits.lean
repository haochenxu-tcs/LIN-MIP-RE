import LinearTest.ExpanderMass

/-!
# Edit estimates on the embedded unpadded product

The ambient and padded permutations are compared only at embedded
points. No equivariance is assumed on the complement. Transporting a
panel move back along a gluing and then taking fixed words preserves the
vanishing-defect estimate.
-/
noncomputable section
namespace LinearTest.Pruning.PanelEdits
open Finset Filter ExpanderMass
open scoped Classical Topology

section Finite
variable {X Z : Type} [Fintype X] (e : X ↪ Z)

def cost (T : Equiv.Perm Z) (D : Equiv.Perm X) :=
  density {x | T (e x) ≠ e (D x)}

theorem cost_nn (T : Equiv.Perm Z) (D : Equiv.Perm X) : 0 ≤ cost e T D :=
  density_nonneg _

theorem cost_one : cost e 1 1 = 0 := by
  simp [cost,density,points]

theorem cost_mul (T U : Equiv.Perm Z) (D V : Equiv.Perm X) :
    cost e (T*U) (D*V) ≤ cost e T D + cost e U V := by
  have hp (A : Set X) : density (V ⁻¹' A) = density A := by
    unfold density
    congr 2
    simp only [points,card_filter,Set.mem_preimage]
    exact Equiv.sum_comp V (fun x => if x ∈ A then 1 else (0:ℕ))
  unfold cost
  rw [← hp {x | T (e x) ≠ e (D x)}]
  apply density_union_bound
  intro x hx
  by_cases h : U (e x) = e (V x)
  · left
    simp only [Set.mem_setOf_eq,Equiv.Perm.mul_apply,h] at hx
    exact hx
  · exact Or.inr h

theorem cost_transport (P T : Equiv.Perm Z) (D : Equiv.Perm X) :
    cost e (P.trans (T.trans P.symm)) D ≤ cost e P 1 + (cost e T D + cost e P 1) := by
  have he : cost e P.symm 1 = cost e P 1 := by
    unfold cost
    congr 1
    ext x
    change P.symm (e x) ≠ e x ↔ P (e x) ≠ e x
    exact not_congr ((P.symm_apply_eq).trans eq_comm)
  have h := cost_mul e P.symm (T*P) 1 (D*1)
  rw [one_mul,he] at h
  rw [mul_one] at h
  exact h.trans (add_le_add le_rfl (by simpa only [mul_one] using cost_mul e T P D 1))

theorem cost_edit (T : Equiv.Perm Z) (D : Equiv.Perm X) (v : X → X) :
    density {x | T (e x) ≠ e (v x)} ≤ cost e T D + density {x | D x ≠ v x} := by
  apply density_union_bound
  intro x hx
  by_cases h : D x = v x
  · left
    change T (e x) ≠ e (D x)
    rw [h]
    exact hx
  · exact Or.inr h

end Finite

variable {X Z : ℕ → Type} [∀ n, Fintype (X n)] (e : ∀ n, X n ↪ Z n)

def Close (T : ∀ n, Equiv.Perm (Z n)) (D : ∀ n, Equiv.Perm (X n)) :=
  Tendsto (fun n => cost (e n) (T n) (D n)) atTop (𝓝 0)

variable {e} {T U : ∀ n, Equiv.Perm (Z n)} {D V : ∀ n, Equiv.Perm (X n)}

theorem Close.transport {P : ∀ n, Equiv.Perm (Z n)}
    (ht : Close e T D) (hp : Close e P 1) :
    Close e (fun n => (P n).trans ((T n).trans (P n).symm)) D := by
  unfold Close at *
  refine squeeze_zero (fun n => cost_nn _ _ _)
    (fun n => cost_transport (e n) (P n) (T n) (D n)) ?_
  simpa only [Pi.one_apply,add_zero] using hp.add (ht.add hp)

theorem Close.mul (ht : Close e T D) (hu : Close e U V) :
    Close e (fun n => T n * U n) (fun n => D n * V n) := by
  unfold Close at *
  refine squeeze_zero (fun n => cost_nn _ _ _)
    (fun n => cost_mul (e n) (T n) (U n) (D n) (V n)) ?_
  simpa only [add_zero] using ht.add hu

theorem Close.edit (ht : Close e T D) (v : ∀ n, X n → X n)
    (hv : Tendsto (fun n => density {x | D n x ≠ v n x}) atTop (𝓝 0)) :
    Tendsto (fun n => density {x | T n (e n x) ≠ e n (v n x)}) atTop (𝓝 0) := by
  unfold Close at ht
  refine squeeze_zero (fun n => density_nonneg _)
    (fun n => cost_edit (e n) (T n) (D n) (v n)) ?_
  simpa only [add_zero] using ht.add hv

variable {K : Type} (R : ∀ n, K → Equiv.Perm (Z n)) (S : ∀ n, K → Equiv.Perm (X n))

def evaluate (w : List K) (n : ℕ) := (w.map (R n)).prod

theorem close_words (hr : ∀ k, Close e (fun n => R n k) (fun n => S n k)) (w : List K) :
    Close e (evaluate R w) (evaluate S w) := by
  induction w with
  | nil => simp [Close,evaluate,cost_one]
  | cons k w ih => simpa only [evaluate,List.map_cons,List.prod_cons] using (hr k).mul ih

end LinearTest.Pruning.PanelEdits
