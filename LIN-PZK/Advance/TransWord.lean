import Advance.TransMoves

/-! # Fixed words in the completed permutations on numbered copies.
Both orientations use the same edge cost. A comparison of words
needs endpoint agreement only on pairs of actual matching chains. -/
noncomputable section
set_option maxHeartbeats 60000
set_option synthInstance.maxSize 2048
namespace LinearTest.Expand.Stage.Cut
open Equiv ExpanderMass Finset Regroup Hamming Decomp Test Atom
open Words (word)
open scoped Classical BigOperators
variable {G I Ω R D : Type} [Fintype I] [Fintype Ω] {a : I → G} {h : ℝ} {p : ℕ}
    (s : Stage a h Ω) (f : Ω → ZMod p) (α : ℝ)
    (r : Cut.Signal s f α → R) (u : Perm Ω) (δ : ℝ)

theorem reverse (j : Ranks r) (x y : Copies s f α r j) :
    numbered s f α r u⁻¹ δ j x y ↔ numbered s f α r u δ j y x :=
  ⟨fun h => ⟨by simpa only [inv_inv] using h.1.symm,h.2.symm⟩,
   fun h => ⟨h.1.symm,h.2.symm⟩⟩

variable (U : D → Perm Ω) (δ : ℝ) (π : ∀ j, D → Perm (Copies s f α r j))

def Walk (j : Ranks r) (w : W D) (x y : Copies s f α r j) :=
  s.Chain U δ w x.1.val.val y.1.val.val ∧ x.2.val = y.2.val

theorem walk_cons {j : Ranks r} {w : W D} {z : D × Bool} {x y t : Copies s f α r j}
    (hw : Walk s f α r U δ j w x y)
    (hz : numbered s f α r (orient U z) δ j y t) :
    Walk s f α r U δ j (z::w) x t :=
  ⟨chain_cons.mpr ⟨_,hw.1,hz.1⟩,hw.2.trans hz.2⟩

theorem walk_compare {v w : W D}
    (he : ∀ A B C, s.Chain U δ v A B ∧ s.Chain U δ w A C → B = C)
    {j : Ranks r} {x y t : Copies s f α r j}
    (hv : Walk s f α r U δ j v x y) (hw : Walk s f α r U δ j w x t) : y = t :=
  copies_eq s f α r j (he _ _ _ ⟨hv.1,hw.1⟩) (hv.2.symm.trans hw.2)

def lost (j : Ranks r) (w : W D) : Set (Copies s f α r j) :=
  {x | ¬ Walk s f α r U δ j w x (word (orient (π j)) w x)}

variable [DecidableEq R]

private theorem backward {T : Type} [Fintype T] (v : Perm T) (P Q : T → T → Prop)
    (he : ∀ x y, P x y ↔ Q y x) :
    density {x | ¬ P x (v⁻¹ x)} = density {x | ¬ Q x (v x)} := by
  rw [← pull_perm v {x | ¬ P x (v⁻¹ x)}]
  simp only [Set.preimage_setOf_eq,Perm.inv_apply_self,he]

private theorem empty_mass {T : Type} [Fintype T] :
    density (∅ : Set T) = 0 := by simp [density,points]

theorem moveCost_reverse (σ : ∀ j, Perm (Copies s f α r j)) :
    moveCost s f α r u⁻¹ δ (fun j => (σ j)⁻¹) = moveCost s f α r u δ σ := by
  unfold moveCost
  refine sum_congr rfl (fun j _ => congrArg (fun b => weight r (Cut.signalSize s f α) j * b) ?_)
  exact backward (σ j) _ _ (Cut.reverse s f α r u δ j)

theorem moveCost_orient (z : D × Bool) :
    moveCost s f α r (orient U z) δ (fun j => orient (π j) z) =
    moveCost s f α r (U z.1) δ (fun j => π j z.1) := by
  rcases z with ⟨d,b⟩
  cases b
  · exact moveCost_reverse s f α r (U d) δ (fun j => π j d)
  · rfl

def walkCost (w : W D) := ∑ j, weight r (Cut.signalSize s f α) j *
  density (lost s f α r U δ π j w)

theorem lost_cons (j : Ranks r) (z : D × Bool) (w : W D) :
    density (lost s f α r U δ π j (z::w)) ≤ density (lost s f α r U δ π j w) +
      density {y | ¬ numbered s f α r (orient U z) δ j y (orient (π j) z y)} := by
  rw [← pull_perm (word (orient (π j)) w)
    {y | ¬ numbered s f α r (orient U z) δ j y (orient (π j) z y)}]
  apply density_union_bound
  intro x hx
  by_contra he
  apply hx
  exact walk_cons s f α r U δ (j:=j) (w:=w) (z:=z) (x:=x)
    (y:=word (orient (π j)) w x) (t:=orient (π j) z (word (orient (π j)) w x))
    (not_not.mp (fun h => he (Or.inl h))) (not_not.mp (fun h => he (Or.inr h)))

theorem walkCost_cons (z : D × Bool) (w : W D) :
    walkCost s f α r U δ π (z::w) ≤ walkCost s f α r U δ π w +
      moveCost s f α r (U z.1) δ (fun j => π j z.1) := by
  rw [← moveCost_orient s f α r U δ π z]
  unfold walkCost moveCost
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (lost_cons s f α r U δ π j z w) (weight_nonneg ..)

theorem walkCost_nil : walkCost s f α r U δ π [] = 0 := by
  unfold walkCost
  apply sum_eq_zero
  intro j _
  have he : lost s f α r U δ π j [] = ∅ := by
    ext x
    exact iff_of_false (fun hn => hn ⟨rfl,rfl⟩) (fun h => h)
  rw [he,empty_mass,mul_zero]

theorem walkCost_bound (w : W D) :
    walkCost s f α r U δ π w ≤
      (w.map fun z => moveCost s f α r (U z.1) δ (fun j => π j z.1)).sum := by
  induction w with
  | nil => rw [walkCost_nil]; exact le_rfl
  | cons z w ih =>
    rw [List.map_cons,List.sum_cons,add_comm]
    exact (walkCost_cons s f α r U δ π z w).trans (add_le_add ih le_rfl)

theorem compare_words (v w : W D)
    (he : ∀ A B C, s.Chain U δ v A B ∧ s.Chain U δ w A C → B = C) :
    (∑ j, weight r (Cut.signalSize s f α) j *
      d (word (orient (π j)) v) (word (orient (π j)) w)) ≤
       walkCost s f α r U δ π v + walkCost s f α r U δ π w := by
  unfold walkCost
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg ..)
  apply density_union_bound
  intro x hx
  by_contra hn
  exact hx (walk_compare s f α r U δ he (j:=j) (x:=x)
    (y:=word (orient (π j)) v x) (t:=word (orient (π j)) w x)
    (not_not.mp (fun h => hn (Or.inl h))) (not_not.mp (fun h => hn (Or.inr h))))

end LinearTest.Expand.Stage.Cut
