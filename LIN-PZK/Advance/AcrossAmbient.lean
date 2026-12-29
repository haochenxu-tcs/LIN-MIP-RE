import Advance.AcrossSize
import Advance.AcrossGlobal

/-! # The common finite extension preserves the original trajectories exactly. -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass PanelRepair Expand Hon.FiniteImage Test Atom Hamming
open Words (word)
open scoped Classical Topology
set_option maxHeartbeats 95000

namespace Halo
section Words
variable {Z D : Type} (R : Type)

def moveHom : Perm Z →* Perm (Z ⊕ R) where
  toFun := move R
  map_one' := by ext x; cases x <;> rfl
  map_mul' _ _ := by ext x; cases x <;> rfl

theorem move_word (U : D → Perm Z) (w : W D) :
    move R (word (orient U) w) = word (orient (fun d => move R (U d))) w := by
  change moveHom R (word (orient U) w) = _
  induction w with
  | nil => exact map_one _
  | cons x w ih =>
    rw [word,map_mul,ih,word]
    congr 1
    simp only [orient]
    split
    · rfl
    · exact map_inv _ _

theorem move_cost [Fintype Z] [Fintype R] [Nonempty Z] (p q : Perm Z) :
    d (move R p) (move R q) ≤ d p q := by
  have he : {z | move R p z ≠ move R q z} = base Z R '' {z | p z ≠ q z} := by
    ext z
    rcases z with z|w
    · simp [base,move]
    · simp [base,move]
  rw [d,he]
  exact image_small _ _
end Words

variable {C Z : ℕ → Type} {X W V : ∀ i, C i → Type}
    [∀ i, Fintype (C i)] [∀ i, Fintype (Z i)] [∀ i c, Fintype (W i c)]
    (e : ∀ i c, X i c ↪ Z i) (α : ∀ i c, X i c ↪ W i c) (γ : ∀ i c, V i c ↪ W i c)

def large : Prop :=
  FullRange (fun i => base (Z i) (Pieces (α i))) ∧
  Tendsto (fun i => density (missing (core (e i) (α i) (γ i)))) atTop (𝓝 0)

theorem large_of_loss {ε : ℕ → ℝ} (ht : Tendsto ε atTop (𝓝 0))
    (hc : Tendsto (fun i => density (missing (e i))) atTop (𝓝 0))
    (h : ∀ i, loss (e i) (α i) (γ i) (ε i)) : large e α γ := by
  have hu := hc.add ht
  rw [add_zero] at hu
  exact ⟨squeeze_zero (fun _ => density_nonneg _) (fun i => (h i).1) ht,
    squeeze_zero (fun _ => density_nonneg _) (fun i => (h i).2) hu⟩

end Halo
namespace Network
variable {Γ I D J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ η : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ) (hG : Regulated N.G η) (z : ∀ i, J → Perm (X i))
    {r : ℕ → ℕ} {ε : ℕ → ℝ} (R : N.Sheet hG z r ε)

theorem word_eq (w : W D) (i : ℕ) :
    N.step hG z R w i = word (orient (fun d => Store.move (T.S (r i)) (R i) (U (r i) d))) w :=
  Halo.move_word _ (U (r i)) w

theorem ambient [∀ i, Nonempty (X i)] (he : ∀ i, 0 < ε i) (ht : Tendsto ε atTop (𝓝 0))
    (hr : Tendsto r atTop l) :
    Halo.large (fun i => Store.raw (T.S (r i))) (fun i A => (R i A).e)
      (fun i => Store.rest (T.S (r i)) (R i)) := by
  apply Halo.large_of_loss _ _ _ ht _ (fun i => Store.budget _ (R i) (he i).le)
  simp_rw [Store.missing_raw]
  exact T.cover.comp hr

end Network
end LinearTest.Path
