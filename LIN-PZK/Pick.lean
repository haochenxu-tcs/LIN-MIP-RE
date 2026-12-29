import BlockGame
import Coupling
import LinearTest.BitTable
import Mathlib.Data.FinEnum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Explicit slot lookup for the transformed sampler

The low eight bits address a table of the cycle and increasing-pair checks.
Every index past the end selects the common singleton. The original sampler
reads the remaining high bits.
-/

namespace PZK
open LinearTest.Game Blocks Sampling Finset
open scoped BigOperators

abbrev SlotAt (n : ℕ) :=
  Fin (5*n) ⊕ {p : Fin (5*n) × Fin (5*n) // p.1.val < p.2.val}

/-- A computable finite lookup. At the arities of interest the entire table
has at most 210 entries. It uses the same order at all rows of a given arity. -/
def pick (n : ℕ) (j : ℕ) : Option (SlotAt n) :=
  if h : j < FinEnum.card (SlotAt n) then some (FinEnum.equiv.symm ⟨j,h⟩)
  else none

noncomputable section

def chosen (G : LCS) (i : ℕ) : Row G :=
  let r := base G (fun j => LinearTest.Flat.bits (i/256) j.val)
  (pick (G.arity r.val) (i%256)).map (Sigma.mk r)

theorem pick_total (n : ℕ) (h : Fintype.card (SlotAt n) ≤ 256)
    (f : Option (SlotAt n) → ℝ) :
    (∑ i : Fin 256, f (pick n i.val)) =
      ((256 - Fintype.card (SlotAt n) : ℕ) : ℝ) * f none + ∑ t, f (some t) := by
  let c := FinEnum.card (SlotAt n)
  have he : c = Fintype.card (SlotAt n) := FinEnum.card_eq_fintypeCard
  have hc : c ≤ 256 := he.le.trans h
  let g (j : ℕ) := f (pick n j)
  have hu : ∑ i ∈ range c, g i = ∑ t, f (some t) := by
    rw [← Fin.sum_univ_eq_sum_range g]
    apply Fintype.sum_equiv (FinEnum.equiv (α := SlotAt n)).symm
    intro i
    exact congrArg f (dif_pos i.isLt)
  have hp : ∑ i ∈ range (256 - c), g (c+i) = ((256 - c : ℕ) : ℝ) * f none := by
    have hg (j : ℕ) : g (c+j) = f none :=
      congrArg f (dif_neg (not_lt.mpr (Nat.le_add_right c j)))
    simp only [hg, sum_const,card_range,nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range g]
  calc
    _ = ∑ i ∈ range (c + (256-c)), g i := by rw [Nat.add_sub_of_le hc]
    _ = _ := by rw [sum_range_add, hu, hp, he, add_comm]

/-- Read a numerical tape as high original bits and eight low slot bits. -/
def cut (k : ℕ) : Fin (2^(k+8)) ≃ Tape k × Fin 256 :=
  ((finCongr (show 2^(k+8) = 2^k*256 by rw [pow_add]; rfl)).trans
    finProdFinEquiv.symm).trans
    (Equiv.prodCongr (LinearTest.Flat.bitsEquiv k).symm (Equiv.refl _))

theorem chosen_exact (G : LCS) (h : ArityFour G) (f : Row G → ℝ) :
    (𝔼 b : Fin (2^(G.tape+8)), f (chosen G b.val)) = 𝔼 a,
      (((256 - Fintype.card (Slot G (base G a)) : ℕ) : ℝ) * f none +
       ∑ i : Slot G (base G a), f (some ⟨base G a,i⟩)) / 256 := by
  let g (r : Support G) (j : Fin 256) :=
    f ((pick (G.arity r.val) j.val).map (Sigma.mk r))
  refine (Fintype.expect_equiv (cut G.tape) _
    (fun p => g (base G p.1) p.2) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ,expect_product]
  refine expect_congr rfl fun a _ => ?_
  let r := base G a
  have hs : Fintype.card (SlotAt (G.arity r.val)) ≤ 256 :=
    (slot_card G h r).trans (by decide)
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat]
  exact congrArg (fun x : ℝ => x/256)
    (pick_total (G.arity r.val) hs (fun o => f (o.map (Sigma.mk r))))

/-- Renumbering the fair tapes couples the concrete algorithm to the game
used in the strategy and soundness proofs. -/
theorem chosen_couple (G : LCS) (h : ArityFour G) :
    ∃ coins : Tape (G.tape+8) ≃ Fin (2^(G.tape+8)),
      ∀ t, draw G h t = chosen G (coins t).val :=
  Sampling.couple (draw G h) (fun i : Fin (2^(G.tape+8)) => chosen G i.val)
    (by rw [tape_card,Fintype.card_fin])
    (fun f => (draw_exact G h f).trans (chosen_exact G h f).symm)

end
end PZK
