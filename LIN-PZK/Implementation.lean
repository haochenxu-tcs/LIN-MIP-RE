import Plans
import LocalSpec
import Descriptor
import Pick

/-!
# The canonical sampler implements exactly the block game

The sampler sends the tagged names of the descriptors. Its canonical game
groups tapes by equality of the public names. We compare *all* such equalities
including column names in distinct rows. A permutation of fair tapes
couples the eight low bits of the algorithm to the abstract slot law.
-/

noncomputable section
namespace PZK
open LinearTest.Game LinearTest.Canon LinearTest.Flat PZK.Blocks PZK.Sampling

variable (G : LCS) (h : ArityFour G)

private theorem width_bound (q : Row G) : width G q ≤ 4 := by
  cases q <;> simp [width]

private theorem descriptor_label (q : Row G) (i : Fin (width G q)) :
    (descriptor G q).label ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩ =
      Names.variableCode G (decode G (port G q i)) := by
  have hi := i.isLt.trans_le (width_bound G q)
  simp [descriptor, Nat.mod_eq_of_lt hi, i.isLt]

private theorem descriptor_distinct (q : Row G) (hs : (descriptor G q).single = false)
    (a b : ℕ) (ha : a < 4) (hb : b < 4)
    (he : (descriptor G q).label ⟨a%4,Nat.mod_lt _ (by decide)⟩ =
          (descriptor G q).label ⟨b%4,Nat.mod_lt _ (by decide)⟩) :
    a = b := by
  have hw : width G q = 4 := by
    cases q <;> simp [descriptor, width] at hs ⊢
  let i : Fin (width G q) := ⟨a, hw.symm ▸ ha⟩
  let j : Fin (width G q) := ⟨b, hw.symm ▸ hb⟩
  have hc := (descriptor_label G q i).symm.trans (he.trans (descriptor_label G q j))
  exact congrArg Fin.val (port_inj G q (decode_inj G (Names.variableCode_inj G hc)))

def descriptorSampler : Sampler where
  tape := G.tape + 8
  name j := [(descriptor G (chosen G j)).name]
  label j a := [(descriptor G (chosen G j)).label ⟨a%4, Nat.mod_lt _ (by decide)⟩]
  single j := (descriptor G (chosen G j)).single
  rhs j := (descriptor G (chosen G j)).rhs
  coherent i j _ _ he := by
    have hc : chosen G i = chosen G j := Names.row_inj G (List.singleton_inj.mp he)
    rw [hc]
    exact ⟨rfl,rfl,fun _ _ => rfl⟩
  distinct i _ hs a b ha hb he :=
    descriptor_distinct G _ hs a b ha hb (List.singleton_inj.mp he)

theorem descriptor_sameDraw :
    Nonempty (SameDraw (descriptorSampler G).game (game G h) PUnit PUnit) := by
  let S := descriptorSampler G
  let H := game G h
  obtain ⟨coins,hc⟩ := chosen_couple G h
  let e : Tape S.tape ≃ Tape H.tape := (bitsEquiv _).trans coins.symm
  have selected (t : Tape S.tape) :
      H.draw (e t) = rowCode G (chosen G (bitsEquiv _ t).val) := by
    change rowCode G (draw G h (coins.symm (bitsEquiv _ t))) = _
    rw [hc, coins.apply_symm_apply]
    rfl
  have publicRow (t : Tape S.tape) :
      chosen G (bitsEquiv _ t).val = (rowCode G).symm (H.draw (e t)) := by
    rw [selected, Equiv.symm_apply_apply]
  have aliasEq (t u : Tape S.tape) :
      S.game.draw t = S.game.draw u ↔ H.draw (e t) = H.draw (e u) := by
    rw [S.draw_eq, selected, selected, (rowCode G).injective.eq_iff]
    exact List.singleton_inj.trans (Names.row_inj G).eq_iff
  have arityEq (t : Tape S.tape) :
      S.game.arity (S.game.draw t) = H.arity (H.draw (e t)) := by
    rw [S.draw_arity]
    change (if (descriptor G (chosen G (bitsEquiv _ t).val)).single then 1 else 4) =
      width G ((rowCode G).symm (H.draw (e t)))
    rw [← publicRow]
    cases chosen G (bitsEquiv _ t).val <;> simp [descriptor, width]
  have rhsEq (t : Tape S.tape) :
      S.game.rhs (S.game.draw t) = H.rhs (H.draw (e t)) := by
    rw [S.draw_rhs]
    exact congrArg (rhs G) (publicRow t)
  have labelEq (t : Tape S.tape) (i : Fin (H.arity (H.draw (e t)))) :
      S.label (bitsEquiv _ t).val i.val =
        [Names.variableCode G (decode G (H.port (H.draw (e t)) i))] := by
    change [(descriptor G (chosen G (bitsEquiv _ t).val)).label
        ⟨i.val%4, Nat.mod_lt _ (by decide)⟩] = _
    rw [publicRow]
    exact congrArg (fun x => [x]) (descriptor_label G _ i)
  refine ⟨⟨Equiv.prodCongr e (Equiv.refl PUnit),fun t u => aliasEq t.1 u.1,
    fun t => arityEq t.1, fun t => rhsEq t.1, ?_⟩⟩
  intro t u i j
  apply (S.port_eq t.1 u.1 i j).trans
  let a := Fin.cast (arityEq t.1) i
  let b := Fin.cast (arityEq u.1) j
  change S.label (bitsEquiv S.tape t.1).val a.val = S.label (bitsEquiv S.tape u.1).val b.val ↔
      H.port (H.draw (e t.1)) a = H.port (H.draw (e u.1)) b
  rw [labelEq, labelEq, List.singleton_inj, (Names.variableCode_inj G).eq_iff,
    (decode_inj G).eq_iff]

/-- The fixed table and expression evaluator give all four fields of
every record, including those at numerical indices beyond the tape range. -/
theorem descriptor_compiled : Compiled plans G h (descriptorSampler G) where
  tape := rfl
  name j := by rw [readRow_eq]; rfl
  label j a := by rw [readRow_eq]; rfl
  single j := by rw [readRow_eq]; rfl
  rhs j := by rw [readRow_eq]; rfl

theorem implements :
    ∃ S : Sampler, Compiled plans G h S ∧ Nonempty (SameDraw S.game (game G h) PUnit PUnit) :=
  ⟨descriptorSampler G, descriptor_compiled G h, descriptor_sameDraw G h⟩

end PZK
