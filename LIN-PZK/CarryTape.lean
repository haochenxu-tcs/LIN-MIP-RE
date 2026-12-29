import TupleTape
import CarryRun

/-!
# The four-bin carry experiments as indexed chart tests

All named charts have width one and use the first scalar coordinate.
In particular, multiple occurrences of the same name read one and the
same bin at that coordinate, with no independence assumptions.
-/

noncomputable section
namespace PZK.Carry
open LinearTest LinearTest.ChartsRecovery LinearTest.Chart LinearTest.Table8 Finset
open PZK.Tuple.Template (Section entry entry_read)
open scoped BigOperators Classical

abbrev probeStyle : Style := .inl (.second .x)

variable {J Ω : Type} {M : ℕ} (ty : J → Style)

def probe (f : ∀ j, Section M (ty j)) (j : J) (h : ty j = probeStyle) : Bins M :=
  fun t => (entry h (f j) (unitArg t)).1

variable [Fintype Ω] (op : Ω → Fin 4 → J) (k : Ω → ℕ)

def queries : Tape 8 Style Bin where
  J := J
  Ω := Ω
  ty := ty
  ar _ := 4
  name := op
  off _ _ := 0
  accept i y := carryTest (y 0).1 (y 1).1 (y 2).1 (y 3).1 (k i) = true

theorem queries_limited : Limited (queries ty op k) 4 (univ.image move) := by
  intro i
  refine ⟨le_rfl,fun a => mem_image.mpr ⟨(.zero,.zero),mem_univ _,?_⟩⟩
  rw [move_zero]
  rfl

theorem probe_eq (f : ∀ j, Section M (ty j)) (j : J) (h : ty j = probeStyle)
    (z : Fin 8 → ZMod M) :
    (f j (reduced M (layout (ty j)).v (z + red M 0))).1 = probe ty f j h (z 2) := by
  rw [← entry_read h (f j)]
  change (entry h (f j) (reduced M (shape (.second .x)).v (z + red M 0))).1 = _
  simp only [second_eq,select,red,Pi.add_apply,Pi.zero_apply,Int.cast_zero,add_zero,Function.comp_apply,map_zero]
  rfl

variable [NeZero M]

theorem marginal (b : ZMod M → Bool) :
    Run.rate (fun z : Fin 8 → ZMod M => b (z 2)) = Run.rate b := by
  let H (p : Run.Root M M × Run.Root M M) := Probe.bad (b p.1.2.1 = true)
  have he : (𝔼 z, H (splitRoot M z)) = 𝔼 p, H p :=
    Fintype.expect_equiv (splitRoot M) _ _ (fun _ => rfl)
  refine Eq.trans ?_ (he.trans ?_)
  · rfl
  · simp only [H,Run.mean_pair,Fintype.expect_const,Run.rate]

theorem query_law (h : ∀ i a, ty (op i a) = probeStyle)
    (f : Tape.Tables layout (queries ty op k) M) :
    joint layout (queries ty op k) M f =
      Run.rate (fun p : Ω × ZMod M =>
        carryTest (probe ty f (op p.1 0) (h p.1 0) p.2) (probe ty f (op p.1 1) (h p.1 1) p.2)
          (probe ty f (op p.1 2) (h p.1 2) p.2) (probe ty f (op p.1 3) (h p.1 3) p.2)
          (k p.1)) := by
  let b (i : Ω) (t : ZMod M) :=
    carryTest (probe ty f (op i 0) (h i 0) t) (probe ty f (op i 1) (h i 1) t)
      (probe ty f (op i 2) (h i 2) t) (probe ty f (op i 3) (h i 3) t) (k i)
  have hr : Run.rate (fun p : Ω × ZMod M => b p.1 p.2) = 𝔼 i, Run.rate (b i) :=
    Run.mean_pair _
  refine Eq.trans ?_ hr.symm
  unfold joint torusLoss
  apply expect_congr rfl
  intro i _
  rw [← marginal,rate_expect,Run.rate]
  apply expect_congr rfl
  intro z _
  dsimp only [queries,b]
  rw [probe_eq ty f _ (h i 0),probe_eq ty f _ (h i 1),
      probe_eq ty f _ (h i 2),probe_eq ty f _ (h i 3)]
  simp only [Probe.bad]

end PZK.Carry
