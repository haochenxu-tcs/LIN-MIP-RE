import LinearTest.TableCheck

/-! # A single finite access list for the rational gate system

The wire index, or the index of a correction triple, features in the
name. Thus every use of a register has the same cells at every root. -/
noncomputable section
namespace LinearTest.Table8
open ChartsRecovery Chart Finset Run
open scoped Classical BigOperators

variable {α : Type} [Fintype α] (u : α) (C : List (Registers.Gate α))
    {M : ℕ} [NeZero M]

abbrev Key := α ⊕ Fin C.length
abbrev Addr := Key C × Kind
abbrev Slot := Addr C × Step

def slotIndex := Fintype.equivFin (Slot C)

def decision (y : Fin (Fintype.card (Slot C)) → Bin) : Bool :=
  testAt u C (fun i k t => y (slotIndex C ((.inl i,k),t)))
    (fun i k t => y (slotIndex C ((.inr i,k),t)))

def queries : Tape 8 Kind Bin where
  J := Addr C
  Ω := Unit
  ty := Prod.snd
  ar _ := Fintype.card (Slot C)
  name _ t := ((slotIndex C).symm t).1
  off _ t := shift ((slotIndex C).symm t).2
  accept _ y := decision u C y = true

theorem small_list : Limited (queries u C) (Fintype.card (Slot C)) (univ.image shift) :=
  fun _ => ⟨le_rfl,fun _ => mem_image_of_mem _ (mem_univ _)⟩

def files (f : Tape.Tables shape (queries u C) M) (i : Key C) : Bundle M :=
  fun k => f (i,k)

def values (f : Tape.Tables shape (queries u C) M) (i : α) := reg (files u C f (.inl i))
def aux (f : Tape.Tables shape (queries u C) M) (j : Fin C.length) :=
  (reg (files u C f (.inr j))).B

omit [NeZero M] in
theorem decision_observe (f : Tape.Tables shape (queries u C) M) (z : Fin 8 → ZMod M) :
    decision u C (fun t =>
      let a := (slotIndex C).symm t
      f a.1 (reduced M (shape a.1.2).v (z + red M (shift a.2)))) =
      check u (values u C f) C (aux u C f) (root z) := by
  refine Eq.trans ?_ (check_observe u (fun i => files u C f (.inl i)) C
    (fun j => files u C f (.inr j)) z)
  unfold decision
  congr 1
  · funext i k t
    dsimp only
    rw [Equiv.symm_apply_apply]
    rfl
  · funext j k t
    dsimp only
    rw [Equiv.symm_apply_apply]
    rfl

theorem joint_check (f : Tape.Tables shape (queries u C) M) :
    joint shape (queries u C) M f = Run.rate (check u (values u C f) C (aux u C f)) := by
  refine Eq.trans ?_ (marginal _)
  unfold joint torusLoss
  dsimp only [queries]
  rw [Fintype.expect_const]
  apply congrArg ChartsRecovery.rate
  funext z
  exact congrArg (· = true) (decision_observe u C f z)

theorem rational_tables (f : Tape.Tables shape (queries u C) M)
    (h : joint shape (queries u C) M f ≤ 1/10^16) :
    ∃ x, Registers.Solves C x ∧ ∀ i, (x i : ℝ) = 1024 * (values u C f i).read.w := by
  rw [joint_check] at h
  exact rational u _ C _ h

end LinearTest.Table8
