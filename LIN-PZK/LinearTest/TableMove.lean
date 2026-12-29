import LinearTest.TableCheck
import LinearTest.NestedShapes
import LinearTest.RunAt

/-! # Lifting the inner shifts into the last four coordinates -/
noncomputable section
namespace LinearTest.Table8
open ChartsRecovery Chart Finset
open scoped Classical BigOperators

abbrev Style := Kind ⊕ Outer × Kind
def layout : Style → Shape 8 := Sum.elim shape fullShape

abbrev Move := Step × Step

def extend (v : Fin 8 → ℤ) : Fin 8 → ℤ := ![0,0,0,0,v 0,v 1,v 2,v 3]

def move (u : Move) := shift u.1 + extend (shift u.2)

variable {M L : ℕ}

theorem move_zero (s : Step) : move (s,.zero) = shift s := by
  have h : extend 0 = 0 := by funext i; fin_cases i <;> rfl
  simp [move,shift,h]

theorem move_first (z : Fin 8 → ZMod M) (s t : Step) :
    let y := z + red M (move (s,t))
    let a := z + red M (shift s)
    (y 0,y 1) = (a 0,a 1) := by
  simp [move,red_add,red,extend]; exact ⟨rfl,rfl⟩

theorem move_last (z : Fin 8 → ZMod M) (s t : Step) :
    last (z + red M (move (s,t))) = last z + red M (shift t) := by
  funext i
  fin_cases i <;> cases s <;> cases t <;> simp [last,move,red,extend,shift,axis,Pi.single_apply, Matrix.vecHead, Matrix.vecTail]

def combined (L M : ℕ) : Run.Pair L × (Fin 8 → ZMod M) ≃ Run.AtRoot L M :=
  Equiv.prodCongr (Equiv.refl _) (splitRoot M)

theorem reindex [NeZero L] [NeZero M] (c : Run.AtRoot L M → Bool) :
    Run.rate (fun p => c (combined L M p)) = Run.rate c := by
  rw [Run.rate,Run.rate,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    Fintype.card_congr (combined L M)]
  exact congrArg (fun x : ℝ => x / Fintype.card (Run.AtRoot L M))
    ((combined L M).sum_comp fun z => Probe.bad (c z = true))

end LinearTest.Table8
