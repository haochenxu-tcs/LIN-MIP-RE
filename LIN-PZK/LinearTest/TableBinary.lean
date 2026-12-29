import LinearTest.TableCircuit

/-! # From joint bit failure to exact rational gate solutions -/
noncomputable section
namespace LinearTest.Table8
open ChartsRecovery Chart Finset Run
open scoped Classical BigOperators

def binEquiv : Fin 50 ⊕ Fin 51 ≃ Fin 101 := finSumFinEquiv

def dec (b : Fin 101 → Bool) : Bin :=
  (decodeBin (fun i : Fin 50 => b (binEquiv (.inl i))),
    decodeBin (fun i : Fin 51 => b (binEquiv (.inr i))))

def enc (b : Bin) (j : Fin 101) : Bool :=
  Sum.elim (encodeBin (n := 50) (by decide) b.1)
    (encodeBin (n := 51) (by decide) b.2) (binEquiv.symm j)

theorem enc_dec : Function.LeftInverse dec enc := by
  intro b
  simp only [dec,enc,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  exact Prod.ext (decode_encode _ b.1) (decode_encode _ b.2)

variable {α : Type} [Fintype α] (u : α) (C : List (Registers.Gate α))
    {M : ℕ} [NeZero M]

def bits := binary (queries u C) dec

theorem limit : Limited (bits u C) (Fintype.card (Slot C) * 101) (univ.image shift) :=
  bounded_bits _ _ (small_list u C)

theorem bit_law (f : Tape.Tables shape (bits u C) M) :
    let g := unpack shape (queries u C) dec f
    joint shape (bits u C) M f = Run.rate (check u (values u C g) C (aux u C g)) :=
  (binary_law ..).trans (joint_check ..)

theorem bit_sound (f : Tape.Tables shape (bits u C) M)
    (h : joint shape (bits u C) M f ≤ 1/10^16) :
    ∃ x, Registers.Solves C x ∧ ∀ i, (x i : ℝ) =
      1024 * (values u C (unpack shape (queries u C) dec f) i).read.w :=
  rational_tables u C _ ((binary_law ..).symm.le.trans h)

theorem bin_to_bits (g : Tape.Tables shape (queries u C) M) :
    ∃ f : Tape.Tables shape (bits u C) M,
      joint shape (bits u C) M f = Run.rate (check u (values u C g) C (aux u C g)) :=
  ⟨pack shape _ dec enc g,(pack_law shape _ dec enc enc_dec g).trans (joint_check ..)⟩

end LinearTest.Table8
