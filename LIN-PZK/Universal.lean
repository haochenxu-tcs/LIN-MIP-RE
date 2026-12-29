import Reduction
import LinearTest.BinaryHardwire

/-!
## From a universal family to the language equality

This alternative entry point separates out the remaining construction.
It does not require a gap as a premise. A sequence of strategies with
vanishing loss must yield at least one accepting instance. The programs
in that sequence are allowed to vary. This quantifier is what gives a
single soundness constant for all languages.
-/
noncomputable section
namespace PZK.Universal
open LinearTest.Game LinearTest.Reduction Nat.Partrec Filter
open scoped Topology

abbrev Instance := Code × Word

def acceptsInput (w : Instance) := (w.1.eval (payload w.2)).Dom

/-- High marker bit, length in unary, separator, program and word. -/
def input (w : Instance) : Word :=
  let e := serialize w.1
  [true] ++ List.replicate e.length true ++ [false] ++ e ++ w.2

theorem input_length (w : Instance) :
    (input w).length = w.2.length + 2 * (serialize w.1).length + 2 := by
  simp only [input,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

def sectionOf (G : Instance → LCS) (e : Code) : Family := fun x => G (e,x)

/-- Interface for the sparse tests after allocating fair slots. -/
structure Tests (G : Instance → LCS) : Prop where
  uniform : ∀ e, Uniform (sectionOf G e)
  width : ∀ w, ArityFour (G w)
  support : ∃ K : ℝ, 0 < K ∧ ∀ w,
    (supp (G w) : ℝ) ≤ K * Address.count (input w).length
  slots : ∀ w, (G w).tape ≤ Nat.clog 2 (supp (G w)) + 1
  yes : ∀ w, acceptsInput w → attained (G w)
  recover : ∀ (w : ℕ → Instance) (S : ∀ i, Strategy (G (w i))),
    Tendsto (fun i => 1 - score (S i)) atTop (𝓝 0) → ∃ i, acceptsInput (w i)

variable {G : Instance → LCS}

theorem Tests.gap (h : Tests G) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ w, ¬ acceptsInput w → value (G w) ≤ s := by
  apply (uniform_gap_iff G acceptsInput).mpr
  rintro ⟨w,S,no,vanish⟩
  obtain ⟨i,hi⟩ := h.recover w S vanish
  exact no i hi

theorem Tests.sparse (h : Tests G) (e : Code) : Sparse (sectionOf G e) := by
  obtain ⟨K,hK,hb⟩ := h.support
  apply Address.sparse_of_support (serialize e) hK
  intro x _
  have hm := hb (e,x)
  rw [input_length] at hm
  exact hm

theorem Tests.sharp_output (h : Tests G) (e : Code) :
    Sharp (transform (sectionOf G e) (fun x => h.width (e,x))) := by
  apply sharp_of_counts (h.sparse e)
  · intro x
    have a := block_bounds (G (e,x)) (h.width (e,x))
    exact ⟨a.1,a.2.1⟩
  · intro x
    change (G (e,x)).tape + 8 + 2 ≤ Nat.clog 2 (supp (G (e,x))) + 11
    have := h.slots (e,x)
    omega

/-- The construction of a family satisfying Tests remains a separate
mathematical obligation. No assumption of an existing language equality
is used here. -/
theorem of_tests (h : Tests G) : Theorem10_1 := by
  obtain ⟨s,hs,ht,hn⟩ := h.gap
  obtain ⟨C,hc,hl⟩ := Blocks.loss_bound
  obtain ⟨hp,hu⟩ := threshold hs ht hc
  apply of_precise hp hu
  intro L hL
  obtain ⟨e,he⟩ := binary_program (L := L) hL
  exact promote_output hc hl (h.uniform e) _ (h.sharp_output e)
    (fun x hx => h.yes (e,x) ((he x).mp hx))
    (fun x hx => hn (e,x) (mt (he x).mpr hx))

end PZK.Universal
