import LinearTest.RationalPR
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Exact complex arithmetic and dense finite witnesses (P §6)

An encoded complex number is a pair of rational codes. A candidate input to
the bounded-dimensional evaluator is a finite list of pairs. Reading beyond
the last entry returns zero. The resulting functions are dense in the product
topology on ℕ → ℂ, so every strict open test with a witness has a finite
rational witness.
-/
noncomputable section
namespace LinearTest.RationalPR

open Filter Set
open scoped Topology BigOperators

variable {α β : Type} [Primcodable α] [Primcodable β]

def CpxPR (f : α → ℂ) : Prop :=
  RatPR (fun a => (f a).re) ∧ RatPR (fun a => (f a).im)

namespace CpxPR

variable {f g : α → ℂ}

theorem re (hf : CpxPR f) : RatPR (fun a => (f a).re) := hf.1

theorem im (hf : CpxPR f) : RatPR (fun a => (f a).im) := hf.2

theorem of_eq (hf : CpxPR f) (h : ∀ a, f a = g a) : CpxPR g :=
  funext h ▸ hf

theorem comp {c : β → α} (hf : CpxPR f) (hc : Primrec c) :
    CpxPR (fun b => f (c b)) := ⟨hf.re.comp hc, hf.im.comp hc⟩

theorem add (hf : CpxPR f) (hg : CpxPR g) : CpxPR (fun a => f a + g a) :=
  ⟨hf.re.add hg.re, hf.im.add hg.im⟩

theorem sub (hf : CpxPR f) (hg : CpxPR g) : CpxPR (fun a => f a - g a) :=
  ⟨hf.re.sub hg.re, hf.im.sub hg.im⟩

theorem neg (hf : CpxPR f) : CpxPR (fun a => -f a) :=
  ⟨hf.re.neg, hf.im.neg⟩

theorem mul (hf : CpxPR f) (hg : CpxPR g) : CpxPR (fun a => f a * g a) :=
  ⟨(hf.re.mul hg.re).sub (hf.im.mul hg.im), (hf.re.mul hg.im).add (hf.im.mul hg.re)⟩

theorem star (hf : CpxPR f) : CpxPR (fun a => star (f a)) := by
  rw [Complex.star_def]
  exact ⟨hf.re, hf.im.neg⟩

theorem realCast {u : α → ℝ} (hu : RatPR u) : CpxPR (fun a => (u a : ℂ)) :=
  ⟨hu, RatPR.zero⟩

theorem zero : CpxPR (fun _ : α => (0 : ℂ)) := ⟨RatPR.zero, RatPR.zero⟩

theorem one : CpxPR (fun _ : α => (1 : ℂ)) := ⟨RatPR.one, RatPR.zero⟩

theorem ite {p : α → Prop} [DecidablePred p] (hp : PrimrecPred p)
    (hf : CpxPR f) (hg : CpxPR g) : CpxPR (fun a => if p a then f a else g a) := by
  exact ⟨(RatPR.ite hp hf.re hg.re).of_eq (fun a => by by_cases h : p a <;> simp [h]),
    (RatPR.ite hp hf.im hg.im).of_eq (fun a => by by_cases h : p a <;> simp [h])⟩

theorem sum {u : α × ℕ → ℂ} {n : α → ℕ} (hu : CpxPR u) (hn : Primrec n) :
    CpxPR (fun a => ∑ i ∈ Finset.range (n a), u (a,i)) := by
  exact ⟨(hu.re.sum hn).of_eq (fun _ => (Complex.re_sum _ _).symm),
    (hu.im.sum hn).of_eq (fun _ => (Complex.im_sum _ _).symm)⟩

end CpxPR

abbrev Tape := List (Code × Code)

def read (w : Tape) (i : ℕ) : ℂ :=
  let c := w[i]?.getD ((0, 0, 0), (0, 0, 0))
  Complex.mk (val c.1) (val c.2)

theorem read_pr {w : α → Tape} {i : α → ℕ} (hw : Primrec w) (hi : Primrec i) :
    CpxPR (fun a => read (w a) (i a)) := by
  have hc := Primrec.option_getD.comp (Primrec.list_getElem?.comp hw hi)
    (Primrec.const ((0,0,0),(0,0,0)))
  exact ⟨RatPR.val (Primrec.fst.comp hc), RatPR.val (Primrec.snd.comp hc)⟩

theorem read_ofFn {n : ℕ} (c : Fin n → Code × Code) {i : ℕ} (hi : i < n) :
    read (List.ofFn c) i = Complex.mk (val (c ⟨i,hi⟩).1) (val (c ⟨i,hi⟩).2) := by
  simp [read, List.getElem?_ofFn, hi]

theorem read_past (w : Tape) {i : ℕ} (hi : w.length ≤ i) : read w i = 0 := by
  simp [read, List.getElem?_eq_none hi, val]
  rfl

/-- At stage n only addresses less than n are stored. For every fixed
address the real and imaginary coordinates are eventually the corresponding
rational approximants. -/
theorem approximate (z : ℕ → ℂ) :
    ∃ w : ℕ → Tape, (∀ n, (w n).length = n) ∧ Tendsto (fun n => read (w n)) atTop (𝓝 z) := by
  choose r _ _ hr using fun i => Real.exists_seq_rat_strictMono_tendsto (z i).re
  choose s _ _ hs using fun i => Real.exists_seq_rat_strictMono_tendsto (z i).im
  choose c hc using val_surj
  let digits (n : ℕ) := fun i : Fin n => (c (r i.val n), c (s i.val n))
  refine ⟨fun n => List.ofFn (digits n), fun n => List.length_ofFn, tendsto_pi_nhds.mpr ?_⟩
  intro i
  have hu := (Complex.continuous_ofReal.tendsto _).comp (hr i)
  have hv := (Complex.continuous_ofReal.tendsto _).comp (hs i)
  have ht := hu.add (hv.mul_const Complex.I)
  rw [Complex.re_add_im] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  dsimp only [Function.comp_apply]
  rw [read_ofFn _ hn]
  simp only [digits, hc]
  exact Complex.re_add_im (Complex.mk (r i n : ℝ) (s i n : ℝ))

theorem dense_read : DenseRange (fun w : Tape => read w) := by
  intro z
  obtain ⟨w, _, hw⟩ := approximate z
  exact mem_closure_of_tendsto hw (Eventually.of_forall fun n => ⟨w n, rfl⟩)

end LinearTest.RationalPR
