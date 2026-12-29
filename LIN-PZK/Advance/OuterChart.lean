import Advance.OuterPhi
import LinearTest.SmoothProduct

/-! A fixed Kazhdan cover on the integral chart's actual controls. This
does not assert that the cover is isomorphic to the integral chart. -/
noncomputable section
set_option synthInstance.maxSize 4096
namespace LinearTest.Hon.Generate
open Test Words BitGame Draw
open scoped Classical

variable (r : ℕ)

theorem chartProperty : RelativeT.Property (ChartGroup r) ⊤ :=
  Levi.external_property (d:=3) (by decide) r Kazhdan.sl3_property Kazhdan.sl3_property

def chartR : Finset (FreeGroup (Controls r)) :=
  (Kazhdan.Cover.finite_relations _ (controls r) (chartProperty r)).choose

abbrev ChartCover := PresentedGroup (chartR r : Set (FreeGroup (Controls r)))

theorem chartR_true : ∀ x ∈ chartR r, FreeGroup.lift motion x = 1 :=
  (Kazhdan.Cover.finite_relations _ (controls r) (chartProperty r)).choose_spec.1

theorem chartT : RelativeT.Property (ChartCover r) ⊤ :=
  (Kazhdan.Cover.finite_relations _ (controls r) (chartProperty r)).choose_spec.2

def chartMap : ChartCover r →* ChartGroup r := PresentedGroup.toGroup (chartR_true r)

theorem chartMap_surjective : Function.Surjective (chartMap r) :=
  OuterKit.surj _ (controls r) (R := ↑(chartR r)) (chartR_true r)

theorem chartMap_gen (x : Controls r) :
    chartMap r (PresentedGroup.of x) = motion x :=
  PresentedGroup.toGroup.of (chartR_true r)

abbrev ChartList (r : ℕ) := Finset {w : W (Controls r) // word (Atom.orient motion) w = 1}

def chartList : ChartList r :=
  OuterKit.install motion motion (MonoidHom.id _) id (fun _ => rfl) (chartR r) (chartR_true r)

theorem chartInstalled {x} (hx : x ∈ chartR r) :
    ∃ w ∈ chartList r, w.val = rename id (OuterKit.syntaxOf x) :=
  OuterKit.installed motion motion (MonoidHom.id _) id (fun _ => rfl) (chartR r)
    (chartR_true r) hx

variable {r} {J H : Type}

def addCharts (P : Relators r J H) : Relators r J H :=
  {P with chart := chartList r ∪ P.chart}

theorem charts_included (P : Relators r J H) :
    chartList r ⊆ (addCharts P).chart := Finset.subset_union_left

theorem inner_unchanged (P : Relators r J H) : (addCharts P).inner = P.inner := rfl

end LinearTest.Hon.Generate
