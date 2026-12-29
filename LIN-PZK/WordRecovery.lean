import WordBridge
import IndexedTables
import FiniteGame

/-!
# Geometric recovery criterion for the sparse indexed tests

The criterion is a statement about matrices acting on an arbitrary
sequence of finite spaces. Arity, support, question lengths, perfect
simulation, the uniform quantum gap and the RE reduction are derived.
-/

noncomputable section
namespace PZK.Input.Index.Suite
open LinearTest LinearTest.Parity LinearTest.ChartsRecovery LinearTest.Table8
  Transducer Nat.Partrec Game Filter IndexedTape.Plan Blocks
open scoped Classical Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option Elab.async false
local instance : Fintype template.Token := template.finite_token

variable {H : Type} {n L : ℕ} (D : Suite H n L) [Fintype H]
  (p : ℕ) [Fact p.Prime]

abbrev Native (H : Type) (p : ℕ) (w : Instance) :=
  ReflectSL.Native (IndexedTape.Letter Key (Group w) H) p

/-- The estimates available from the parity reduction. -/
structure Residuals (w : ℕ → Instance) (A : ∀ i, Native H p (w i)) : Prop where
  loss : Tendsto (fun i => ReflectSL.error (A i)
    (fun b => Test.compile p none (D.v (w i) b))) atTop (𝓝 0)
  period : Tendsto (fun i => ReflectSL.periodError (A i) none) atTop (𝓝 0)
  signal : ∀ B : ∀ i, (A i).Mat,
    Tendsto (fun i => ReflectSL.phaseError (A i) none (B i)) atTop (𝓝 0) →
    ∀ b : ℝ, b < 1 / 36 → ∀ᶠ i in atTop, b < (A i).mass (B i)

theorem matrices (w : ℕ → Instance) (T : ∀ i, Strategy (D.parity p (w i)))
    (ht : Tendsto (fun i => 1 - score (T i)) atTop (𝓝 0)) :
    ∃ A : ∀ i, Native H p (w i), D.Residuals p w A := by
  obtain ⟨A,h,g,r⟩ := TestResample.sequence
    (I := fun i => IndexedTape.Letter Key (Group (w i)) H)
    (t := fun i => D.t (w i)) p n L (fun i => D.v (w i)) (fun _ => none)
    (fun i => D.bounded (w i)) T ht
  exact ⟨A,h,g,r⟩

/-- Only the weighted geometry is required on a nontrivial finer
filter. No rate of convergence or bound on dimension is required. -/
def GeometryAt (H : Type) (p : ℕ) [Fact p.Prime] (w : ℕ → Instance) : Prop :=
  ∃ (l : Filter ℕ) (_ : l.NeBot) (δ C : ℝ)
      (S : ∀ i, (plan (w i)).Points H p) (G : ∀ i, Geometry (S i)),
    l ≤ atTop ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ C ∧
    Tendsto (fun i => (S i).loss (coins (w i))) l (𝓝 0) ∧
    Fits (K := fun _ => Key) (F := fun i => Group (w i)) (n := width)
      (H := fun _ => H) (fun i => plan (w i)) S G δ C l

def Recovery : Prop :=
  ∀ (w : ℕ → Instance) (A : ∀ i, Native H p (w i)), D.Residuals p w A → GeometryAt H p w

theorem value_gap (h2 : (2 : ZMod p) ≠ 0) (hr : D.Recovery p) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ w, ¬Halt w.E → value (D.parity p w) ≤ s := by
  apply (LinearTest.Reduction.uniform_gap_iff (D.parity p) (fun w => Halt w.E)).mpr
  rintro ⟨w,T,hn,ht⟩
  obtain ⟨A,h⟩ := D.matrices p w T ht
  obtain ⟨l,hl,δ,C,S,G,hu,hd,hd',hc,he,hg⟩ := hr w A h
  obtain ⟨i,hi⟩ := (geometry_halt (H := fun _ => H) w S G hu h2 hd hd' hc he hg).exists
  exact hn i hi

theorem lower (h2 : (2 : ZMod p) ≠ 0) (hr : D.Recovery p)
    (hy : ∀ w, Halt w.E → attained (D.parity p w))
    (hu : ∀ c, Uniform (D.family p c)) : ShortTapeLower := by
  obtain ⟨s,hs,ht,hn⟩ := D.value_gap p h2 hr
  refine ⟨s,hs,ht,fun A hA => ?_⟩
  obtain ⟨c,hc⟩ := exists_code (A := A) hA
  exact ⟨D.family p c,hu c,D.four p c,D.short p c,fun x hx => hy _ ((hc x).mp hx),
    fun x hx => hn _ (mt (hc x).mpr hx)⟩

theorem conclusion (h2 : (2 : ZMod p) ≠ 0) (hr : D.Recovery p)
    (hy : ∀ w, Halt w.E → attained (D.parity p w))
    (hu : ∀ c, Uniform (D.family p c)) : Theorem10_1 :=
  theorem_10_1_of_short_tape (D.lower p h2 hr hy hu)

/-- Cost bounds for the actual hidden games are independent of recovery. -/
theorem size (c : Code) :
    Sharp (transform (D.family p c) (D.four p c)) ∧
    OneFour (transform (D.family p c) (D.four p c)) ∧
    Full (transform (D.family p c) (D.four p c)) :=
  ⟨(D.short p c).output (D.four p c),fun x => game_arity _ (D.four p c x),
    fun x => ⟨game_surj _ (D.four p c x),game_covered _ (D.four p c x)⟩⟩

theorem simulate (hy : ∀ w, Halt w.E → attained (D.parity p w)) (A : Language)
    (ha : REPred A) :
    ∃ c : Code, ∀ x, A x →
      ∃ T : Strategy (transform (D.family p c) (D.four p c) x),
        score T = 1 ∧ Exact T (rule _ (pin (D.family p c x))) := by
  obtain ⟨c,hc⟩ := exists_code (A := A) ha
  exact ⟨c,fun x hx => lemma_10_5 _ (D.four p c x) (hy _ ((hc x).mp hx))⟩

end PZK.Input.Index.Suite
