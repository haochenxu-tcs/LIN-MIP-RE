import LinearTest.DrawGeometry

/-! # One common period from the measured loss of the actual sampler
No table variables occur in the hypotheses. The geometric estimates refer
to the same links, codes, rank weights and point assignment for all calls.
The four error terms are stated separately. -/
noncomputable section
namespace LinearTest.Draw.Plan
open Finset Filter Parity Test BitGame ExternalPorts ChartsRecovery Atom Equiv Character
open scoped BigOperators Classical Topology

variable {r k p : ℕ} {O : Type} [Fact p.Prime]

namespace Geometry
variable {P : Plan r k O} {S : P.Points p} (G : Geometry S)

def repairError := weighted G.mass (fun j => repairMean (G.patch j) S.f)

def accessError := weighted G.mass (fun j =>
  𝔼 a, ExternalPorts.displacement (G.patch j) (G.perm j) (G.lab j)
    (S.read ∘ regroup) (P.probe a))

def pathErrorMean := weighted G.mass (fun j =>
  𝔼 a, 𝔼 x, pathError (G.patch j) (G.perm j) (G.links j) (chart (P.probe a)) x)

def cutError (V : O → Shape r) := weighted G.mass (fun j =>
  cutMean P.target (fun o => guardWord (V o)) (ChartsRecovery.read (G.perm j))
    (table k (G.patch j) (G.lab j)))

def relationError (w : Law (ground r)) := weighted G.mass (fun j => relCost w (G.perm j))

theorem costs (V : O → Shape r) (δ : ℝ) :
    weighted G.family.mass (G.family.geom k δ (fun o => guardWord (V o))) =
      G.repairError + G.accessError + G.pathErrorMean / δ + G.cutError V := by
  simp only [repairError,accessError,pathErrorMean,cutError,weighted,Family.geom,rankCost,
    mul_add,sum_add_distrib,← mul_div_assoc,← sum_div]
  rfl

end Geometry

section
variable (P : ℕ → Plan r k O) (V : O → Shape r) {l : Filter ℕ}
    (S : ∀ i, (P i).Points p) (G : ∀ i, Geometry (S i))

structure Fits (δ C : ℝ) (l : Filter ℕ) : Prop where
  valid : ∀ i, (G i).Valid δ C
  repair : Tendsto (fun i => (G i).repairError) l (𝓝 0)
  access : Tendsto (fun i => (G i).accessError) l (𝓝 0)
  path : Tendsto (fun i => (G i).pathErrorMean) l (𝓝 0)
  cuts : Tendsto (fun i => (G i).cutError V) l (𝓝 0)
  laws : ∀ w, Tendsto (fun i => (G i).relationError w) l (𝓝 0)

def Common (l : Filter ℕ) : Prop :=
  ∃ (M : ℕ → ℕ) (_ : ∀ i, NeZero (M i)) (f : ∀ i, Tape.Tables V (P i).target (M i)),
    Tendsto (fun i => joint V (P i).target (M i) (f i)) l (𝓝 0)

variable [Fintype O] {δ C : ℝ} {F : Finset (Fin r → ℤ)}

theorem point_tables (ht : RelativeT.Property Gamma ⊤) (hl : l ≤ atTop)
    (h2 : (2 : ZMod p) ≠ 0) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (hF : ∀ i, (P i).Fixed F)
    (v : ∀ i, (P i).Base) (u : ∀ i, W (P i).Alphabet → Bool)
    (he : Tendsto (fun i => (S i).error (v i) (u i)) l (𝓝 0))
    (h : Fits P V S G δ C l) : Common P V l := by
  have hloss : Tendsto (fun i => (G i).family.loss) l (𝓝 0) := by
    refine squeeze_zero (fun _ => expect_nonneg fun _ _ => pointLoss_nn _ _ _ _)
      (fun i => (G i).loss_le (v i) (u i)) ?_
    simpa only [mul_zero] using he.const_mul 2
  have hg : Tendsto (fun i => weighted (G i).family.mass
      ((G i).family.geom k δ (fun o => guardWord (V o)))) l (𝓝 0) := by
    simp only [Geometry.costs]
    simpa only [zero_div,add_zero] using
      (((h.repair.add h.access).add (h.path.div_const δ)).add h.cuts)
  exact common_tables (fun i => (G i).family) k (fun o => guardWord (V o)) translate V
    (ground r) (fun o => fixedGenerators (V o)) (by decide) ht (Levi.chartThree r)
    (fun o => Levi.stabilizerThree _ _ (V o).split) (fun o => eval_guard (V o))
    eval_translate hl h2 hd hd' hc
    (fun i => (G i).conditions (hF i) (h.valid i)) hloss hg h.laws

end
end LinearTest.Draw.Plan
