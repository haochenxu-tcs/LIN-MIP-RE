import Recovery.GeoRaw

/-! # Original panel group orbits

The two endpoints of a physical panel have equivariantly matched
positions. We start with their translations, without choosing torsor
coordinates, and recover the exact directed labels and orbit keys.
A panel translation only needs to be specified on its own two cells.
Values elsewhere play no role in the assumptions or the proof. -/
noncomputable section
namespace LinearTest.Repair.Source
open Finset Star Flags Pruning
open scoped Classical
variable {p m : ℕ} [Fact p.Prime] (A : Source p)

structure Panels (m : ℕ) where
  dim : ∀ v, p ≤ Fintype.card (A.U v) ∧ Fintype.card (A.U v) ≤ p^m
  K : Type
  panel : A.E → K
  onto : Function.Surjective (fun i => panel (A.H.edge i))
  physical : ∀ i j, panel (A.H.edge j) = panel (A.H.edge i) ↔
    A.H.edge j = A.H.edge i ∨ A.H.edge j = A.H.edge (A.H.swap i)
  D : K → Type
  [add : ∀ k, AddCommGroup (D k)]
  [modu : ∀ k, Module (ZMod p) (D k)]
  step : ∀ k, D k → A.F → A.F
  orbit : ∀ k i, panel (A.H.edge i) = k → ∀ j,
    A.H.edge j = A.H.edge i ↔ ∃ d, step k d i = j
  cross : ∀ k i, panel (A.H.edge i) = k → ∀ d,
    A.H.swap (step k d i) = step k d (A.H.swap i)
  rows : ∀ k v w, panel (A.H.edge (A.idx v true w)) = k →
    ∃ e : D k ≃ₗ[ZMod p] A.U v, ∀ d,
      step k d (A.idx v true w) = A.idx v true (row (e d) w)
  lines : ∀ k v w, panel (A.H.edge (A.idx v false w)) = k →
    ∃ e : D k ≃ₗ[ZMod p] ZMod p, ∀ d,
      step k d (A.idx v false w) = A.idx v false (line (e d) w)

namespace Panels
attribute [instance] add modu
variable {A} (P : A.Panels m)

theorem swap_panel (i : A.F) : P.panel (A.H.edge (A.H.swap i)) = P.panel (A.H.edge i) :=
  (P.physical i _).mpr (Or.inr rfl)

include P in
theorem reverse {i j : A.F} (he : A.H.edge i = A.H.edge j) :
    A.H.edge (A.H.swap i) = A.H.edge (A.H.swap j) := by
  obtain ⟨d,hd⟩ := (P.orbit _ j rfl i).mp he
  exact (P.orbit _ (A.H.swap j) (P.swap_panel j) _).mpr
    ⟨d,(P.cross _ j rfl d).symm.trans (congrArg A.H.swap hd)⟩

theorem sign_step {i : A.F} {k : P.K} (hi : P.panel (A.H.edge i) = k) (d : P.D k) :
    A.sign (P.step k d i) = A.sign i := by
  obtain ⟨b,w,e⟩ := A.index_surj (A.H.base i) (i:=i) rfl
  rw [← e] at hi ⊢
  cases b
  · obtain ⟨_,h⟩ := P.lines _ _ _ hi
    rw [h]
    simp only [sign,A.plus_at]
  · obtain ⟨_,h⟩ := P.rows _ _ _ hi
    rw [h]
    simp only [sign,A.plus_at]

include P in
theorem labels : A.Labels m where
  dim := P.dim
  side i j he := by
    obtain ⟨d,hd⟩ := (P.orbit _ j rfl i).mp he
    rw [← hd,P.sign_step rfl]
  row v x y he := by
    obtain ⟨d,hd⟩ := (P.orbit _ (A.idx v true y) rfl _).mp he
    obtain ⟨e,h⟩ := P.rows _ v y rfl
    have hx : row (e d) y = x := by
      simpa only [A.loc_at] using congrArg (A.loc v) ((h d).symm.trans hd)
    rw [← hx]
    rfl
  line v x y he := by
    obtain ⟨d,hd⟩ := (P.orbit _ (A.idx v false y) rfl _).mp he
    obtain ⟨e,h⟩ := P.lines _ v y rfl
    have hx : line (e d) y = x := by
      simpa only [A.loc_at] using congrArg (A.loc v) ((h d).symm.trans hd)
    rw [← hx]
    refine Prod.ext rfl ?_
    simp only [lkey,line,add_smul]
    abel

end Panels
end LinearTest.Repair.Source
