import LinearTest.HonestGate
import LinearTest.HonestGatePeriod

/-!
# The common-period equivalence for §B after the bounded-register compiler

An arbitrary finite system over ℚ has a solution if and only if its
bounded-register compilation admits the rounded tests on every positive
multiple of some period. We also give the converse from one sufficiently
accurate period, without grid assumptions on the measured tables.
-/
noncomputable section
namespace LinearTest.HonestGate

open Valuation
open Registers (Gate Solves compile)
open Registers.Wire (unit)

variable {α : Type} {M : ℕ} [NeZero M] {r : α → ℚ} {C : List (Gate α)} {u : α}

/-- Grid constraints for the actual registered wires and the auxiliary
correction tables available at each product. -/
structure GridTests (C : List (Gate α)) (u : α) (P : α → GateFit.Wire M) : Prop where
  tests : GateFit.Tests 0 C u P
  wires : ∀ i, WireGrid (P i)
  products : ∀ i j h, Gate.mul i j h ∈ C →
    ∃ B Q, Grid TripleGrid Q ∧ GateFit.ProductTest 0 (P u) (P i) (P j) (P h) B Q

theorem gridTests (hs : Solves C r) (hu : r u = 1) (hb : ∀ i, |(r i : ℝ)| ≤ 4)
    (hf : ∀ i, Frequency M ((r i : ℝ)/1024)) :
    GridTests C u (fun i => wire M ((r i : ℝ)/1024)) := by
  refine ⟨tests hs hu hb hf,fun i => wire_grid (small (hb i)),?_⟩
  intro i j h hg
  have he : r i * r j = r h := hs (.mul i j h) hg
  have hw : (r h : ℝ)/1024 * ((r u : ℝ)/1024) =
      (r i : ℝ)/1024 * ((r j : ℝ)/1024) := by
    rw [← he, Rat.cast_mul, hu, Rat.cast_one]
    ring
  exact ⟨_, _, tables_grid _, product_explicit (hf u) (hf i) (hf j) (hf h)
    (small (hb u)) (small (hb i)) (small (hb j)) (small (hb h)) hw⟩

/-- The period depends on the bounded assignment. The statement applies
also to nonminimal periods and includes every grid constraint. -/
theorem complete [Fintype α] (hs : Solves C r) (hu : r u = 1)
    (hb : ∀ i, |(r i : ℝ)| ≤ 4) :
    ∃ k : ℕ, 0 < k ∧ ∀ M : ℕ, ∀ [NeZero M], k ∣ M →
      GridTests C u (fun i => wire M ((r i : ℝ)/1024)) := by
  obtain ⟨k,hk,hf⟩ := period r
  exact ⟨k,hk,fun N _ hd => gridTests hs hu hb (hf N hd)⟩

theorem compiled_complete [Fintype α] {x : α → ℚ} (hx : Solves C x) :
    ∃ k : ℕ, 0 < k ∧ ∀ M : ℕ, ∀ [NeZero M], k ∣ M →
      ∃ P : Registers.Wire α C.length → GateFit.Wire M, GridTests (compile C) unit P := by
  classical
  obtain ⟨r,hs,hu,_,_,_,_,_,hb⟩ := Registers.bounded_lift hx (by norm_num : (0:ℝ) < 1)
  have bound (i) : |(r i : ℝ)| ≤ 4 := by
    have h : |(r i : ℝ)| ≤ 2 := by exact_mod_cast hb i
    exact h.trans (by norm_num)
  obtain ⟨k,hk,h⟩ := complete hs hu bound
  exact ⟨k,hk,fun N _ hd => ⟨_,h N hd⟩⟩

theorem compiled_sound {P : Registers.Wire α C.length → GateFit.Wire M} {ξ : ℝ}
    (h : GateFit.Tests ξ (compile C) unit P) : ∃ x : α → ℚ, Solves C x := by
  obtain ⟨r,hr,_⟩ := h.solves
  exact ⟨_, (Registers.sound hr).2⟩

theorem compiled_iff [Fintype α] (C : List (Gate α)) :
    (∃ x : α → ℚ, Solves C x) ↔
      ∃ k : ℕ, 0 < k ∧ ∀ M : ℕ, ∀ [NeZero M], k ∣ M →
        ∃ P : Registers.Wire α C.length → GateFit.Wire M, GridTests (compile C) unit P := by
  constructor
  · rintro ⟨x,hx⟩
    exact compiled_complete hx
  · rintro ⟨k,hk,h⟩
    letI : NeZero k := ⟨hk.ne'⟩
    obtain ⟨P,hP⟩ := h k (dvd_refl k)
    exact compiled_sound hP.tests

theorem approximate_iff [Fintype α] (C : List (Gate α)) :
    (∃ x : α → ℚ, Solves C x) ↔
      ∃ M : ℕ, ∃ _ : NeZero M, ∃ ξ : ℝ, ∃ P : Registers.Wire α C.length → GateFit.Wire M,
        GateFit.Tests ξ (compile C) unit P := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨k,hk,h⟩ := compiled_complete hx
    letI : NeZero k := ⟨hk.ne'⟩
    obtain ⟨P,hP⟩ := h k (dvd_refl k)
    exact ⟨k,inferInstance,0,P,hP.tests⟩
  · rintro ⟨M,hM,ξ,P,hP⟩
    exact compiled_sound hP

end LinearTest.HonestGate
