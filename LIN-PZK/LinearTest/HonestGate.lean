import LinearTest.HonestGateTests
import LinearTest.HonestGateProduct

/-!
# Completeness of §B for bounded rational gate systems

Use the cyclic frequencies rᵢ / 1024 with one common period, the same
rounded wire at every occurrence, and the explicit correction probes on
each product. No gate ordering or dependency restriction is needed.
-/
noncomputable section
namespace LinearTest.HonestGate
open Valuation Finset
open Registers (Gate Holds Solves)
open Coefficient (probe Near delta mesh OnGrid)
open Probe (bad)
open scoped BigOperators Classical

variable {α : Type} {M : ℕ} [NeZero M] {r : α → ℚ} {C : List (Gate α)} {u : α}

theorem small {r : ℚ} (h : |(r : ℝ)| ≤ 4) : |(r : ℝ)/1024| ≤ 4/1024 := by
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 1024)]
  exact div_le_div_of_nonneg_right h (by norm_num)

omit [NeZero M] in
theorem zero_probe (t : ZMod M) : Near (10*delta) (probe 0 t) := by
  have he := Coefficient.bin_error 0
  rw [sub_zero] at he
  obtain ⟨k,hk⟩ := he
  refine ⟨k, ?_⟩
  rw [probe, mul_zero]
  exact hk.trans (by norm_num [delta,mesh])

omit [NeZero M] in
theorem eq_probe (a : ℝ) (t : ZMod M) :
    Near (10*delta) (probe a t - probe a t) :=
  ⟨0, by rw [sub_self, Int.cast_zero, sub_zero, abs_zero]; norm_num [delta,mesh]⟩

theorem gate (hu : r u = 1) (hb : ∀ i, |(r i : ℝ)| ≤ 4)
    (hf : ∀ i, Frequency M ((r i : ℝ)/1024)) (g : Gate α) (hg : Holds r g) :
    GateFit.GateTest 0 u (fun i => wire M ((r i : ℝ)/1024)) g := by
  cases g with
  | zero i =>
    change r i = 0 at hg
    have he (t : ZMod M) := bad_zero (zero_probe t)
    simp only [GateFit.GateTest, wire, triple, hg, Rat.cast_zero, zero_div, he,
      expect_const_zero, le_refl]
  | one i =>
    change r i = 1 at hg
    have he (a : ℝ) (t : ZMod M) := bad_zero (eq_probe a t)
    simp only [GateFit.GateTest, wire, triple, hg, hu, he, expect_const_zero, le_refl]
  | eq i j =>
    change r i = r j at hg
    have he (a : ℝ) (t : ZMod M) := bad_zero (eq_probe a t)
    simp only [GateFit.GateTest, wire, triple, hg, he, expect_const_zero, le_refl]
  | add i j k =>
    change r i + r j = r k at hg
    have hs : (r i : ℝ)/1024 + (r j : ℝ)/1024 - (r k : ℝ)/1024 = ((0 : ℤ) : ℝ) := by
      rw [← hg, Rat.cast_add, add_div, sub_self, Int.cast_zero]
    have he (t : ZMod M) := bad_zero (add_probe hs t)
    simp only [GateFit.GateTest, wire, triple, ← sub_sub, he, expect_const_zero, le_refl]
  | mul i j k =>
    change r i * r j = r k at hg
    apply product (hf u) (hf i) (hf j) (hf k)
      (small (hb u)) (small (hb i)) (small (hb j)) (small (hb k))
    rw [← hg, Rat.cast_mul, hu, Rat.cast_one]
    ring

theorem tests (hs : Solves C r) (hu : r u = 1) (hb : ∀ i, |(r i : ℝ)| ≤ 4)
    (hf : ∀ i, Frequency M ((r i : ℝ)/1024)) :
    GateFit.Tests 0 C u (fun i => wire M ((r i : ℝ)/1024)) := by
  refine ⟨le_rfl, by norm_num [Probe.q, delta, mesh],
    fun i => wireTest (hf i) (small (hb i)), ?_, fun g hg => gate hu hb hf g (hs g hg)⟩
  rw [hu, Rat.cast_one]
  exact unitTest M

/-- Every circular entry lies on the 2⁵⁰-point grid. -/
def TripleGrid (T : GateFit.Triple M) : Prop :=
  ∀ t, OnGrid (T.f t) ∧ OnGrid (T.g t) ∧ OnGrid (T.h t)

def Grid {A : Type} (p : A → Prop) (T : Charts M A) : Prop :=
  ∀ n, p (T.x n) ∧ p (T.y n) ∧ p (T.s n)

def WireGrid (P : GateFit.Wire M) : Prop :=
  TripleGrid P.W ∧ SignedGrid P.a ∧ Grid TripleGrid P.B ∧ Grid SignedGrid P.b

omit [NeZero M] in
theorem triple_grid (M : ℕ) (x : ℝ) : TripleGrid (triple M x) :=
  fun _ => ⟨Coefficient.bin_grid _,Coefficient.bin_grid _,Coefficient.bin_grid _⟩

omit [NeZero M] in
theorem tables_grid (v : ZMod M → ℝ) : Grid TripleGrid (tables M v) :=
  fun _ => ⟨triple_grid _ _,triple_grid _ _,triple_grid _ _⟩

omit [NeZero M] in
theorem wire_grid {x : ℝ} (hx : |x| ≤ 4/1024) : WireGrid (wire M x) := by
  refine ⟨triple_grid _ _, signed_grid (hx.trans (by norm_num)), tables_grid _, ?_⟩
  intro n
  have he := signed_grid (lift_abs x n)
  exact ⟨he,he,he⟩

end LinearTest.HonestGate
