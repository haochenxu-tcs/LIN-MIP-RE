import LinearTest.Test
import LinearTest.AtomMarker

/-!
# Simultaneous recovery of the native tests and marker table

The multiplication errors on all pairs of SL₂ elements have one common
bound tending to zero. This gives the order-p relation on the very same
matrix used by all three test families, without an extra order branch.
-/
noncomputable section
namespace LinearTest
open Parity Words Matrix Finset Filter
open scoped BigOperators MatrixGroups Topology

namespace ReflectSL
section Table
variable {p : ℕ} {I : Type} (A : Native I p) (y : I)

def table (x : SL(2,ZMod p)) : A.Mat :=
  letI := A.finite
  letI := A.decEq
  MarkerWord.rho A.Y (fun u => ReflectWord.emit (mark p y u)) x

def multError (x z : SL(2,ZMod p)) : ℝ :=
  letI := A.finite
  letI := A.decEq
  HS.dist₂ (table A y x * table A y z) (table A y (x*z))

def periodError : ℝ :=
  letI := A.finite
  letI := A.decEq
  HS.dist₂ (unitary A y ^ p) 1

theorem table_center : table A y (Signal.center (ZMod p)) = A.Y none := by
  letI := A.finite
  letI := A.decEq
  simp only [table,MarkerWord.rho,mark_center,ReflectWord.evaluate A.Y A.involutive,word,mul_one]
  rfl

theorem period_nonneg : 0 ≤ periodError A y := by
  letI := A.finite
  letI := A.decEq
  exact HS.invariant.nonneg _ _

variable [Fact p.Prime]

theorem table_upper : table A y (Signal.upper (ZMod p)) = unitary A y := by
  letI := A.finite
  letI := A.decEq
  simp only [table,MarkerWord.rho,mark_upper,ReflectWord.evaluate A.Y A.involutive,word,mul_one]
  rfl

theorem period_le {ε : ℝ} (h : ∀ x z, multError A y x z ≤ ε) :
    periodError A y ≤ p * ε := by
  letI := A.finite
  letI := A.decEq
  have ht := Atom.table_order HS.invariant (table A y) h (Signal.upper (ZMod p))
    (Atom.upper_order p)
  rw [table_upper] at ht
  exact ht

theorem mult_le {t : ℕ} (w : Bits t → List (I × Bool)) (x z : SL(2,ZMod p)) :
    multError A y x z ≤ Real.sqrt (ReflectWord.error A
      (ReflectWord.mix (rels p w) (mark p y)) / ReflectWord.rate (ZMod p)) := by
  letI := A.finite
  letI := A.decEq
  rw [ReflectWord.error_eq]
  exact MarkerWord.multiplicative A.Y A.involutive (ReflectWord.rate_pos (ZMod p))
    (ReflectWord.mix_covers (rels p w) (mark p y)) x z

end Table

theorem table_sequence (p : ℕ) [Fact p.Prime]
    {I : ℕ → Type} [∀ m, Fintype (I m)] {t : ℕ → ℕ}
    (L : ℕ) (w : ∀ m, Bits (t m) → List (I m × Bool)) (y : ∀ m, I m)
    (hlen : ∀ m z, (w m z).length ≤ L)
    (S : ∀ m, Game.Strategy (game p L (w m) (y m)))
    (hS : Tendsto (fun m => 1 - Game.score (S m)) atTop (𝓝 0)) :
    ∃ (A : ∀ m, Native (I m) p) (ε : ℕ → ℝ),
      Tendsto (fun m => error (A m) (w m)) atTop (𝓝 0) ∧
      Tendsto (fun m => (A m).pinError (some none)) atTop (𝓝 0) ∧
      Tendsto ε atTop (𝓝 0) ∧ (∀ m x z, multError (A m) (y m) x z ≤ ε m) ∧
      ∀ D : ∀ m, (A m).Mat,
        Tendsto (fun m => phaseError (A m) (y m) (D m)) atTop (𝓝 0) →
        ∀ b : ℝ, b < 1 / 36 → ∀ᶠ m in atTop, b < (A m).mass (D m) := by
  let a := fun m => mark p (y m)
  let u := fun m => rels p (w m)
  let v := fun m => ReflectWord.mix (u m) (a m)
  have hl (m) (z) : (v m z).length ≤ max L (3*1) :=
    ReflectWord.mix_length _ _ (rels_length p _ (hlen m)) (mark_length p (y m)) z
  obtain ⟨A,hA,hp,hD⟩ := WordGame.marker_sequence
    (I := fun m => ReflectWord.Letter (Index (I m) p))
    (t := fun m => t m + ReflectWord.slots (ZMod p) + 1) (2 * max L (3*1))
    (fun m z => ReflectWord.emit (v m z)) (fun _ => none)
    (fun m z => (ReflectWord.emit_length _).trans (Nat.mul_le_mul_left 2 (hl m z)))
    (fun m x => ReflectWord.emit (a m x)) (ReflectWord.rate_pos (ZMod p))
    (fun m => ReflectWord.mix_covers (u m) (a m))
    (fun m => congrArg ReflectWord.emit (mark_center p (y m))) S hS
  have hB : Tendsto (fun m => ReflectWord.error (A m) (v m)) atTop (𝓝 0) := by
    simpa only [ReflectWord.error_eq] using hA
  refine ⟨A,fun m => Real.sqrt (ReflectWord.error (A m) (v m) / ReflectWord.rate (ZMod p)),
    ?_,hp,?_,fun m => mult_le (A m) (y m) (w m),fun D h => hD D ?_⟩
  · have ht : Tendsto (fun m => ReflectWord.error (A m) (u m)) atTop (𝓝 0) := by
      apply squeeze_zero (fun m => ReflectWord.error_nonneg _ _)
        (fun m => ReflectWord.error_transfer (A m) (u m) (a m))
      simpa only [mul_zero,v] using hB.const_mul (2:ℝ)
    simpa only [u,error_eq] using ht
  · simpa only [zero_div,Real.sqrt_zero] using (hB.div_const (ReflectWord.rate (ZMod p))).sqrt
  · simpa only [a,← ReflectWord.phase_eq,phase_eq] using h

end ReflectSL

namespace Test
variable (p : ℕ) [Fact p.Prime] {I : ℕ → Type} [∀ m, Fintype (I m)] {t : ℕ → ℕ}
    (n L : ℕ) (w : ∀ m, Bits (t m) → Test (I m)) (y : ∀ m, I m)
    (hlen : ∀ m z, Bounded n L (w m z))
    (S : ∀ m, Game.Strategy (game p n L (w m) (y m)))
    (hS : Tendsto (fun m => 1 - Game.score (S m)) atTop (𝓝 0))

include hlen hS

theorem table_sequence :
    ∃ (A : ∀ m, ReflectSL.Native (I m) p) (ε : ℕ → ℝ),
      Tendsto (fun m => ReflectSL.error (A m) (fun z => compile p (y m) (w m z))) atTop (𝓝 0) ∧
      Tendsto (fun m => (A m).pinError (some none)) atTop (𝓝 0) ∧
      Tendsto ε atTop (𝓝 0) ∧ (∀ m x z, ReflectSL.multError (A m) (y m) x z ≤ ε m) ∧
      ∀ D : ∀ m, (A m).Mat,
        Tendsto (fun m => ReflectSL.phaseError (A m) (y m) (D m)) atTop (𝓝 0) →
        ∀ b : ℝ, b < 1 / 36 → ∀ᶠ m in atTop, b < (A m).mass (D m) :=
  ReflectSL.table_sequence p (I := I) (t := t) (bound p n L)
    (fun m z => compile p (y m) (w m z)) y
    (fun m z => compile_length p _ _ (hlen m z)) S hS

theorem sequence :
    ∃ A : ∀ m, ReflectSL.Native (I m) p,
      Tendsto (fun m => ReflectSL.error (A m) (fun z => compile p (y m) (w m z))) atTop (𝓝 0) ∧
      Tendsto (fun m => ReflectSL.periodError (A m) (y m)) atTop (𝓝 0) ∧
      ∀ D : ∀ m, (A m).Mat,
        Tendsto (fun m => ReflectSL.phaseError (A m) (y m) (D m)) atTop (𝓝 0) →
        ∀ b : ℝ, b < 1 / 36 → ∀ᶠ m in atTop, b < (A m).mass (D m) := by
  obtain ⟨A,ε,hA,_,he,hm,hD⟩ := table_sequence p n L w y hlen S hS
  refine ⟨A,hA,?_,hD⟩
  apply squeeze_zero (fun m => ReflectSL.period_nonneg _ _)
    (fun m => ReflectSL.period_le (A m) (y m) (hm m))
  simpa only [mul_zero] using he.const_mul (p:ℝ)

end Test
end LinearTest
