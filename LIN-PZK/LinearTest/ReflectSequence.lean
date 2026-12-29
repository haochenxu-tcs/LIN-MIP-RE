import LinearTest.ReflectSampler

/-!
# Simultaneous soundness of native relations and marker phase (P §§2–3)

All errors are measured on the same native assignment. The fair marker
branch costs a factor of two on the original word distribution. The
marker alphabet and its distribution stay fixed as the instances vary.
-/
noncomputable section
namespace LinearTest.ReflectWord
open Parity Words Matrix Finset Filter
open scoped BigOperators MatrixGroups Topology

variable {R : Type} [CommRing R]

abbrev Native (I : Type) := WordGame.Native (Letter I)

section
variable {I : Type} {t : ℕ} (A : Native I) (w : Bits t → List (Lit I))
  (a : SL(2,R) → List (Lit I))

def value (v : List (Lit I)) : A.Mat :=
  letI := A.finite
  letI := A.decEq
  word (eval (A.Y none) (read A.Y)) v

def error : ℝ :=
  letI := A.finite
  letI := A.decEq
  𝔼 z, HS.dist₂ (value A (w z)) 1 ^ 2

def phaseError (D : A.Mat) : ℝ :=
  letI := A.finite
  letI := A.decEq
  HS.dist₂ (value A (a (Signal.upper R))) D

theorem error_nonneg : 0 ≤ error A w := expect_nonneg fun _ _ => sq_nonneg _

theorem error_eq : error A w = A.wordError (fun z => emit (w z)) := by
  letI := A.finite
  letI := A.decEq
  simp only [error, value, WordGame.Native.wordError, evaluate A.Y A.involutive]

theorem phase_eq (D : A.Mat) : phaseError A a D = A.phaseError (fun u => emit (a u)) D := by
  letI := A.finite
  letI := A.decEq
  simp only [phaseError,value,WordGame.Native.phaseError,MarkerWord.rho,evaluate A.Y A.involutive]

variable [Fintype (SL(2,R))]

theorem error_transfer : error A w ≤ 2 * error A (mix w a) := by
  letI := A.finite
  letI := A.decEq
  exact loss_transfer w a (fun v => HS.dist₂ (value A v) 1 ^ 2) (fun _ => sq_nonneg _)

theorem mixed_attained [Fintype I] {G : Type} [Group G] [Finite G] {L K : ℕ}
    (hw : ∀ z, (w z).length ≤ L) (ha : ∀ u, (a u).length ≤ K)
    (j : G) (hne : j ≠ 1) (hj : j * j = 1) (hc : ∀ x, x * j = j * x)
    (g : I → G) (h : ∀ z, word (eval j g) (w z) = 1)
    (hm : ∀ u v, word (eval j g) (a u) * word (eval j g) (a v) = word (eval j g) (a (u*v))) :
    Game.attained (game (max L (3*K)) (mix w a)) :=
  attained _ _ (mix_length w a hw ha) j hne hj hc g (mix_eval w a j hj g h hm)

end

theorem marker_sequence [Fintype (SL(2,R))]
    {I : ℕ → Type} [∀ m, Fintype (I m)] {t : ℕ → ℕ}
    (L K : ℕ) (w : ∀ m, Bits (t m) → List (Lit (I m)))
    (a : ∀ m, SL(2,R) → List (Lit (I m)))
    (hw : ∀ m z, (w m z).length ≤ L) (ha : ∀ m u, (a m u).length ≤ K)
    (hi : ∀ m, a m (Signal.center R) = [.pin])
    (S : ∀ m, Game.Strategy (game (max L (3*K)) (mix (w m) (a m))))
    (hS : Tendsto (fun m => 1 - Game.score (S m)) atTop (𝓝 0)) :
    ∃ A : ∀ m, Native (I m),
      Tendsto (fun m => error (A m) (w m)) atTop (𝓝 0) ∧
      Tendsto (fun m => (A m).pinError (some none)) atTop (𝓝 0) ∧
      ∀ D : ∀ m, (A m).Mat,
        Tendsto (fun m => phaseError (A m) (a m) (D m)) atTop (𝓝 0) →
        ∀ b : ℝ, b < 1 / 36 → ∀ᶠ m in atTop, b < (A m).mass (D m) := by
  obtain ⟨A,hA,hp,hD⟩ := WordGame.marker_sequence (I := fun m => Letter (I m))
    (t := fun m => t m + slots R + 1) (2 * max L (3*K))
    (fun m z => emit (mix (w m) (a m) z)) (fun _ => none)
    (fun m z => (emit_length _).trans (Nat.mul_le_mul_left 2
      (mix_length (w m) (a m) (hw m) (ha m) z)))
    (fun m u => emit (a m u)) (rate_pos R) (fun m => mix_covers _ _)
    (fun m => congrArg emit (hi m)) S hS
  refine ⟨A, ?_, hp, ?_⟩
  · apply squeeze_zero (fun m => error_nonneg _ _) (fun m => error_transfer (A m) (w m) (a m))
    simpa only [error_eq, mul_zero] using hA.const_mul (2:ℝ)
  · intro D h
    apply hD D
    simpa only [phase_eq] using h

end LinearTest.ReflectWord
