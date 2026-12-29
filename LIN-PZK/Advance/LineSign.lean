import Advance.LineUniform

/-! # The image of a self-adjoint sign in any other free realization -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Center PanelRepair
open scoped Matrix Classical BigOperators
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
set_option maxHeartbeats 500000
variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype Z] [Group A] [Fintype A]

def orbitLink (P : Free A X) (Q : Free A Y) (x : X) (y : Y) :=
  orbitMap P x * (orbitMap Q y)ᴴ

theorem orbitLink_all (P : Free A X) (Q : Free A Y) (x : X) (y : Y) (c : A → ℂ) :
    shiftCombination P.act c * orbitLink P Q x y =
      orbitLink P Q x y * shiftCombination Q.act c := by
  rw [orbitLink,← Matrix.mul_assoc,orbit_all,Matrix.mul_assoc,← orbit_all_adjoint,
    Matrix.mul_assoc]

theorem orbitLink_ext (P : Free A X) (Q : Free A Y) (x : X)
    {M N : Matrix Y Y ℂ} (h : ∀ y, orbitLink P Q x y * M = orbitLink P Q x y * N) :
    M = N := by
  ext y z
  have he := congrArg (fun T => (orbitMap P x)ᴴ * T) (h y)
  have hi : (orbitMap P x)ᴴ * orbitMap P x = 1 := pointColumns_isometry (P.inj x)
  dsimp only [orbitLink] at he
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.one_mul,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,hi,Matrix.one_mul] at he
  have hh := congrArg (fun T => T (1 : A) z) he
  dsimp only [orbitMap] at hh
  rw [pointColumns_row,pointColumns_row,Q.one] at hh
  exact hh

theorem free_sign [Nonempty X] [DecidableEq X] [DecidableEq Y]
    (P : Free A X) (Q : Free A Y) {c : A → ℂ}
    (hs : (shiftCombination P.act c)ᴴ = shiftCombination P.act c)
    (hu : shiftCombination P.act c * shiftCombination P.act c = 1) :
    (shiftCombination Q.act c)ᴴ = shiftCombination Q.act c ∧
      shiftCombination Q.act c * shiftCombination Q.act c = 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  constructor
  · apply orbitLink_ext P Q x
    intro y
    have he := congrArg conjTranspose (orbitLink_all Q P y x c)
    have hl : (orbitLink Q P y x)ᴴ = orbitLink P Q x y := by
      rw [orbitLink,conjTranspose_mul,conjTranspose_conjTranspose,orbitLink]
    rw [conjTranspose_mul,conjTranspose_mul,hl,hs,orbitLink_all] at he
    exact he
  · apply orbitLink_ext P Q x
    intro y
    rw [← Matrix.mul_assoc,← orbitLink_all,Matrix.mul_assoc,← orbitLink_all,
      ← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_one]

theorem carried_sign {B : Type} [Group B] [Fintype B] [Nonempty X] [DecidableEq X]
    [DecidableEq Y] (P : Free A X) (Q : Free B Y) (θ : A ≃* B) {c : A → ℂ}
    (hs : (shiftCombination P.act c)ᴴ = shiftCombination P.act c)
    (hu : shiftCombination P.act c * shiftCombination P.act c = 1) :
    let D := shiftCombination Q.act (c ∘ θ.symm)
    Dᴴ = D ∧ D*D = 1 := by
  dsimp only
  rw [← pulled_shift Q θ c]
  exact free_sign P (pullFree Q θ) hs hu

end LinearTest.Path
