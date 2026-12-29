import LinearTest.AtomCore

/-! # One extra center atom for the dimension increase in P G.1 -/
noncomputable section
namespace LinearTest.Atom
open Matrix
open scoped Matrix

variable {A : Type} (r : A → ℕ) (k : ℕ)

def extend : Option A → ℕ
  | some a => r a
  | none => k

def old (x : Pt r) : Pt (extend r k) := ⟨some x.1, x.2⟩

def extra (x : Fin k) : Pt (extend r k) := ⟨none, x⟩

def equivExtend : Pt r ⊕ Fin k ≃ Pt (extend r k) where
  toFun := Sum.elim (old r k) (extra r k)
  invFun
    | ⟨some a, i⟩ => .inl ⟨a,i⟩
    | ⟨none, i⟩ => .inr i
  left_inv := by rintro (⟨a,i⟩|i) <;> rfl
  right_inv := by rintro ⟨_|a,i⟩ <;> rfl

theorem old_injective : Function.Injective (old r k) :=
  fun _ _ h => Sum.inl.inj ((equivExtend r k).injective (a₁ := .inl _) (a₂ := .inl _) h)

theorem card_extend [Fintype A] :
    Fintype.card (Pt (extend r k)) = Fintype.card (Pt r) + k := by
  rw [← Fintype.card_congr (equivExtend r k), Fintype.card_sum, Fintype.card_fin]

variable [DecidableEq A]

def includeOld : Matrix (Pt (extend r k)) (Pt r) ℂ :=
  Matrix.of fun i j => if i = old r k j then 1 else 0

theorem mul_includeOld [Fintype A] {X : Type} (M : Matrix X (Pt (extend r k)) ℂ)
    (i : X) (j : Pt r) : (M * includeOld r k) i j = M i (old r k j) := by
  simp [Matrix.mul_apply, includeOld]

theorem includeOld_iso [Fintype A] : (includeOld r k)ᴴ * includeOld r k = 1 := by
  ext i j
  rw [mul_includeOld, conjTranspose_apply]
  simp [includeOld, Matrix.one_apply, (old_injective r k).eq_iff, eq_comm]

end LinearTest.Atom
