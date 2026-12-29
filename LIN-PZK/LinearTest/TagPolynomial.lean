import LinearTest.TagPhase
import LinearTest.Affine

/-!
# Word expansion for the second differences and signed masks in P §2.1

Coefficients are represented by their canonical nonnegative residues.
Expanding does not require commuting ports or removing repetitions.
For occurrence-specific measured permutations the input is a Character.Query.
-/
noncomputable section
namespace LinearTest.Tag
open Equiv Character

variable {F G H X : Type} [Group F] [Group G] [Group H] {p : ℕ}

theorem map_polynomial (φ : G →* H) (u : F →* G) (y : G) (l : List (F × ZMod p)) :
    φ (polynomial u y l) = polynomial (φ.comp u) (φ y) l := by
  simp [polynomial, map_list_prod, Function.comp_def]

def scaleTerms (g : F) (d : ZMod p) (l : List (F × ZMod p)) : List (F × ZMod p) :=
  l.map fun a => (g * a.1, d * a.2)

variable (ρ : F →* Perm X) (f : X → ZMod p)

theorem eval_append (l m : List (F × ZMod p)) : eval ρ f (l ++ m) = eval ρ f l + eval ρ f m := by
  funext x
  simp [eval]

theorem eval_scale (g : F) (d : ZMod p) (l : List (F × ZMod p)) :
    eval ρ f (scaleTerms g d l) = fun x => d * eval ρ f l (ρ g⁻¹ x) := by
  funext x
  induction l with
  | nil => simp [eval,scaleTerms]
  | cons a l ih =>
    simp only [scaleTerms,List.map_cons,eval,List.sum_cons,mul_inv_rev,map_mul,
      Perm.mul_apply,mul_add,mul_assoc] at ih ⊢
    rw [ih]

def second (p : ℕ) (a b : F) : List (F × ZMod p) :=
  [(a*b,1), (a,-1), (b,-1), (1,1)]

variable [Fact p.Prime]

theorem eval_second (a b : F) :
    eval ρ f (second p a b) = Affine.delta ρ a (Affine.delta ρ b f) := by
  funext x
  simp [second, eval, Affine.delta_delta]
  abel

theorem second_iff (D : Type) (a b : F) :
    polynomial (extAction ρ p D) (phase f) (second p a b) = 1 ↔
      Affine.delta ρ a (Affine.delta ρ b f) = 0 := by
  rw [polynomial_iff, eval_second]

def expand (p : ℕ) [Fact p.Prime] : List (F × Bool) → List (F × ZMod p)
  | [] => [(1,1)]
  | (g,b)::t =>
    scaleTerms 1 2⁻¹ (expand p t) ++ scaleTerms g (2⁻¹ * sign (ZMod p) b) (expand p t)

theorem expand_length (t : List (F × Bool)) : (expand p t).length = 2 ^ t.length := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨g,b⟩
    simp [expand,scaleTerms,ih,pow_succ,mul_two]

theorem eval_expand (t : List (F × Bool)) :
    eval ρ f (expand p t) = mask (pull (ZMod p) ρ) t f := by
  induction t with
  | nil =>
    funext x
    simp [expand,eval,mask]
  | cons a t ih =>
    rcases a with ⟨g,b⟩
    rw [expand,eval_append,eval_scale,eval_scale,ih,mask_cons]
    funext x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,inv_one,map_one,
      Perm.one_apply,mul_add,mul_assoc]
    rfl

theorem expand_iff (D : Type) (t : List (F × Bool)) :
    polynomial (extAction ρ p D) (phase f) (expand p t) = 1 ↔
      mask (pull (ZMod p) ρ) t f = 0 := by
  rw [polynomial_iff,eval_expand]

variable {I : Type}

/-- In the observed convention a supplied permutation already acts on
the argument. Its inverse is the group element used in the phase word. -/
def occurrence (q : Query I X) : List (Perm X × Bool) :=
  q.map fun a => (a.2.2⁻¹,a.2.1)

theorem observed_mask (q : Query I X) :
    mask (pull (ZMod p) (MonoidHom.id (Perm X))) (occurrence q) f = observed f q := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    rcases a with ⟨i,b,s⟩
    change mask _ ((s⁻¹,b) :: occurrence q) f = _
    rw [mask_cons,ih]
    funext x
    change (2 : ZMod p)⁻¹ * (observed f q x +
      sign (ZMod p) b * observed f q ((s⁻¹)⁻¹ x)) = _
    rw [inv_inv]
    rfl

theorem observed_iff (D : Type) (q : Query I X) :
    polynomial (extAction (MonoidHom.id (Perm X)) p D) (phase f)
      (expand p (occurrence q)) = 1 ↔ observed f q = 0 := by
  rw [expand_iff,observed_mask]

theorem dual_expand_iff {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (σ : F →* Module.End (ZMod p) V) (v : V) (D : Type) (t : List (F × Bool)) :
    polynomial (extAction (Affine.dual σ) p D)
      (phase (Affine.signal (ZMod p) _ v)) (expand p t) = 1 ↔ mask σ t v = 0 := by
  rw [expand_iff,Affine.forbidden_signal_iff]

theorem dual_second_iff {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (σ : F →* Module.End (ZMod p) V) (v : V) (D : Type) (a b : F) :
    polynomial (extAction (Affine.dual σ) p D)
      (phase (Affine.signal (ZMod p) _ v)) (second p a b) = 1 ↔
      ((σ a - 1) * (σ b - 1)) v = 0 := by
  rw [second_iff,Affine.affine_signal_iff]

end LinearTest.Tag
