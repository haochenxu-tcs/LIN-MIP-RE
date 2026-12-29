import LinearTest.AtomFamily
import LinearTest.AtomPhase
import LinearTest.TagPolynomial

/-! # From approximate matrix polynomials to failed field tests (P §2.3)

The shared indexing group may be the direct product of the unitary and permutation
groups, with the two projections. Thus the theorem imposes no exact relations on
the proposed matrix/permutation assignments. -/
noncomputable section
namespace LinearTest.Atom
open Matrix Finset Words
open scoped BigOperators Classical Matrix
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {F : Type} [Group F] {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
  {V W y : U r} {σ τ : Equiv.Perm (Pt r)} {e d δ : ℝ}

theorem Carries.one (r : A → ℕ) : Carries (r := r) 1 1 0 := by
  simpa [Carries] using Transport.one r

theorem Carries.mul (h : Carries V σ e) (k : Carries W τ d) :
    Carries (V * W) (σ * τ) (e + d) := by
  unfold Carries
  rw [add_mul]
  exact Transport.mul h k

theorem Carries.mono (h : Carries V σ e) (hed : e ≤ d) : Carries V σ d := by
  have H := mul_le_mul_of_nonneg_right hed (Real.sqrt_nonneg (N r))
  obtain ⟨hp,hm,ht⟩ := h
  refine ⟨hp.trans H,hm.trans (pow_le_pow_left₀ hp H 2),fun f hf => ?_⟩
  obtain ⟨g,hg,ha,hb⟩ := ht f hf
  exact ⟨g,hg,ha.trans H,hb.trans H⟩

theorem dist_pow (V W : U r) (n : ℕ) : HS.dist₂ (V ^ n) (W ^ n) ≤ n * HS.dist₂ V W := by
  induction n with
  | zero => simp only [pow_zero,HS.invariant.self,Nat.cast_zero,zero_mul,le_refl]
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (HS.invariant.mul _ _ _ _).trans (add_le_add ih le_rfl)

variable [Nonempty (Pt r)] {p : ℕ} [NeZero p] {f : A → ZMod p}

def liftColor (r : A → ℕ) (f : A → ZMod p) (x : Pt r) := f x.1

theorem Carries.phase_conj (h : Carries V σ e)
    (hy : HS.dist₂ y (phase (liftColor r f)) ≤ δ) :
    HS.dist₂ (conj V y) (phase (fun x => f (σ⁻¹ x).1)) ≤ δ + 2 * e := by
  apply (HS.invariant.triangle _ (conj V (phase (liftColor r f))) _).trans
  rw [under_conj HS.invariant]
  refine add_le_add hy ?_
  have hh := Transport.conjugate h (f := fun a => ZMod.stdAddChar (f a))
    (fun a => (char_norm _).le)
  change _ / Real.sqrt (N r) ≤ _
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (n_pos r)),mul_assoc]
  exact hh

variable (u : F →* U r) (ρ : F →* Equiv.Perm (Pt r))

theorem polynomial_dist (hy : HS.dist₂ y (phase (liftColor r f)) ≤ δ)
    (l : List (F × ZMod p)) (h : ∀ a ∈ l, Carries (u a.1) (ρ a.1) e) :
    HS.dist₂ (Tag.polynomial u y l) (phase (Tag.eval ρ (liftColor r f) l)) ≤
      (l.length : ℝ) * (p * (δ + 2*e)) := by

  induction l with
  | nil =>
    have hn : Tag.eval ρ (liftColor r f) [] = 0 := by funext x; simp [Tag.eval]
    rw [hn,phase_zero]
    simp [Tag.polynomial,HS.invariant.self]
  | cons a l ih =>
    let g : Pt r → ZMod p := fun x => f ((ρ a.1)⁻¹ x).1
    have ha : Tag.eval ρ (liftColor r f) (a :: l) =
        a.2 • g + Tag.eval ρ (liftColor r f) l := by
      funext x
      simp [Tag.eval, g, liftColor]
    have hc : u a.1 * y^a.2.val * (u a.1)⁻¹ = (conj (u a.1) y) ^ a.2.val := by
      change conj (u a.1) (y ^ a.2.val) = _
      generalize a.2.val = n
      induction n with
      | zero => simp only [pow_zero,conj_one]
      | succ n hn => rw [pow_succ,Words.conj_mul,hn,pow_succ]
    rw [ha,phase_add,phase_mul,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    change HS.dist₂ ((u a.1 * y ^ a.2.val * (u a.1)⁻¹) * Tag.polynomial u y l) _ ≤ _
    rw [hc]
    refine (HS.invariant.mul _ _ _ _).trans (add_le_add ?_
      (ih (fun b hb => h b (List.mem_cons_of_mem a hb))))
    exact (dist_pow _ _ _).trans (mul_le_mul (by exact_mod_cast (ZMod.val_lt a.2).le)
      ((h a (List.mem_cons_self ..)).phase_conj hy) (HS.invariant.nonneg _ _) (by positivity))

def failure {X : Type} [Fintype X] (g : X → ZMod p) : ℝ :=
  ((univ.filter fun x => g x ≠ 0).card : ℝ) / Fintype.card X

theorem polynomial_bound (hy : HS.dist₂ y (phase (liftColor r f)) ≤ δ)
    (l : List (F × ZMod p)) (h : ∀ a ∈ l, Carries (u a.1) (ρ a.1) e) :
    sep p * failure (Tag.eval ρ (liftColor r f) l) ≤
      (HS.dist₂ (Tag.polynomial u y l) 1 + l.length * (p * (δ + 2*e)))^2 := by
  let g := Tag.eval ρ (liftColor r f) l
  have hm : sep p * failure g ≤ HS.dist₂ (phase g) 1 ^ 2 := by
    rw [failure,← mul_div_assoc,HS.dist₂,div_pow,Real.sq_sqrt (by positivity)]
    exact div_le_div_of_nonneg_right (phase_error g) (n_pos r).le
  apply hm.trans
  refine pow_le_pow_left₀ (HS.invariant.nonneg _ _) ?_ _
  rw [HS.invariant.symm,HS.invariant.symm (Tag.polynomial u y l) 1]
  exact (HS.invariant.triangle _ _ _).trans
    (add_le_add le_rfl (polynomial_dist u ρ hy l h))

end LinearTest.Atom
