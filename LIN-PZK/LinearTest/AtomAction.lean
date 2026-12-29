import LinearTest.AtomPolynomial
import LinearTest.AtomG2

/-! # External quotient labels give a uniform approximate action (P §2.3, G.2) -/
noncomputable section
namespace LinearTest.Atom
open Filter Finset Words
open scoped Topology Classical

section Finite
variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ} [Nonempty (Pt r)]
  {V W : U r} {σ τ : Equiv.Perm (Pt r)} {e d : ℝ}

def disagreement (σ τ : Equiv.Perm (Pt r)) : ℝ :=
  ((univ.filter fun x => σ x ≠ τ x).card : ℝ) / N r

omit [Nonempty (Pt r)] in
theorem disagreement_ham (σ τ : Equiv.Perm (Pt r)) :
    disagreement σ τ = ham (τ⁻¹ * σ) := by
  unfold disagreement ham moved
  have hi (x : Pt r) : τ⁻¹ (σ x) = x ↔ σ x = τ x := τ.symm_apply_eq
  simp only [Equiv.Perm.mul_apply,Ne,hi]

theorem Carries.compare (h : Carries V σ e) (hi : Carries W⁻¹ τ⁻¹ d) :
    disagreement σ τ ≤ 5 * (d + e)^2 + 4 * HS.dist₂ V W ^ 2 := by
  rw [disagreement_ham]
  have hx := (hi.mul h).moved_le
  rwa [← HS.invariant.left W (W⁻¹*V),mul_inv_cancel_left,mul_one] at hx

variable {H : Type} [Group H]

theorem action_bound (Y : H →* U r) (S : H → Equiv.Perm (Pt r))
    (h : ∀ i, Carries (Y i) (S i) e ∧ Carries (Y i)⁻¹ (S i)⁻¹ e)
    (a b : H) : disagreement (S a * S b) (S (a*b)) ≤ 45*e^2 := by
  have hh := ((h a).1.mul (h b).1).compare (h (a*b)).2
  rw [map_mul, HS.invariant.self] at hh
  linarith only [hh]

theorem commute_bound (h : Carries V σ e) (hi : Carries V⁻¹ σ⁻¹ e)
    (k : Carries W τ d) (ki : Carries W⁻¹ τ⁻¹ d) :
    disagreement (σ * τ) (τ * σ) ≤
      20 * (e + d)^2 + 4 * HS.dist₂ (V * W) (W * V)^2 := by
  have hm : Carries (W * V)⁻¹ (τ * σ)⁻¹ (e + d) := by
    rw [mul_inv_rev,mul_inv_rev]
    exact hi.mul ki
  linarith only [(h.mul k).compare hm]

end Finite

variable {A : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {r : ∀ i, A i → ℕ} [∀ i, Nonempty (Pt (r i))] {l : Filter ℕ}
  {Γ : Type} [Group Γ] [Countable Γ] {S : Set Γ}
  {F : ℕ → Type} [∀ i, Group (F i)] [∀ i, Fintype (F i)]

theorem quotient_action (h : RelativeT.Property Γ ⊤) (hS : Subgroup.closure S = ⊤)
    (q : ∀ i, Γ →* F i) (hq : ∀ i, Function.Surjective (q i))
    (ρ : ∀ i, F i →* U (r i)) (ε : Γ → ℕ → ℝ)
    (hε : ∀ a ∈ S, Tendsto (ε a) l (𝓝 0))
    (hf : ∀ a ∈ S, ∀ i, NearSigns (ρ i (q i a)) (ε a i ^ 2 * N (r i)))
    (hb : ∀ a ∈ S, ∀ i, NearSigns (ρ i (q i a))⁻¹ (ε a i ^ 2 * N (r i))) :
    ∃ (T : ∀ i, F i → Equiv.Perm (Pt (r i))) (d : ℕ → ℝ), Tendsto d l (𝓝 0) ∧
      (∀ i g, Carries (ρ i g) (T i g) (d i) ∧ Carries (ρ i g)⁻¹ (T i g)⁻¹ (d i)) ∧
      (∀ i g k, disagreement (T i g * T i k) (T i (g*k)) ≤ 45*(d i)^2) := by
  let L (i : ℕ) (g : F i) := lost (r i) (weights (ρ i g))
  choose u _ hu using fun i => exists_max_image univ (L i) univ_nonempty
  have ht := g2_quotient h hS q hq ρ ε hε hf hb u
  let d (i : ℕ) := Real.sqrt (4 * (L i (u i) / N (r i)))
  have hd (i : ℕ) (g : F i) : 4 * L i g ≤ (d i * Real.sqrt (N (r i)))^2 := by
    have hn := n_pos (r i)
    have hm : 0 ≤ L i (u i) := lost_weights_nonneg _
    rw [mul_pow,Real.sq_sqrt hn.le,show d i ^ 2 = 4 * (L i (u i) / N (r i))
      from Real.sq_sqrt (by positivity),mul_assoc,div_mul_cancel₀ _ hn.ne']
    exact mul_le_mul_of_nonneg_left (hu i g (mem_univ g)) (by norm_num)
  choose T hT using fun i g => round_of_loss (hd i g)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨T,d,?_,hT,fun i => action_bound (ρ i) (T i) (hT i)⟩
  simpa only [mul_zero, Real.sqrt_zero] using (ht.const_mul 4).sqrt

end LinearTest.Atom
