import LinearTest.ChartAbelian
import LinearTest.DecompLabels

/-! # Finite translation groups for an expanding approximation

The argument applies to any homomorphism from an integer lattice into
the centre. Only asymptotic multiplicativity is needed on fixed pairs. -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Filter Equiv Hamming Finset Decomp ExpanderMass
open scoped Topology Classical

variable {r : ℕ} {Γ I : Type} [Group Γ] [Fintype I] {l : Filter ℕ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] (a : I → Γ) (σ : ∀ i, Γ → Perm (X i))

def Model (l : Filter ℕ) : Prop :=
  ∀ g k : Γ, Close l (fun i => σ i g * σ i k) (fun i => σ i (g*k))

theorem Model.restrict {D : Type} [Group D] (hm : Model σ l) (f : D →* Γ) :
    Model (fun i => σ i ∘ f) l := by
  intro g k
  simpa only [Function.comp_apply,map_mul] using hm (f g) (f k)

omit [Group Γ] in
theorem defect_tends {V : ∀ i, Perm (X i)}
    (hv : ∀ k, Close l (fun i => V i * σ i (a k)) (fun i => σ i (a k) * V i)) :
    Tendsto (fun i => defect (σ i ∘ a) (V i)) l (𝓝 0) := by
  simpa only [defect,Function.comp_apply,sum_const_zero] using
    (tendsto_finset_sum univ fun k _ => show Tendsto
      (fun i => d (V i * σ i (a k)) (σ i (a k) * V i)) l (𝓝 0) from hv k)

theorem translations [∀ i, Nonempty (X i)] (Z : (Fin r → ℤ) → Γ)
    (hz : ∀ x y, Z (x+y) = Z x * Z y) (hcen : ∀ x g, Z x * g = g * Z x)
    {c h h₀ : ℝ} (hs : LocalSmooth a c h) (hh : 0 < h) (hc : 0 < c)
    (hm : Model σ l) (hh₀ : 0 < h₀) (he : ∀ᶠ i in l, Expands (σ i ∘ a) h₀) :
    ∃ (A : ℕ → Type) (_ : ∀ i, AddCommGroup (A i)) (_ : ∀ i, Fintype (A i))
      (ρ : ∀ i, (Fin r → ℤ) →+ A i) (U : ∀ i, A i → Perm (X i)) (δ : ℕ → ℝ),
      (∀ i, Function.Surjective (ρ i)) ∧ Tendsto δ l (𝓝 0) ∧ (∀ i, 0 ≤ δ i) ∧
      (∀ i x y, d (U i (x+y)) (U i x * U i y) ≤ δ i) ∧
      (∀ i x, defect (σ i ∘ a) (U i x) ≤ δ i) ∧
      ∀ z, Close l (fun i => U i (ρ i z)) (fun i => σ i (Z z)) := by
  obtain ⟨H,hG,hF,u,ε,hε,_,hu,hd,hsep,hcap⟩ := sofic_labels a σ hs hh hc hm hh₀ he
  let V z i := σ i (Z z)
  have hV : Approx l V := by
    intro x y
    unfold V
    rw [hz]
    exact (hm _ _).symm
  have hdef (z) : Tendsto (fun i => defect (σ i ∘ a) (V z i)) l (𝓝 0) := by
    apply defect_tends
    intro j
    have hl := hm (Z z) (a j)
    rw [hcen] at hl
    exact hl.trans (hm _ _).symm
  choose b hb using fun j => hcap _ (hdef (axis j))
  let η i := 2*ε i/h₀ + (2*(2*c)+1)*ε i
  have hη : Tendsto η l (𝓝 0) := by
    simpa only [mul_zero,zero_div,add_zero] using
      (((hε.const_mul 2).div_const h₀).add (hε.const_mul (2*(2*c)+1)))
  have ht : Tendsto (fun i => 1 - 2*ε i/h₀) l (𝓝 (1:ℝ)) := by
    simpa only [mul_zero,zero_div,sub_zero] using
      (((hε.const_mul 2).div_const h₀).const_sub (1:ℝ))
  obtain ⟨b',hc',hb'⟩ := commute_labels u V hV hη ht hu hsep b hb
  choose A GA FA ρ e hsρ heρ hem _ using fun i => abelian (b' i) (hc' i)
  let U i x := u i (e i x)
  have hp (i) (x y : A i) : d (U i (x+y)) (U i x * U i y) ≤ η i := by
    unfold U
    rw [hem]
    exact hu i _ _
  have h0 (i) : 0 ≤ ε i := (defect_nonneg ..).trans (hd i 1)
  have h1 (i) : 0 ≤ η i := (invariant.nonneg ..).trans (hu i 1 1)
  refine ⟨A,GA,FA,ρ,U,fun i => η i + ε i,hsρ,by simpa only [add_zero] using hη.add hε,
    fun i => add_nonneg (h1 i) (h0 i),fun i x y => (hp i x y).trans (le_add_of_nonneg_right (h0 i)),
    fun i x => (hd i (e i x)).trans (le_add_of_nonneg_left (h1 i)),?_⟩
  apply agree_fixed (P := fun z i => U i (ρ i z)) _ hV
  · intro j
    simpa only [U,heρ] using hb' j
  · intro x y
    apply close_bound hη
    intro i
    dsimp only
    rw [map_add]
    exact hp i _ _

end LinearTest.ChartsRecovery
