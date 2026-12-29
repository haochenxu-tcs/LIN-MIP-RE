import LinearTest.ChartKernel

/-! # Simultaneous bounds for all fixed maps, offsets and kernel generators -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Filter Equiv Hamming Finset ExpanderMass Decomp
open scoped Topology Classical BigOperators Matrix

variable {I S Γ R L : Type} [Group Γ] [Fintype I] [Fintype S] [Fintype R] [Countable Γ]
    {r : ℕ} {l : Filter ℕ} {X : ℕ → Type} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] (σ : ∀ i, Γ → Perm (X i))
    (a : R → Γ) (B : I → Subgroup Γ) (b : ∀ j, S → B j)
    (Z : (Fin r → ℤ) → Γ) (D : I → Shape r)

def kerAxis (j : I) (k : Fin r) := kernelProj (D j).v (D j).w (axis k)

theorem uniform (F : Finset (Fin r → ℤ)) (hp : RelativeT.Property Γ ⊤)
    (hpB : ∀ j, RelativeT.Property (B j) ⊤)
    (ha : Subgroup.closure (Set.range a) = ⊤)
    (hb : ∀ j, Subgroup.closure (Set.range (b j)) = ⊤)
    (hz : ∀ x y, Z (x+y) = Z x * Z y) (hcen : ∀ x g, Z x * g = g * Z x)
    (hker : ∀ j z, z ᵥ* (D j).v = 0 → Z z ∈ B j)
    (hm : Model σ l)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (hexp : ∀ᶠ i in l, Expands (σ i ∘ a) h₀) :
    ∃ (A : ℕ → Type) (_ : ∀ i, AddCommGroup (A i)) (_ : ∀ i, Fintype (A i))
      (ρ : ∀ i, (Fin r → ℤ) →+ A i) (U : ∀ i, A i → Perm (X i))
      (h : ℝ) (K : ∀ i, I → Finset (Set (X i))) (τ : ∀ i, I → S → Perm (X i)) (ε : ℕ → ℝ),
      0 < h ∧ Tendsto ε l (𝓝 0) ∧ (∀ i, 0 ≤ ε i) ∧
      (∀ i j, Result (σ i ∘ gens B b j) h (K i j) (τ i j)) ∧
      (∀ i j, price (σ i ∘ gens B b j) (K i j) (τ i j) ≤ ε i) ∧
      (∀ i x y, d (U i (x+y)) (U i x * U i y) ≤ ε i) ∧
      (∀ i j x, defect (σ i ∘ gens B b j) (U i x) ≤ ε i) ∧
      (∀ i j k, rate (fun x => part (K i j) (U i (ρ i (kerAxis D j k)) x) =
        part (K i j) x) ≤ 2*ε i) ∧
      ∀ i z, z ∈ F → d (U i (ρ i z)) (σ i (Z z)) ≤ ε i := by
  obtain ⟨c,h,hc,hh,hs⟩ := Smooth.smoothing a hp ha
  obtain ⟨A,GA,FA,ρ,U,δ,_,hd,_,hmul,hcomm,hZ⟩ :=
    translations a σ Z hz hcen hs hh hc hm hh₀ hexp
  obtain ⟨h',K,τ,η,hh',hη,dec,hed,hdef⟩ := charts a B b U hpB hb ha hm hd hcomm
  let err (p : I × Fin r) (i : ℕ) := rate (fun x =>
    part (K i p.1) (U i (ρ i (kerAxis D p.1 p.2)) x) = part (K i p.1) x)
  have hr (p : I × Fin r) : Tendsto (err p) l (𝓝 0) := by
    let j := p.1
    let z := kerAxis D j p.2
    have hz' : Z z ∈ B j := hker j z (kernelProj_mem _ _ (D j).split _)
    exact preserve_limit (b j) (hb j) (Model.restrict σ hm (B j).subtype)
      (K := fun i => K i j) (τ := fun i => τ i j) (fun i => dec i j) hη
      (fun i => hed i j) ⟨Z z,hz'⟩ (fun i => U i (ρ i z)) (hZ z)
  obtain ⟨s,hs,_,hbasis⟩ := envelope univ err (fun p _ => hr p)
  obtain ⟨t,ht,_,hoff⟩ := envelope F (fun z i => d (U i (ρ i z)) (σ i (Z z))) (fun z _ => hZ z)
  obtain ⟨u,hu,_,hu₁,hu₂⟩ := pair hd hη
  obtain ⟨v,hv,_,hv₁,hv₂⟩ := pair hs ht
  obtain ⟨ε,hε,h0,h1,h2⟩ := pair hu hv
  exact ⟨A,GA,FA,ρ,U,h',K,τ,ε,hh',hε,h0,dec,
    fun i j => (hed i j).trans ((hu₂ i).trans (h1 i)),
    fun i x y => (hmul i x y).trans ((hu₁ i).trans (h1 i)),
    fun i j x => (hdef i j x).trans ((hu₂ i).trans (h1 i)),
    fun i j k => (hbasis (j,k) (mem_univ _) i).trans
      ((hv₁ i).trans ((h2 i).trans (by linarith only [h0 i]))),
    fun i z hz' => (hoff z hz' i).trans ((hv₂ i).trans (h2 i))⟩

end LinearTest.ChartsRecovery
