import LinearTest.ChartUniform

/-! # Common period on expanding approximations, with indexed colors -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Filter Equiv Hamming Finset ExpanderMass Decomp
open scoped Topology Classical BigOperators Matrix

variable {I S Γ R L : Type} [Group Γ] [Fintype I] [Fintype S] [Fintype R] [Countable Γ]
    {r : ℕ} {l : Filter ℕ} {X : ℕ → Type} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] (σ : ∀ i, Γ → Perm (X i))
    (a : R → Γ) (B : I → Subgroup Γ) (b : ∀ j, S → B j)
    (Z : (Fin r → ℤ) → Γ) (D : I → Shape r)

theorem rounding_zero {ε : ℕ → ℝ} (hε : Tendsto ε l (𝓝 0)) (r : ℕ) (h : ℝ) :
    Tendsto (fun i => rounding r h (ε i) 0) l (𝓝 0) := by
  have ht := ((hε.const_mul 2).add ((hε.const_mul 3).div_const h)).const_mul
    (131 + 33*(r:ℝ))
  simpa only [rounding,base,zero_add,mul_zero,zero_div,add_zero] using
    ht.add ((hε.div_const h).const_mul 2)

theorem expanding [Fintype L] [Nonempty L] (hp : RelativeT.Property Γ ⊤)
    (hpB : ∀ j, RelativeT.Property (B j) ⊤)
    (ha : Subgroup.closure (Set.range a) = ⊤)
    (hb : ∀ j, Subgroup.closure (Set.range (b j)) = ⊤)
    (hz : ∀ x y, Z (x+y) = Z x * Z y) (hcen : ∀ x g, Z x * g = g * Z x)
    (hker : ∀ j z, z ᵥ* (D j).v = 0 → Z z ∈ B j)
    (hm : Model σ l)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (hexp : ∀ᶠ i in l, Expands (σ i ∘ a) h₀)
    {q : ℕ} {F : Finset (Fin r → ℤ)} (Q : ℕ → Tape r I L)
    (hq : ∀ i, Limited (Q i) q F) (π : ∀ i, (Q i).J → X i → L)
    (hloss : Tendsto (fun i => nativeLoss (Q i) (gens B b) Z (σ i) (π i)) l (𝓝 0)) :
    ∃ (M : ℕ → ℕ) (_ : ∀ i, NeZero (M i)) (f : ∀ i, Tape.Tables D (Q i) (M i)),
      Tendsto (fun i => joint D (Q i) (M i) (f i)) l (𝓝 0) := by
  obtain ⟨A,GA,FA,ρ,U,h,K,τ,ε,hh,hε,h0,dec,hed,hmul,hdef,hbasis,hoff⟩ :=
    uniform σ a B b Z D F hp hpB ha hb hz hcen hker hm hh₀ hexp
  let M i := Fintype.card (A i)
  haveI hM : ∀ i, NeZero (M i) := fun i => ⟨Fintype.card_pos.ne'⟩
  let t i := rawLoss (Q i) Z (σ i) (π i)
  let c i := cutMean (Q i) (gens B b) (σ i) (π i)
  have ht : Tendsto t l (𝓝 0) := squeeze_zero (fun i => rawLoss_nn ..)
    (fun i => le_add_of_nonneg_right (cutMean_nn ..)) hloss
  have hc : Tendsto c l (𝓝 0) := squeeze_zero (fun i => cutMean_nn ..)
    (fun i => le_add_of_nonneg_left (rawLoss_nn ..)) hloss
  have hn (i) : ∃ f : Tape.Tables D (Q i) (M i),
      joint D (Q i) (M i) f ≤ t i + (q * (ε i + rounding r h (ε i) 0) + 2 / h * c i) := by
    let ty := (Q i).ty
    obtain ⟨f,hf⟩ := native_rate (ρ i) (U i) (π i)
      (fun j => (D (ty j)).width) (fun j => (D (ty j)).v) (fun j => (D (ty j)).w)
      (fun j => σ i ∘ gens B b (ty j)) (fun j => τ i (ty j)) (fun j => K i (ty j))
      (Q i).ar (Q i).name (Q i).off (fun ω k => σ i (Z ((Q i).off ω k))) (Q i).accept
      hh (h0 i) (fun j => (D (ty j)).split) (fun j => dec i (ty j))
      (fun j => hed i (ty j)) (hmul i) (fun j => hdef i (ty j)) (fun j => hbasis i (ty j))
    exact ⟨f,hf.trans (add_le_add le_rfl (charge_bound (Q i) (gens B b) Z (σ i) (π i)
      (hq i) (ρ i) (U i) hh (h0 i) (hoff i)))⟩
  choose f hf using hn
  refine ⟨M,hM,f,squeeze_zero (fun i => joint_nn _ _ _ _) hf ?_⟩
  simpa only [mul_zero,add_zero] using ht.add
    (((hε.add (rounding_zero hε r h)).const_mul (q:ℝ)).add (hc.const_mul (2/h)))

end LinearTest.ChartsRecovery
