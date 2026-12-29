import LinearTest.ChartPull
import LinearTest.ChartExpanding

/-! # P Proposition D.2(ii) for groups with property (T)

No expansion, freeness, finite label or partition hypotheses are imposed
on the input permutation maps. Test costs and type-invariance costs are both
averaged with the actual joint query law. The filter may be atTop. -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Filter Equiv Hamming Finset ExpanderMass Decomp
open scoped Topology Classical BigOperators Matrix

variable {I S Γ R L : Type} [Group Γ] [Fintype I] [Fintype S] [Fintype R] [Countable Γ]
    {r : ℕ} {l : Filter ℕ} {X : ℕ → Type} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] (σ : ∀ i, Γ → Perm (X i))
    (a : R → Γ) (B : I → Subgroup Γ) (b : ∀ j, S → B j)
    (Z : (Fin r → ℤ) → Γ) (D : I → Shape r)

theorem sequence [Fintype L] [Nonempty L] (hp : RelativeT.Property Γ ⊤)
    (hpB : ∀ j, RelativeT.Property (B j) ⊤)
    (ha : Subgroup.closure (Set.range a) = ⊤)
    (hb : ∀ j, Subgroup.closure (Set.range (b j)) = ⊤)
    (hz : ∀ x y, Z (x+y) = Z x * Z y) (hcen : ∀ x g, Z x * g = g * Z x)
    (hker : ∀ j z, z ᵥ* (D j).v = 0 → Z z ∈ B j)
    (hm : Model σ l) (hl : l ≤ atTop)
    {q : ℕ} {F : Finset (Fin r → ℤ)} (Q : ℕ → Tape r I L)
    (hq : ∀ i, Limited (Q i) q F) (π : ∀ i, (Q i).J → X i → L)
    (hloss : Tendsto (fun i => nativeLoss (Q i) (gens B b) Z (σ i) (π i)) l (𝓝 0)) :
    ∃ (M : ℕ → ℕ) (_ : ∀ i, NeZero (M i)) (f : ∀ i, Tape.Tables D (Q i) (M i)),
      Tendsto (fun i => joint D (Q i) (M i) (f i)) l (𝓝 0) := by
  obtain ⟨c,h,_,hh,hs⟩ := Smooth.smoothing a hp ha
  let W (i : ℕ) := localLoss (Q i) (gens B b) Z (σ i) (π i)
  have hw : Tendsto (fun i => 𝔼 x, W i x) l (𝓝 0) := by
    simpa only [W,full_mean] using hloss
  obtain ⟨Y,FY,hY,τ,e,hexp,hm',he,hstat⟩ := Decomp.component a σ hs hh ha hm hl
    (fun _ : Unit => W) (fun _ _ _ => localLoss_nn ..) (fun _ => hw)
  let θ (i : ℕ) (j : (Q i).J) (y : Y i) := π i j (e i y)
  apply expanding τ a B b Z D hp hpB ha hb hz hcen hker hm' (by positivity) hexp Q hq θ
  obtain ⟨s,hs,_,hoff⟩ := envelope F (fun z i => miss (σ i) (e i) (τ i) (Z z)) (fun z _ => he _)
  obtain ⟨t,ht,_,hgen⟩ := envelope univ
    (fun p : I × S => fun i => miss (σ i) (e i) (τ i) (gens B b p.1 p.2)) (fun p _ => he _)
  obtain ⟨δ,hd,h0,h1,h2⟩ := pair hs ht
  have hchange (i) := change_loss (Q i) (gens B b) Z (σ i) (π i) (e i) (τ i) (hq i) (h0 i)
    (fun z hz' => (hoff z hz' i).trans (h1 i))
    (fun j k => (hgen (j,k) (mem_univ _) i).trans (h2 i))
  refine squeeze_zero (fun i => add_nonneg (rawLoss_nn ..) (cutMean_nn ..)) hchange ?_
  simpa only [mul_zero,add_zero] using
    (((hstat ()).add (hd.const_mul (q:ℝ))).add
      ((hd.const_mul (Fintype.card S:ℝ)).const_mul (q:ℝ)))

end LinearTest.ChartsRecovery
