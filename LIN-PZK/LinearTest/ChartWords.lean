import LinearTest.ChartRelations

/-! # The input to chart recovery can be given by fixed words alone -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Filter Equiv Hamming Finset ExpanderMass Decomp
open scoped Topology Classical BigOperators Matrix
open Words

variable {I S R L : Type} [Fintype I] [Fintype S] [Fintype R]
    {r : ℕ} {l : Filter ℕ} {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (Y : ∀ i, R → Perm (X i)) (D : I → Shape r)
    (w : I → S → Test.W R) (off : (Fin r → ℤ) → Test.W R)
    {Γ : Type} [Group Γ] (a : R → Γ) (B : I → Subgroup Γ) (b : ∀ j, S → B j)
    (Z : (Fin r → ℤ) → Γ)

theorem word_sequence [Fintype L] [Nonempty L] (hp : RelativeT.Property Γ ⊤)
    (hpB : ∀ j, RelativeT.Property (B j) ⊤)
    (ha : Subgroup.closure (Set.range a) = ⊤)
    (hb : ∀ j, Subgroup.closure (Set.range (b j)) = ⊤)
    (hz : ∀ x y, Z (x+y) = Z x * Z y) (hcen : ∀ x g, Z x * g = g * Z x)
    (hker : ∀ j z, z ᵥ* (D j).v = 0 → Z z ∈ B j)
    (hw : ∀ j s, (word (Atom.orient a) (w j s))⁻¹ = gens B b j s)
    (hoff : ∀ z, (word (Atom.orient a) (off z))⁻¹ = Z z)
    (hrel : Laws a Y l) (hl : l ≤ atTop)
    {q : ℕ} {F : Finset (Fin r → ℤ)} (Q : ℕ → Tape r I L)
    (hq : ∀ i, Limited (Q i) q F) (π : ∀ i, (Q i).J → X i → L)
    (hloss : Tendsto (fun i => nativeLoss (Q i) w off (read (Y i)) (π i)) l (𝓝 0)) :
    ∃ (M : ℕ → ℕ) (_ : ∀ i, NeZero (M i)) (f : ∀ i, Tape.Tables D (Q i) (M i)),
      Tendsto (fun i => joint D (Q i) (M i) (f i)) l (𝓝 0) := by
  haveI : Countable Γ := (represents a ha).countable
  obtain ⟨σ,hm,hclose⟩ := word_model a Y ha hrel
  apply sequence σ a B b Z D hp hpB ha hb hz hcen hker hm hl Q hq π
  let τ i (v : Test.W R) := σ i ((word (Atom.orient a) v)⁻¹)
  let C v i := miss (read (Y i)) id (τ i) v
  have hc (v) : Tendsto (C v) l (𝓝 0) := hclose v
  obtain ⟨s,hs,_,he⟩ := envelope F (fun z => C (off z)) (fun _ _ => hc _)
  obtain ⟨t,ht,_,hg⟩ := envelope univ
    (fun p : I × S => C (w p.1 p.2)) (fun _ _ => hc _)
  obtain ⟨δ,hd,h0,h1,h2⟩ := pair hs ht
  have hchange (i) : nativeLoss (Q i) (gens B b) Z (σ i) (π i) ≤
      nativeLoss (Q i) w off (read (Y i)) (π i) + q * δ i + q * (Fintype.card S * δ i) := by
    have hu := change_loss (Q i) w off (read (Y i)) (π i) id (τ i) (hq i) (h0 i)
      (fun z hz' => (he z hz' i).trans (h1 i))
      (fun j k => (hg (j,k) (mem_univ _) i).trans (h2 i))
    simp only [id_eq,Function.comp_id,full_mean] at hu
    simpa only [nativeLoss,rawLoss,cutMean,Component.cuts,Function.comp_apply,τ,hw,hoff] using hu
  refine squeeze_zero (fun i => add_nonneg (rawLoss_nn ..) (cutMean_nn ..)) hchange ?_
  simpa only [mul_zero,add_zero] using
    ((hloss.add (hd.const_mul (q:ℝ))).add
      ((hd.const_mul (Fintype.card S:ℝ)).const_mul (q:ℝ)))

end LinearTest.ChartsRecovery
