import LinearTest.DrawMarginal
import LinearTest.TestPresentation

/-! # Combining the external block with the other word families
The first bit chooses the family, and the unused suffix is ignored.
These lemmas keep both distributions unchanged conditional on the choice. -/
noncomputable section
namespace LinearTest.Draw
open Finset Parity Test
open scoped BigOperators Classical

variable {m t : ℕ} {I : Type}

theorem mix_eval {a b : ℕ} (u : Bits a → Test I) (v : Bits b → Test I) (f : Test I → ℝ) :
    (𝔼 z, f (mix u v z)) = ((𝔼 x, f (u x)) + (𝔼 y, f (v y))) / 2 := by
  let e := (flip (a+b)).trans (Equiv.prodCongr (Equiv.refl _) (divide a b))
  refine (Fintype.expect_equiv e _
    (fun p => f (if p.1 then u p.2.1 else v p.2.2)) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ,expect_product,Fintype.expect_eq_sum_div_card,Fintype.sum_bool,
      Fintype.card_bool]
  simp [← univ_product_univ,expect_product]

section
variable {b : ℕ} (u : Bits b → Test I) (v : Bits t → Test I)

theorem mix_right_le (f : Test I → ℝ) (h : ∀ t, 0 ≤ f t) :
    (𝔼 z, f (v z)) ≤ 2 * (𝔼 z, f (mix u v z)) := by
  rw [mix_eval]
  linarith only [expect_nonneg (s := univ) (f := fun z => f (u z)) (fun z _ => h _)]

theorem mix_used (select : W I → Bool) (i : I) :
    used select (mix u v) i ↔ used select u i ∨ used select v i := by
  let e := (flip (b+t)).trans (Equiv.prodCongr (Equiv.refl _) (divide b t))
  have eq (d : Bool) (x : Bits b) (y : Bits t) :
      mix u v (e.symm (d,x,y)) = if d then u x else v y := by simp [e,mix]
  constructor
  · rintro ⟨z,w,hw,h⟩
    obtain ⟨⟨d,x,y⟩,rfl⟩ := e.symm.surjective z
    rw [eq] at hw
    cases d
    · exact Or.inr ⟨y,w,hw,h⟩
    · exact Or.inl ⟨x,w,hw,h⟩
  · rintro (⟨x,w,hw,h⟩ | ⟨y,w,hw,h⟩)
    · exact ⟨e.symm (true,x,fun _ => false),w,by rw [eq];exact hw,h⟩
    · exact ⟨e.symm (false,fun _ => false,y),w,by rw [eq];exact hw,h⟩

end

section
variable (ext : GroupAt m → I) (name : Gamma → I) (v : Bits t → Test I)

abbrev TestIndex := Bool ⊕ ↥(Set.range choose)

def laws (m : ℕ) : TestIndex → GroupAt m → ℝ :=
  firstLaw (Set.range choose) (reduction m) m (generator m)

def adjoin := mix (block ext name choose (generator m)) v

theorem adjoin_bounded {n L : ℕ} (hL : 3 ≤ L) (hv : ∀ z, Bounded n L (v z)) :
    ∀ z, Bounded n L (adjoin ext name v z) := by
  refine mix_all ?_ hv
  intro z
  have hb := block_bounded ext name choose (generator m) n z
  obtain ⟨w,hw⟩ := block_raw ext name choose (generator m) z
  rw [hw] at hb ⊢
  exact le_trans (show w.length ≤ 3 from hb) hL

theorem adjoin_coverage (hm : 0 < m) (D : ℝ) (hD : 0 ≤ D) :
    AnchorCoverage (Set.range choose) (reduction m) ext name (adjoin ext name v)
      (512+D) (laws m) := by
  have hc := block_coverage ext name choose (generator m) hm
  have h (f : W I → ℝ) (hn : ∀ w, 0 ≤ f w) :
      256 * rawMean (block ext name choose (generator m)) f ≤
        (512+D) * rawMean (adjoin ext name v) f := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD)
      (mean_nn f hn _))
    unfold adjoin
    rw [mix_mean]
    linarith only [mean_nn f hn v]
  exact ⟨fun f hn => (hc.uniform f hn).trans (h f hn),
    fun g hg f hn => (hc.fixed g hg f hn).trans (h f hn),
    fun g hg f hn => (hc.anchor g hg f hn).trans (h f hn),
    fun j f hn => (hc.laws j f hn).trans (h f hn)⟩

theorem adjoin_occurrence (hm : 0 < m) (σ : I → Option (GroupAt m))
    (he : ∀ h, σ (ext h) = some h) (ha : ∀ a ∈ Set.range choose, σ (name a) = none)
    (p : ℕ) [Fact p.Prime] (y : I) (D : ℝ) (hD : 0 ≤ D)
    (hdom : ∀ h, Test.occurrence σ p y v h ≤ D * ∑ j, laws m j h) (h : GroupAt m) :
    Test.occurrence σ p y (adjoin ext name v) h ≤ (512+D) * ∑ j, laws m j h := by
  have hu : Test.occurrence σ p y (block ext name choose (generator m)) h ≤
      3 * ∑ j, laws m j h := occurrence_bound ext name choose (generator m) σ he ha h hm p y
  have heq : Test.occurrence σ p y (adjoin ext name v) h =
      (Test.occurrence σ p y (block ext name choose (generator m)) h +
      Test.occurrence σ p y v h) / 2 :=
    mix_eval _ _ (fun t => tally σ (compile p y t) h)
  have hn : 0 ≤ ∑ j, laws m j h :=
    sum_nonneg (fun j _ => firstLaw_nn _ _ _ _ _ _)
  linarith only [heq,hu,hdom h,hn,mul_nonneg hD hn]

end

section
variable {I : ℕ → Type} {a b : ℕ → ℕ} (u : ∀ i, Bits (a i) → Test (I i))
  {v : ∀ i, Bits (b i) → Test (I i)} {x y : ∀ i, W (I i)}

theorem covered_mix (h : Covered v x y) : Covered (fun i => mix (u i) (v i)) x y := by
  obtain ⟨C,hC⟩ := h
  refine ⟨2 * |C|,?_⟩
  intro i f hn
  have hv := mean_nn f hn (v i)
  have hu := mean_nn f hn (u i)
  rw [mix_mean]
  linarith only [hC i f hn,mul_le_mul_of_nonneg_right (le_abs_self C) hv,
    mul_nonneg (abs_nonneg C) hu]

theorem commutes_mix {x y : ∀ i, I i} (h : Commutes v x y) :
    Commutes (fun i => mix (u i) (v i)) x y := covered_mix u h

theorem moves_mix {J : Type} {g : J → ∀ i, I i} {x : ∀ i, I i} (h : Moves v g x) :
    Moves (fun i => mix (u i) (v i)) g x := by
  intro j s
  obtain ⟨w,hw⟩ := h j s
  exact ⟨w,covered_mix u hw⟩

end
end LinearTest.Draw
