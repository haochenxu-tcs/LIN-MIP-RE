import LinearTest.DecompPack
import LinearTest.DecompReturn

/-! # Internal expansion on each retained component and the edit estimate -/
noncomputable section
namespace LinearTest.Decomp
open ExpanderMass Finset Equiv
open scoped Classical

variable {I X : Type} [Fintype I] [Fintype X] {h : ℝ} {σ : I → Perm X}
    {P : Set X}

theorem Inner.symmetric (he : Inner σ h P) {A : Set X} (ha : A ⊆ P) :
    h * min (density A) (density (P \ A)) ≤
      across σ A (P \ A) + across σ (P \ A) A := by
  have hs := split ha
  rcases le_total (density A) (density (P \ A)) with hh|hh
  · rw [min_eq_left hh]
    exact he A ha (by linarith)
  · rw [min_eq_right hh,add_comm]
    simpa only [Set.diff_diff_cancel_left ha] using he (P \ A) Set.diff_subset (by linarith)

/-- The push-forward of normalized counting measure from one component. -/
theorem density_val (hp : P.Nonempty) (A : Set P) :
    density (Subtype.val '' A) = density A * density P := by
  have hv : points (Subtype.val '' A) = (points A).image Subtype.val := by ext; simp
  have hc : Fintype.card P = (points P).card := Fintype.card_subtype (· ∈ P)
  have hn : (Fintype.card P : ℝ) ≠ 0 := by
    letI : Nonempty P := ⟨⟨_,hp.choose_spec⟩⟩
    exact_mod_cast Fintype.card_ne_zero
  rw [density,hv,card_image_of_injective _ Subtype.val_injective,density,density,← hc,
    ← mul_div_assoc,div_mul_cancel₀ _ hn]

variable {τ : I → Perm X} (ht : ∀ i x, x ∈ P ↔ τ i x ∈ P)
    (hk : ∀ i x, x ∈ P → σ i x ∈ P → τ i x = σ i x)

include hk in
theorem across_val (hp : P.Nonempty) (A : Set P) :
    across σ (Subtype.val '' A) (Subtype.val '' Aᶜ) ≤
      cut (fun i => (τ i).subtypePerm (ht i)) A * density P := by
  rw [cut,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← density_val hp]
  apply mono
  rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
  refine ⟨x,⟨hx,?_⟩,rfl⟩
  have hs : (τ i).subtypePerm (ht i) x = y := by
    apply Subtype.ext
    change τ i x = y.val
    rw [he]
    exact hk i x x.property (he ▸ y.property)
  change (τ i).subtypePerm (ht i) x ∉ A
  rwa [hs]

include hk in
theorem expands (hp : P.Nonempty) (he : Inner σ (h/2) P) :
    Expands (fun i => (τ i).subtypePerm (ht i)) (h/4) := by
  letI : Nonempty P := ⟨⟨_,hp.choose_spec⟩⟩
  intro A
  have hc := he.symmetric (Set.image_val_subset (γ := A))
  have hm (a b : ℝ) : min (a*density P) (b*density P) = min a b * density P := by
    rcases le_total a b with hh|hh
    · rw [min_eq_left hh,min_eq_left (mul_le_mul_of_nonneg_right hh (density_nonneg P))]
    · rw [min_eq_right hh,min_eq_right (mul_le_mul_of_nonneg_right hh (density_nonneg P))]
  rw [← Set.image_val_compl,density_val hp,density_val hp,density_compl,
    hm] at hc
  have ha := across_val ht hk hp A
  have hb := across_val ht hk hp Aᶜ
  rw [compl_compl,cut_compl] at hb
  apply le_of_mul_le_mul_right _ (pos hp)
  change h/4 * min (density A) (1 - density A) * density P ≤
    cut (fun i => (τ i).subtypePerm (ht i)) A * density P
  linarith only [ha,hb,hc]

variable {K : Finset (Set X)} {G : Set X}

theorem Pack.result (hp : Pack σ h G K) :
    Result σ (h/4) K (fun i => cycle (tag K) (σ i)) := by
  refine ⟨hp.disj,hp.ne,fun _ ha i => stable K hp.disj ha (σ i),
    fun _ ha i => preserve K hp.disj ha (σ i),?_,fun _ hx i => fixed K hx (σ i),
    fun i he => by rw [he,cycle_one],fun i j he => by rw [he,cycle_inv],fun _ _ he => by rw [he]⟩
  intro A ha
  exact expands _ (fun i => preserve K hp.disj ha (σ i)) (hp.ne A ha) (hp.core A ha)

theorem cover_bound {L : Type} (s : Finset L) (A : Set X) (B : L → Set X)
    (h : ∀ x ∈ A, ∃ i ∈ s, x ∈ B i) : density A ≤ ∑ i ∈ s, density (B i) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have he : A = ∅ := Set.not_nonempty_iff_eq_empty.mp (by simpa [Set.Nonempty] using h)
    rw [he,sum_empty]; simp [density,points]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    refine (density_union_bound (t := B i) (w := A \ B i) ?_).trans (add_le_add le_rfl (ih _ ?_))
    · exact fun x hx => or_iff_not_imp_left.mpr fun hn => ⟨hx,hn⟩
    · rintro x ⟨hx,hn⟩
      obtain ⟨j,hj,hu⟩ := h x hx
      exact ⟨j,(mem_insert.mp hj).resolve_left (fun e => hn (e ▸ hu)),hu⟩

theorem Result.price_le (hp : Result σ h K τ) :
    price σ K τ ≤ (1 + Fintype.card I) * density (missing K) + ∑ C ∈ K, cut σ C := by
  have hi (i : I) : density {x | σ i x ≠ τ i x} ≤ density (missing K) +
      ∑ C ∈ K, density (boundary (σ i) C) := by
    let A := {x | σ i x ≠ τ i x} \ missing K
    refine (density_union_bound (w := A) (t := missing K) ?_).trans
      (add_le_add le_rfl (cover_bound K A (boundary (σ i)) ?_))
    · exact fun _ hx => or_iff_not_imp_left.mpr fun hn => ⟨hx,hn⟩
    · rintro x ⟨hx,hn⟩
      change ¬∀ C ∈ K, x ∉ C at hn
      push_neg at hn
      obtain ⟨C,hC,hxc⟩ := hn
      exact ⟨C,hC,hxc,fun h => hx (hp.preserve C hC i x hxc h).symm⟩
  have he := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,sum_comm] at he
  rw [price,add_mul,one_mul,add_assoc]
  exact add_le_add le_rfl he

end LinearTest.Decomp
