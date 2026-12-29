import LinearTest.LabelLimit

/-!
# From a smoothed graph to an improved permutation (P J.3)

Keep exactly the pairs isolated in both their row and column. A loss of
isolation under a diagonal generator can be charged to an edited row or
an edited column. Thus expansion on the original space controls the set
of discarded rows directly, without a multiplicity estimate.
-/
noncomputable section
namespace LinearTest.Hamming
open Equiv ExpanderMass Finset Filter
open scoped Classical symmDiff Topology

variable {X I : Type} [Fintype X] [Fintype I]

def graph (b : Perm X) : Set (X × X) := {p | b p.1 = p.2}

def edits (U V : Set (X × X)) : ℝ :=
  ((points (U ∆ V)).card : ℝ) / Fintype.card X

def shifted (s : Perm X) (U : Set (X × X)) := (fun p : X × X => (s p.1,s p.2)) ⁻¹' U

def diagonalError (σ : I → Perm X) (U : Set (X × X)) :=
  ∑ i, edits U (shifted (σ i) U)

private def pair (U : Set (X × X)) (x y : X) : Prop :=
  (x,y) ∈ U ∧ (∀ z, (x,z) ∈ U → z = y) ∧ (∀ z, (z,y) ∈ U → z = x)

private def good (U : Set (X × X)) := {x | ∃ y, pair U x y}

private theorem complete_partial (U : Set (X × X)) :
    ∃ p : Perm X, ∀ x y, pair U x y → p x = y := by
  let A := {x : X // x ∈ good U}
  let f (x : A) := Classical.choose x.property
  have hf (x : A) : pair U x.val (f x) := Classical.choose_spec x.property
  have hi : Function.Injective f := by
    intro x y he
    have hx := hf x
    rw [he] at hx
    exact Subtype.ext ((hf y).2.2 _ hx.1)
  let e := Equiv.ofInjective f hi
  refine ⟨e.extendSubtype,?_⟩
  intro x y h
  have hx : x ∈ good U := ⟨y,h⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ hx]
  exact h.2.1 _ (hf ⟨x,hx⟩).1

private theorem image_le (U : Set (X × X)) (f : X × X → X) :
    density (f '' U) ≤ (points U).card / (Fintype.card X : ℝ) := by
  have he : points (f '' U) = (points U).image f := by ext; simp [Set.mem_image]
  rw [density,he]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr card_image_le) (Nat.cast_nonneg _)

private theorem changed (U V : Set (X × X)) (b : Perm X) {s : Set X}
    (h : ∀ x ∈ s, pair U x (b x) ∧ ¬pair V x (b x)) :
    density s ≤ 2 * edits U V := by
  let E := U ∆ V
  rw [two_mul]
  refine le_trans (density_union_bound ?_) (add_le_add (image_le E Prod.fst)
    (image_le E (fun p => b.symm p.2)))
  intro x hx
  obtain ⟨⟨hu,hr,hc⟩,hn⟩ := h x hx
  by_cases hv : (x,b x) ∈ V
  · by_contra hd
    apply hn
    refine ⟨hv,?_,?_⟩
    · intro z hz
      apply hr
      by_contra he
      exact hd (Or.inl ⟨(x,z),Or.inr ⟨hz,he⟩,rfl⟩)
    · intro z hz
      apply hc
      by_contra he
      exact hd (Or.inr ⟨(z,b x),Or.inr ⟨hz,he⟩,b.symm_apply_apply x⟩)
  · exact Or.inl ⟨(x,b x),Or.inl ⟨hu,hv⟩,rfl⟩

private theorem graph_change (U : Set (X × X)) (b : Perm X) {s : Set X}
    (h : ∀ x ∈ s, ¬pair U x (b x)) : density s ≤ 2 * edits (graph b) U := by
  refine changed _ _ b (fun x hx => ⟨⟨rfl,fun _ h => Eq.symm h,fun _ h => b.injective h⟩,h x hx⟩)

omit [Fintype X] in
private theorem shift_pair {U : Set (X × X)} {s : Perm X} {x y : X}
    (h : pair (shifted s U) x y) : pair U (s x) (s y) := by
  refine ⟨h.1,?_,?_⟩
  · intro z hz
    obtain ⟨w,rfl⟩ := s.surjective z
    exact congrArg s (h.2.1 w hz)
  · intro z hz
    obtain ⟨w,rfl⟩ := s.surjective z
    exact congrArg s (h.2.2 w hz)

theorem improve_graph [Nonempty X] {σ : I → Perm X} {h : ℝ} (hh : 0 < h)
    (he : Expands σ h) (b : Perm X) (U : Set (X × X))
    (hclose : 2 * edits (graph b) U ≤ 1/2) :
    ∃ p : Perm X, d b p ≤ 2 * edits (graph b) U ∧
      defect σ p ≤ 2 * (Fintype.card I / h + 1) * diagonalError σ U := by
  obtain ⟨p,hp⟩ := complete_partial U
  have ok (x : X) (hx : x ∈ good U) : pair U x (p x) := by
    obtain ⟨y,hy⟩ := hx
    rwa [hp x y hy]
  have hs (s : Perm X) :
      density (boundary s (good U)) ≤ 2 * edits U (shifted s U) := by
    refine changed _ _ p (fun x hx => ⟨ok x hx.1,fun ht => hx.2 ?_⟩)
    exact ⟨_,shift_pair ht⟩
  have hv : density (good U)ᶜ ≤ 1/2 :=
    (graph_change U b (s := (good U)ᶜ) (fun x hx h => hx ⟨b x,h⟩)).trans hclose
  have hbad : h * density (good U)ᶜ ≤ 2 * diagonalError σ U := by
    have ha := he (good U)
    rw [density_compl] at hv ⊢
    rw [min_eq_right (by linarith only [hv] : 1-density (good U) ≤ density (good U))] at ha
    rw [diagonalError,mul_sum]
    exact ha.trans (sum_le_sum fun i _ => hs (σ i))
  have hstep (s : Perm X) : d (p*s) (s*p) ≤
      density (good U)ᶜ + 2 * edits U (shifted s U) := by
    let t := {x | pair U x (p x) ∧ ¬pair (shifted s U) x (p x)}
    have ht : density t ≤ 2 * edits U (shifted s U) := changed _ _ p fun _ hx => hx
    refine (density_union_bound (t := (good U)ᶜ) (w := t) ?_).trans (add_le_add le_rfl ht)
    intro x hx
    by_cases hg : x ∈ good U
    · exact Or.inr ⟨ok x hg,fun h => hx (hp _ _ (shift_pair h))⟩
    · exact Or.inl hg
  refine ⟨p,graph_change U b (fun x hx h => hx (hp x _ h).symm),?_⟩
  refine (sum_le_sum (s := univ) (fun i _ => hstep (σ i))).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  have hm : density (good U)ᶜ ≤ 2 * diagonalError σ U / h :=
    (le_div_iff₀ hh).mpr (by rwa [mul_comm])
  refine (add_le_add (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) le_rfl).trans_eq ?_
  unfold diagonalError
  ring

section Sequence
variable {Y : ℕ → Type} [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    (σ : ∀ i, I → Perm (Y i)) {l : Filter ℕ} {C ρ h : ℝ}

/-- Graph smoothing with the cut counted in both directions and all
masses measured in units of the original component size. -/
def SmoothGraphs (l : Filter ℕ) (C ρ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ i in l, ∀ b, defect (σ i) b ≤ ρ →
    ∃ U : Set (Y i × Y i), edits (graph b) U ≤ C * defect (σ i) b + η ∧
      diagonalError (σ i) U ≤ η

theorem improvement_of_smoothing (hh : 0 < h) (hexp : ∀ᶠ i in l, Expands (σ i) h)
    (hc : 0 ≤ C) (hs : SmoothGraphs σ l C ρ) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l,
      Improves (σ i) (2*C) (min ρ ((1/8)/(C+1))) δ := by
  intro δ hd
  let D : ℝ := 2 * (Fintype.card I / h + 1)
  have hD : 0 < D := by unfold D; positivity
  let η := min (1/8) (min (δ/2) (δ/D))
  have hp : 0 < η := by unfold η; positivity
  have hη : η ≤ 1/8 ∧ η ≤ δ/2 ∧ η ≤ δ/D :=
    ⟨min_le_left ..,(min_le_right ..).trans (min_le_left ..),
      (min_le_right ..).trans (min_le_right ..)⟩
  filter_upwards [hexp,hs η hp] with i he hU
  intro b hb
  obtain ⟨U,hbU,heU⟩ := hU b (hb.trans (min_le_left ..))
  have hu := (le_div_iff₀ (by positivity : 0 < C+1)).mp (hb.trans (min_le_right ..))
  have hclose : 2 * edits (graph b) U ≤ 1/2 := by
    linarith only [hu,hbU,hη.1,defect_nonneg (σ i) b]
  obtain ⟨p,hdp,hdef⟩ := improve_graph hh he b U hclose
  refine ⟨p,hdef.trans ?_,by linarith only [hdp,hbU,hη.2.1]⟩
  rw [mul_comm]
  exact (le_div_iff₀ hD).mp (heU.trans hη.2.2)

/-- P J.3 from the smoothed subsets of the diagonal graph. -/
theorem graph_label_limit (hh : 0 < h) (hexp : ∀ᶠ i in l, Expands (σ i) h)
    (hc : 0 ≤ C) (hρ : 0 < ρ) (hs : SmoothGraphs σ l C ρ) :
    ∃ (H : ℕ → Type) (_ : ∀ i, Group (H i)) (_ : ∀ i, Fintype (H i))
      (u : ∀ i, H i → Perm (Y i)) (ε : ℕ → ℝ),
      Tendsto ε l (𝓝 0) ∧ (∀ i, u i 1 = 1) ∧
      (∀ i a b, d (u i (a*b)) (u i a * u i b) ≤ 2*ε i/h + (2*(2*C)+1)*ε i) ∧
      (∀ i a, defect (σ i) (u i a) ≤ ε i) ∧
      (∀ i a b, a ≠ b → 1 - 2*ε i/h ≤ d (u i a) (u i b)) ∧
      ∀ b : ∀ i, Perm (Y i), Tendsto (fun i => defect (σ i) (b i)) l (𝓝 0) →
        ∃ a : ∀ i, H i, Tendsto (fun i => d (u i (a i)) (b i)) l (𝓝 0) :=
  label_limit σ hh hexp (by positivity : 0 ≤ 2*C)
    (by positivity : 0 < min ρ ((1/8)/(C+1))) (improvement_of_smoothing σ hh hexp hc hs)

end Sequence

end LinearTest.Hamming
