import Advance.ExpandTrim
import LinearTest.SmoothClosure

/-! # From marked Kazhdan models to a large family of expanding components

This uses local smoothing with multiplication on the Kazhdan *cover*.
Injectivity of the approximate action and asymptotic freeness are unnecessary.
The same edits work for all fixed words.  No restriction to an orbit of
positive limiting mass occurs.
-/
noncomputable section
namespace LinearTest.Expand
open Filter Hamming ExpanderMass Decomp Equiv Finset
open scoped Classical Topology BigOperators

variable {Γ I : Type} [Fintype I] {a : I → Γ} {h : ℝ}

structure Stage (a : I → Γ) (h : ℝ) (X : Type) [Fintype X] where
  K : Finset (Set X)
  π : Γ → Perm X
  disj : (↑K : Set (Set X)).PairwiseDisjoint id
  ne : ∀ A ∈ K, A.Nonempty
  stable : ∀ g A, A ∈ K → ∀ x, x ∈ A ↔ π g x ∈ A
  exp : ∀ A, ∀ ha : A ∈ K, Expands (fun j => (π (a j)).subtypePerm (stable _ A ha)) h

namespace Stage
variable {Y : Type} [Fintype Y] (s : Stage a h Y)

abbrev Cell := ↥(s.K)
abbrev Space (A : s.Cell) := ↥A.val

instance space_nonempty (A : s.Cell) : Nonempty (s.Space A) :=
  (s.ne A.val A.property).to_subtype

def action (A : s.Cell) (g : Γ) : Perm (s.Space A) :=
  (s.π g).subtypePerm (s.stable g A.val A.property)

theorem expands (A : s.Cell) : Expands (s.action A ∘ a) h :=
  s.exp A.val A.property

theorem component (A : s.Cell) (x : s.Space A) : tag s.K x = A.val :=
  tag_cell s.K s.disj A.property x.property

theorem action_val (A : s.Cell) (g : Γ) (x : s.Space A) :
    (s.action A g x).val = s.π g x := rfl

end Stage

variable [Group Γ] {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}

structure Tower (a : I → Γ) (h : ℝ) (X : ℕ → Type) [∀ i, Fintype (X i)] (l : Filter ℕ) where
  S : ∀ i, Stage a h (X i)
  cover : Tendsto (fun i => density (missing (S i).K)) l (𝓝 0)
  mult : ∀ g k, Uniform l (fun i A =>
    d ((S i).action A g * (S i).action A k) ((S i).action A (g*k)))

def Tower.Tracks (T : Tower a h X l) (f : ∀ i, X i → ℝ) :=
  Uniform l (fun i (A : (T.S i).Cell) => mean (f i) A.val)

theorem mismatch_distance {Y : Type} [Fintype Y] (p q : Perm Y) :
    (𝔼 x, mismatch p q x) = d p q := mismatch_mean p q id

set_option maxHeartbeats 800000 in
/-- The same component family satisfies the countably many tests, retains the
given letters and all fixed group elements, and satisfies multiplication
uniformly on the family.  The ambient comparison is also supplied. -/
theorem expand_all [Countable Γ] (a : I → Γ) (hT : RelativeT.Property Γ ⊤)
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    ∃ h : ℝ, 0 < h ∧
    ∀ {J : Type} [Countable J] {Y : ℕ → Type} [∀ i, Fintype (Y i)]
      [∀ i, Nonempty (Y i)] {L : Filter ℕ}, L ≤ atTop →
    ∀ (σ : ∀ i, Γ → Perm (Y i)) (p : ∀ i, I → Perm (Y i)),
      (∀ g k : Γ, Tendsto (fun i => d (σ i g * σ i k) (σ i (g*k))) L (𝓝 0)) →
      (∀ j, Tendsto (fun i => d (σ i (a j)) (p i j)) L (𝓝 0)) →
    ∀ F : J → ∀ i, Y i → ℝ, (∀ j i x, 0 ≤ F j i x) →
      (∀ j, Tendsto (fun i => 𝔼 x, F j i x) L (𝓝 0)) →
    ∃ T : Tower a h Y L,
      (∀ g, Near L (fun i => σ i g) (fun i => (T.S i).π g)) ∧
      (∀ j, Near L (fun i => p i j) (fun i => (T.S i).π (a j))) ∧
      (∀ g, T.Tracks (fun i => mismatch (σ i g) ((T.S i).π g))) ∧
      (∀ j, T.Tracks (fun i => mismatch (p i j) ((T.S i).π (a j)))) ∧
      ∀ j, T.Tracks (F j) := by
  obtain ⟨b,hb,H⟩ := Smooth.decomposition a hT ha
  refine ⟨b,hb,?_⟩
  intro J _ Y _ _ L hL σ p hm hgen F hn hf
  obtain ⟨K,ρ,hR,hp⟩ := H σ hm
  obtain ⟨π,hr,hb',ha',hm'⟩ := extend ha hm hR hp
  have hmiss : Tendsto (fun i => density (missing (K i))) L (𝓝 0) := by
    refine squeeze_zero (fun _ => density_nonneg _) (fun i => ?_) hp
    exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => density_nonneg _))
  have hg (j : I) : Near L (fun i => p i j) (fun i => π i (a j)) :=
    (Near.symm (p := fun i => σ i (a j)) (q := fun i => p i j) (hgen j)).trans (hb' _)
  let D : J ⊕ I ⊕ Γ ⊕ (Γ × Γ) → ∀ i, Y i → ℝ := Sum.elim F (Sum.elim
    (fun j i => mismatch (p i j) (π i (a j))) (Sum.elim
    (fun g i => mismatch (σ i g) (π i g))
    (fun g i => mismatch (π i g.1 * π i g.2) (π i (g.1*g.2)))))
  have hd : ∀ k i x, 0 ≤ D k i x := by
    rintro (j|j|g|g) i x
    · exact hn _ _ _
    all_goals exact mismatch_nn _ _ _
  have ht : ∀ k, Tendsto (fun i => 𝔼 x, D k i x) L (𝓝 0) := by
    rintro (j|j|g|g)
    · exact hf j
    · simpa only [D,Sum.elim_inr,Sum.elim_inl,mismatch_distance] using
        (show Tendsto (fun i => d (p i j) (π i (a j))) L (𝓝 0) from hg j)
    · simpa only [D,Sum.elim_inr,Sum.elim_inl,mismatch_distance] using
        (show Tendsto (fun i => d (σ i g) (π i g)) L (𝓝 0) from hb' g)
    · simpa only [D,Sum.elim_inr,mismatch_distance] using hm' g.1 g.2
  obtain ⟨M,hs,hmM,hu⟩ := thin hL K (fun i => (hR i).disj) (fun i => (hR i).ne) hmiss D hd ht
  let S : ∀ i, Stage a b (Y i) := fun i => {
    K := M i, π := π i
    disj := fun _ hx _ hy => (hR i).disj (hs i hx) (hs i hy)
    ne := fun A hA => (hR i).ne A (hs i hA)
    stable := fun g A hA => hr g i A (hs i hA)
    exp := by
      intro A hA
      have he : (fun j => (π i (a j)).subtypePerm (hr (a j) i A (hs i hA))) =
          fun j => (ρ i j).subtypePerm ((hR i).stable A (hs i hA) j) := by
        funext j
        ext x
        exact congrArg (fun v : Perm (Y i) => v x) (congrFun (ha' i) j)
      rw [he]
      exact (hR i).expand A (hs i hA) }
  have hu' (g k : Γ) : Uniform L (fun i A =>
      d ((S i).action A g * (S i).action A k) ((S i).action A (g*k))) := by
    intro δ hδ
    filter_upwards [hu (.inr (.inr (.inr (g,k)))) δ hδ] with i hi
    intro A
    rw [Stage.action,Stage.action,Stage.action,← subtype_d]
    exact hi A
  exact ⟨⟨S,hmM,hu'⟩,hb',hg,fun g => hu (.inr (.inr (.inl g))),
    fun j => hu (.inr (.inl j)),fun j => hu (.inl j)⟩

end LinearTest.Expand
