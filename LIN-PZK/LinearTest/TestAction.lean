import LinearTest.CorrectionTests
import LinearTest.TestAnchors
import LinearTest.TestBridge
import LinearTest.FrameTransfer

/-! # Emitted word sampler to one model for all external labels (P §§2.1–2.3) -/
noncomputable section
namespace LinearTest.Test
open Atom Filter Parity Finset
open scoped Topology BigOperators Classical

variable {A I F : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {r : ∀ i, A i → ℕ} [∀ i, Nonempty (Pt (r i))]
    {D : Type} [Fintype D] {l : Filter ℕ}

theorem finite_signs (Y : D → ∀ i, U (r i))
    (hf : ∀ a, NormalizesSigns l (Y a))
    (hb : ∀ a, NormalizesSigns l (fun i => (Y a i)⁻¹)) :
    ∃ e : ℕ → ℝ, Tendsto e l (𝓝 0) ∧ ∀ a i,
      NearSigns (Y a i) (e i ^ 2 * N (r i)) ∧ NearSigns (Y a i)⁻¹ (e i ^ 2 * N (r i)) := by
  obtain ⟨ε,hε,hu,hv⟩ := normalizer_bounds (S := Set.univ) Y (fun a _ => hf a) (fun a _ => hb a)
  let e i := ∑ a, |ε a i|
  refine ⟨e, ?_, ?_⟩
  · simpa using tendsto_finset_sum univ (fun a _ => (hε a (Set.mem_univ _)).abs)
  intro a i
  have hle : ε a i ^ 2 * N (r i) ≤ e i ^ 2 * N (r i) := by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (single_le_sum
      (f := fun b => |ε b i|) (fun _ _ => abs_nonneg _) (mem_univ a)) _
  constructor
  · intro s
    obtain ⟨g,h⟩ := hu a (Set.mem_univ _) i s
    exact ⟨g,h.trans hle⟩
  · intro s
    obtain ⟨g,h⟩ := hv a (Set.mem_univ _) i s
    exact ⟨g,h.trans hle⟩

variable [∀ i, Group (F i)] [∀ i, Fintype (F i)]
    {Γ : Type} [Group Γ] [Countable Γ] {G : Set Γ}
    {J : Type} [Fintype J] {p : ℕ} [Fact p.Prime] {t : ℕ → ℕ} {n L : ℕ}

/-- All analytic hypotheses on the fixed generators are qualitative.
The three external correction error hypotheses follow from raw-word coverage. -/
theorem external_action (h : RelativeT.Property Γ ⊤) (hG : Subgroup.closure G = ⊤)
    (q : ∀ i, Γ →* F i) (hq : ∀ i, Function.Surjective (q i))
    (σ : ∀ i, I i → Option (F i)) (ext : ∀ i, F i → I i)
    (name : ∀ i j g, σ i j = some g → ext i g = j)
    (anchor : Γ → ∀ i, I i) (inner : D → ∀ i, I i)
    (Y : ∀ i, I i → U (r i)) (y : ∀ i, I i) (u : ∀ i, W (I i) → Bool)
    (v : ∀ i, Bits (t i) → Test (I i)) (f : ∀ i, A i → ZMod p)
    (hn : ∀ i z, Bounded n L (v i z)) (hsig : ∀ i, σ i (y i) = none)
    (hi : ∀ i j, used (u i) (v i) j → σ i j = none → ∃ a, inner a i = j)
    (ha : Tendsto (fun i => average (Y i) p (y i) (v i)) l (𝓝 0))
    (hy : Tendsto (fun i => HS.dist₂ (Y i (y i)) (phase (liftColor (r i) (f i)))) l (𝓝 0))
    (hm : ∀ b : ℝ, b < 1/36 → ∀ᶠ i in l, b < Atom.failure (liftColor (r i) (f i)))
    (hf : ∀ a, NormalizesSigns l (fun i => Y i (inner a i)))
    (hb : ∀ a, NormalizesSigns l (fun i => (Y i (inner a i))⁻¹))
    (hzf : ∀ a ∈ G, NormalizesSigns l (fun i => Y i (anchor a i)))
    (hzb : ∀ a ∈ G, NormalizesSigns l (fun i => (Y i (anchor a i))⁻¹))
    (C : ℝ) (ν : J → ∀ i, F i → ℝ)
    (hν : ∀ j i g, 0 ≤ ν j i g) (hs : ∀ j i, ∑ g, ν j i g = 1)
    (hdom : ∀ i g, occurrence (σ i) p (y i) (v i) g ≤ C * ∑ j, ν j i g)
    (hc : ∀ i, AnchorCoverage G (q i) (ext i) (fun a => anchor a i) (v i) C
      (fun j => ν j i)) :
    ∃ (k : ℕ → ℕ) (R : ∀ i, I i → Equiv.Perm (Pt (extend (r i) (k i))))
      (T : ∀ i, F i → Equiv.Perm (Pt (extend (r i) (k i)))) (d : ℕ → ℝ),
      Tendsto (fun i => (k i : ℝ) / N (r i)) l (𝓝 0) ∧ Tendsto d l (𝓝 0) ∧
      (∀ i g a, disagreement (T i g * T i a) (T i (g*a)) ≤ 45 * (d i)^2) ∧
      (∀ b : ℝ, b < 1/36 → ∀ᶠ i in l,
        b < Atom.failure (liftColor (extend (r i) (k i)) (fun a => Option.elim a 0 (f i)))) ∧
      Tendsto (fun i => 𝔼 z, pointLoss (u i) (assignPerm (σ i) (R i) (T i))
        (fun a => Option.elim a 0 (f i)) (v i z)) l (𝓝 0) ∧
      ∀ j : ∀ i, I i, (∀ i, used (u i) (v i) (j i) ∧ σ i (j i) = none) →
        (∀ a ∈ G, Tendsto (fun i =>
          HS.dist₂ (Y i (anchor a i) * Y i (j i)) (Y i (j i) * Y i (anchor a i))) l (𝓝 0)) →
        ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ i g,
          disagreement (T i g * R i (j i)) (R i (j i) * T i g) ≤ b i := by
  let X i g := Y i (ext i g)
  let Z a i := Y i (anchor a i)
  have heq (i : ℕ) : assign (σ i) (Y i) (X i) = Y i := by
    funext j
    unfold assign
    cases hs : σ i j with
    | none => rfl
    | some g => exact congrArg (Y i) (name i j g hs)
  obtain ⟨hx,hat,hz,hlaw⟩ := anchors q ext anchor Y p y v C ν hν hc ha
  obtain ⟨e,he,hsign⟩ := finite_signs (fun a i => Y i (inner a i)) hf hb
  refine corrected_tests_full h hG q hq σ Y X Z y u v f e hn hsig ?_ hy hm he
    ?_ ?_ hx hat hz hzf hzb C ν hν hs hdom hlaw
  · simpa only [heq] using ha
  · intro i j hu heq
    obtain ⟨a,rfl⟩ := hi i j hu heq
    exact (hsign a i).1
  · intro i j hu heq
    obtain ⟨a,rfl⟩ := hi i j hu heq
    exact (hsign a i).2

end LinearTest.Test
