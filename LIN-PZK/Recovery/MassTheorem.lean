import Recovery.GeoConclusion
import Recovery.MassCopies
import Recovery.MassBridge

/-!
# P Theorem 4.2 with corrected chamber mass hypothesis

Both versions start from labelled flags, their charts and the original
gluing data, before any pruning. In the application the input is an
expander on the unextended base, with padding and edits allowed.
-/
noncomputable section
namespace LinearTest.Repair
open Flags Pruning Filter ExpanderMass
open scoped Classical Topology

section
variable {m p q : ℕ} [Fact p.Prime] {δ η : ℝ}
    (A : ℕ → Source p) (L : ℕ → Type) [∀ n, Fintype (A n).E] [∀ n, Group (L n)]
    [∀ n, Fintype (L n)] [∀ n, MulAction (L n) (A n).F] [∀ n, MulAction (L n) (A n).V]
    [∀ n, MulAction (L n) (A n).E]
    {Z : ℕ → Type} [∀ n, Fintype (Z n)] [∀ n, Nonempty (Z n)] {I : Type}
    (C : ∀ n, (A n).H.Copies (Z n)) (T : ∀ n, I → Equiv.Perm (Z n))

theorem punctured_from_measured (hp : Sufficient m p δ η) (hq : 0 < q)
    (G : ∀ n, (A n).Assembly m) (H : ∀ n, (A n).Transports (L n))
    (hmask : Tendsto (fun n => (A n).H.error) atTop (𝓝 0))
    (hmoves : ∀ n i, (C n).PanelMove (T n i))
    (hm : Corners.MeasuredFloor T q) :
    ChamberConclusion A L m q δ η :=
  punctured_from_geometry A L hp hq G H hmask
    (Corners.cut_of_measured T _ (fun n => (C n).slots) hq hm
      (fun n i => (C n).shared (hmoves n i)))

variable {Y : ℕ → Type} [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    {Q : Type} [Fintype Q] [Nonempty Q] [Fintype I]

theorem punctured_from_padded (hp : Sufficient m p δ η)
    (G : ∀ n, (A n).Assembly m) (H : ∀ n, (A n).Transports (L n))
    (hmask : Tendsto (fun n => (A n).H.error) atTop (𝓝 0))
    (hmoves : ∀ i, ∃ D, ∀ n, (C n).PanelWord D (T n i))
    (e : ∀ n, Y n × Q ↪ Z n)
    (hpad : Tendsto (fun n => density (Set.range (e n))ᶜ) atTop (𝓝 0))
    (σ : ∀ n, I → Equiv.Perm (Y n))
    {h : ℝ} (hc : 0 < h) (hexp : ∀ n, Expands (σ n) h)
    (τ : ∀ n, I → Y n → Equiv.Perm Q)
    (hed : ∀ i, Tendsto (fun n => density
      {p : Y n × Q | T n i (e n p) ≠ e n (σ n i p.1, τ n i p.1 p.2)}) atTop (𝓝 0)) :
    ChamberConclusion A L m (Fintype.card Q) δ η := by
  apply punctured_from_geometry A L hp Fintype.card_pos G H hmask
  apply Corners.cut_of_padded_words T _ (fun n => (C n).slots) e hpad σ hc hexp τ hed
  intro i
  obtain ⟨D,hD⟩ := hmoves i
  exact ⟨D,fun n => (C n).word (hD n)⟩

end

/-- The threshold is chosen before the invariant mass, group, gluings,
and the sequence of words. A single restriction works for all words. -/
theorem corrected_chamber_threshold (m : ℕ) :
    ∃ (δ η : ℝ) (N : ℕ), ∀ (p : ℕ), N ≤ p → ∀ [Fact p.Prime] (q : ℕ), 0 < q →
      ∀ (A : ℕ → Source p) (L : ℕ → Type) [∀ n, Fintype (A n).E] [∀ n, Group (L n)]
        [∀ n, Fintype (L n)] [∀ n, MulAction (L n) (A n).F] [∀ n, MulAction (L n) (A n).V]
        [∀ n, MulAction (L n) (A n).E]
        (Z : ℕ → Type) [∀ n, Fintype (Z n)] [∀ n, Nonempty (Z n)] (I : Type)
        (C : ∀ n, (A n).H.Copies (Z n)) (T : ∀ n, I → Equiv.Perm (Z n)),
      (∀ n, (A n).Assembly m) → (∀ n, (A n).Transports (L n)) →
      Tendsto (fun n => (A n).H.error) atTop (𝓝 0) →
      (∀ n i, (C n).PanelMove (T n i)) → Corners.MeasuredFloor T q →
      ChamberConclusion A L m q δ η := by
  obtain ⟨δ,η,N,hN⟩ := Flags.threshold m
  refine ⟨δ,η,N,?_⟩
  intro p hp _ q hq A L _ _ _ _ _ _ Z _ _ I C T
  exact punctured_from_measured A L C T (hN p hp) hq

end LinearTest.Repair
