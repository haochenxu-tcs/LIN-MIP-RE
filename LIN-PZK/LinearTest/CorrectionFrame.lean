import LinearTest.CorrectionLimits
import LinearTest.FrameExtension

/-!
# Correction in a prescribed atom basis (P §2.3, G.3)

The extended representation acts on the old point space plus a single
new atom. One choice of enlargement and representation works for every
law with small first-factor defect, including all anchors.
-/

noncomputable section
namespace LinearTest.Correction
open Matrix Finset Filter Atom
open scoped Matrix BigOperators Topology

section Finite
variable {A n F : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
    [Fintype n] [DecidableEq n] [Group F] [Fintype F]

/-- Relabel in the prescribed basis and act trivially on the new atom. -/
def lifted (e : n ≃ Pt r) (V : U r) (k : ℕ) : unitaryGroup n ℂ →* U (extend r k) :=
  (pad (includeOld r k) (includeOld_iso r k)).comp (Frame.map e V).toMonoidHom

theorem framed (X : F → unitaryGroup n ℂ) (e : n ≃ Pt r) (V : U r) :
    ∃ (k : ℕ) (ρ : F →* U (extend r k)),
      (k : ℝ) ≤ 16 * Fintype.card n * eta X ∧
      ∀ ν : F → ℝ, (∀ h, 0 ≤ ν h) → (∑ h, ν h) = 1 →
        lawError ρ (fun h => lifted e V k (X h)) ν ≤ 6144 * eta X + 3 * etaLaw X ν := by
  obtain ⟨d, fd, dd, σ, T, hT, hl, hu, hb⟩ := correct X
  let k := Fintype.card d - Fintype.card n
  have hk : Fintype.card d = Fintype.card n + k := (Nat.add_sub_of_le hl).symm
  obtain ⟨e', V', he⟩ := Frame.extend e V T hT k hk
  refine ⟨k, (Frame.map e' V').toMonoidHom.comp σ, ?_, ?_⟩
  · rw [hk, Nat.cast_add] at hu
    exact le_of_add_le_add_left hu
  · intro ν hn hs
    have hd (h : F) :
        HS.dist₂ (Frame.map e' V' (σ h)) (lifted e V k (X h)) =
          HS.dist₂ (σ h) (pad T hT (X h)) := by
      change HS.dist₂ _ (pad (includeOld r k) (includeOld_iso r k) (Frame.map e V (X h))) = _
      rw [← he, Frame.dist_map]
    change (∑ h, ν h * HS.dist₂ (Frame.map e' V' (σ h)) (lifted e V k (X h))^2) ≤ _
    simp only [hd]
    exact hb ν hn hs

end Finite

section Sequence
variable {A n F : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {r : ∀ i, A i → ℕ} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] [∀ i, Group (F i)] [∀ i, Fintype (F i)] {l : Filter ℕ}

/-- Simultaneous control of all tested laws in the extended frame. -/
theorem framed_sequence (X : ∀ i, F i → unitaryGroup (n i) ℂ)
    (e : ∀ i, n i ≃ Pt (r i)) (V : ∀ i, U (r i))
    (hx : Tendsto (fun i => eta (X i)) l (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (ρ : ∀ i, F i →* U (extend (r i) (k i))),
      Tendsto (fun i => (k i : ℝ) / Fintype.card (n i)) l (𝓝 0) ∧
      ∀ ν : ∀ i, F i → ℝ, (∀ i h, 0 ≤ ν i h) → (∀ i, ∑ h, ν i h = 1) →
        Tendsto (fun i => etaLaw (X i) (ν i)) l (𝓝 0) →
        Tendsto (fun i => lawError (ρ i) (fun h => lifted (e i) (V i) (k i) (X i h)) (ν i))
          l (𝓝 0) := by
  choose k ρ hd hb using fun i => framed (X i) (e i) (V i)
  refine ⟨k, ρ, ?_, tested_laws X (fun i => ρ i)
    (fun i h => lifted (e i) (V i) (k i) (X i h)) hx hb⟩
  have ha (i : ℕ) : (k i : ℝ) / Fintype.card (n i) ≤ 16 * eta (X i) := by
    apply (div_le_iff₀ (by positivity : 0 < (Fintype.card (n i) : ℝ))).mpr
    rw [mul_right_comm]
    exact hd i
  apply squeeze_zero (fun i => by positivity) ha
  simpa only [mul_zero] using hx.const_mul 16

end Sequence
end LinearTest.Correction
