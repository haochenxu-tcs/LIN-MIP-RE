import LinearTest.DrawPresentation
import LinearTest.ColorGuard

/-! # Point errors of individual retained structural tests
The estimates use the actual mass of each roster entry. Extra checks can
be raw relations, negative singleton masks for phase invariance, or other
field tests. A selected raw entry need not have a unique encoding. -/
noncomputable section
namespace LinearTest.Draw.Plan.Roster
open Finset Filter Parity Test Words Atom ChartsRecovery
open scoped BigOperators Classical Topology

theorem ham_d {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ} (a : Equiv.Perm (Pt r)) :
    ham a = Hamming.d a 1 := by
  unfold ham moved N Hamming.d ExpanderMass.density ExpanderMass.points
  apply congrArg (fun s : Finset (Pt r) => (s.card : ℝ) / Fintype.card (Pt r))
  ext x
  simp

variable {r k p L t : ℕ} {O : Type} {P : ℕ → Plan r k O} (R : Roster P)
  (h : R.Checked L t) [Fact p.Prime]

theorem case_bound (i) (S : (P i).Points p) (c : R.Case) (h : R.Checked L t) :
    pointLoss (R.select i) S.read S.f (R.emit i c) ≤
      2^t * (2 * S.error (R.sample i) (R.select i)) := by
  let cost := pointLoss (R.select i) S.read S.f
  have hnn := pointLoss_nn (R.select i) S.read S.f
  obtain ⟨z,hz⟩ := pick_onto (.inl R.mark : R.Case) (h.enough i) c
  have he : R.sample i z = R.emit i c := congrArg (R.emit i) hz
  rw [← he]
  apply (tape_term (fun z => cost (R.sample i z)) (fun _ => hnn _) z).trans
  apply mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (h.maximum i)) _ _
      (by positivity)
  · have hm := sampler_mean (P i).E (P i).ports (P i).accept (R.sample i) S.read S.f (R.select i)
    have hn : 0 ≤ 𝔼 a, pointLoss (fun _ => false) (S.read ∘ regroup) S.f
        (tableTrial (P i).E (P i).ports (P i).accept (P i).H p a) :=
      expect_nonneg (fun _ _ => pointLoss_nn _ _ _ _)
    unfold Points.error remaining
    rw [hm]
    unfold cost
    linarith only [hn]
  · exact expect_nonneg fun _ _ => hnn _

variable {A : Presentation.MatrixData P p} {l : Filter ℕ}
    {S : ∀ i, (P i).Points p} {d : ℕ → ℝ}
    (hs : (R.presentation h).Readout A l S d)
include hs

theorem case_limit (c : ∀ _ : ℕ, R.Case) :
    Tendsto (fun i => pointLoss (R.select i) (S i).read (S i).f (R.emit i (c i))) l (𝓝 0) := by
  exact squeeze_zero (fun _ => pointLoss_nn _ _ _ _) (fun i => R.case_bound i (S i) (c i) h)
    (by simpa only [mul_zero] using (hs.loss.const_mul 2).const_mul ((2:ℝ)^t))

theorem raw_limit (w : ∀ i, W (P i).Native)
    (hw : ∀ i, ∃ c, R.source i c = .raw (w i))
    (hu : ∀ i, R.select i (rename Sum.inl (w i)) = true) :
    Tendsto (fun i => Hamming.d (word (orient (S i).native) (w i)) 1) l (𝓝 0) := by
  choose c hc using hw
  have hc' := R.case_limit h hs c
  have he (i) :
      pointLoss (R.select i) (S i).read (S i).f (R.emit i (c i)) =
        Hamming.d (word (orient (S i).native) (w i)) 1 := by
    rw [emit,hc,promote,pointLoss,hu,if_pos rfl,rename_eval]
    rw [show (fun j => (S i).read (Sum.inl j)) = (S i).native from rfl,ham_d]
  simp only [he] at hc'
  exact hc'

theorem guard_limit (h2 : (2 : ZMod p) ≠ 0) (w : ∀ i, W (P i).Native)
    (hw : ∀ i, ∃ c, R.source i c = colorGuard (w i)) :
    Tendsto (fun i => colorLoss (S i).native (S i).f (w i)) l (𝓝 0) := by
  choose c hc using hw
  have hc' := R.case_limit h hs c
  have he (i) :
      pointLoss (R.select i) (S i).read (S i).f (R.emit i (c i)) =
        colorLoss (S i).native (S i).f (w i) := by
    rw [emit,hc]
    change pointLoss _ _ _ (colorGuard (rename Sum.inl (w i))) = _
    refine (pointLoss_colorGuard h2 (R.select i) (S i).read (S i).f (rename Sum.inl (w i))).trans ?_
    unfold colorLoss
    simp only [rename_eval]
    rfl
  simp only [he] at hc'
  exact hc'

theorem chart_limit (w : BitGame.ExternalPorts.Law (ground r))
    (hw : ∀ i, ∃ c, R.source i c = .raw (rename (fun a => some (.inl a)) w.val))
    (hu : ∀ i, R.select i
      (rename Sum.inl (rename (fun a => some (.inl a)) w.val)) = true) :
    Tendsto (fun i => BitGame.ExternalPorts.relCost w
      (fun a => (S i).native (some (.inl a)))) l (𝓝 0) := by
  have hl := R.raw_limit h hs (fun _ => rename (fun a => some (.inl a)) w.val) hw hu
  simp only [rename_eval] at hl
  exact hl

end LinearTest.Draw.Plan.Roster
