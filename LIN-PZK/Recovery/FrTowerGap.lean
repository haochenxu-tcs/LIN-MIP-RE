import Recovery.FrTower

/-! Simultaneous estimates for product actions on arbitrary powers.
The base commutator errors and the original strategy loss can be
transported with the same multiplicative loss. -/
noncomputable section
namespace LinearTest.Framing.Tower
open Draw Draw.Plan ChartsRecovery Test Words Equiv Atom Finset Filter
open scoped Classical Topology BigOperators
variable {r k p n : ℕ} {O : Type} {P : Plan r k O}
    (S : P.Points p) (j : Fin n)

theorem motion_eq (w : W (Ground r)) :
    Framing.motion (power S j) w = diag _ n (Framing.motion S w) := by
  unfold Framing.motion ChartsRecovery.read
  rw [map_inv,Test.word_map]
  rfl

theorem site_eq (b : P.J × Residue P.m) : atSite (power S j) b = diag _ n (atSite S b) := by
  unfold atSite assignment
  rw [map_inv,Test.word_map,read]
  rfl

theorem gap_le [Nonempty (Pt S.dim)] (w : W (Ground r)) (b : P.J × Residue P.m) :
    gap (Framing.motion (power S j) w) (atSite (power S j) b) ≤
      (n : ℝ) * gap (Framing.motion S w) (atSite S b) := by
  have h := distance (Framing.motion S w * atSite S b) (atSite S b * Framing.motion S w) n
  rw [map_mul,map_mul] at h
  rw [motion_eq,site_eq]
  exact h


def GapBound (S : P.Points p) (V : O → Shape r) (b : ℝ) :=
  ∀ z : P.J × Residue P.m, ∀ t,
    gap (Framing.motion S (guardWord (V (P.ty z)) t)) (atSite S z) ≤ b

theorem scaled [Nonempty (Pt S.dim)] {b : ℝ} {V : O → Shape r} (h : GapBound S V b) :
    GapBound (power S j) V ((n : ℝ) * b) :=
  fun z t => (gap_le S j _ _).trans (mul_le_mul_of_nonneg_left (h z t) (Nat.cast_nonneg _))

variable [Fact p.Prime]
theorem result {P : ℕ → Plan r k O} {T : ∀ i, (P i).Points p}
    {V : O → Shape r} {l : Filter ℕ} {b : ℕ → ℝ} (hb : Tendsto b l (𝓝 0))
    (he : ∀ i, GapBound (T i) V (b i))
    (G : ∀ i, Geometry (T i)) {δ C : ℝ} (hc : 0 ≤ C) (hv : ∀ i, (G i).Valid δ C) :
    Tendsto (fun i => ambient (G i) V) l (𝓝 0) := by
  have hlim : Tendsto (fun i => (k:ℝ) * (Fintype.card (Ground r) * (C * b i))) l (𝓝 0) := by
    simpa only [mul_zero] using ((hb.const_mul C).const_mul
      (Fintype.card (Ground r):ℝ)).const_mul (k : ℝ)
  exact squeeze_zero (fun i => ambient_nn (G i) (hv i).nn V)
    (fun i => ambient_le (G i) (hv i).cov hc V (he i)) hlim

end LinearTest.Framing.Tower
