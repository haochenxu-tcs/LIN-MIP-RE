import Advance.UnitNetwork
import Advance.UnitSiteCost

/-! The old-site average on the original points is controlled by
the norm error on the repaired space. Cell masses always refer to the
original cardinalities in the conclusion. -/
noncomputable section
namespace LinearTest.Path.Network
open Equiv Filter Finset ExpanderMass PanelRepair Expand Hon.FiniteImage Test Atom ChartsRecovery Matrix
open scoped Classical Topology Matrix
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {Γ I D J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ η : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ) (hG : Regulated N.G η) (z : ∀ i, J → Perm (X i))
    {r : ℕ → ℕ} {ε : ℕ → ℝ} (R : N.Sheet hG z r ε)
    (ht : Tendsto ε atTop (𝓝 0)) (hr : Tendsto r atTop l)


attribute [local instance] Matrix.frobeniusNormedAddCommGroup
set_option maxHeartbeats 180000

private def countMiss {X Y : Type} [Fintype X] (f g : X → Y) : ℝ :=
  (univ.filter fun x => f x ≠ g x).card

private theorem raw_growth {A Z : Type} [Fintype A] [Fintype Z] [Nonempty Z]
    {B W : A → Type} [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
    (e : ∀ i, B i ↪ Z) (α : ∀ i, B i ↪ W i) (h : Halo.Separate e)
    {ε : ℝ} (hε : 0 ≤ ε) (hh : ε ≤ 1/2)
    (ha : ∀ i, density (Set.range (α i))ᶜ ≤ ε) :
    ∀ F : Fintype (Halo.Total Z α), (@Fintype.card (Halo.Total Z α) F : ℝ) ≤ 2 * Fintype.card Z := by
  haveI : Nonempty (Halo.Total Z α) := Nonempty.map (Halo.base Z _) inferInstance
  have h0 := growth_of_halo (Halo.base Z (Halo.Pieces α)) (Halo.added_small e α h hε ha) hh
  let F₀ : Fintype (Halo.Total Z α) := inferInstance
  intro F
  rw [Subsingleton.elim F F₀]
  exact h0

private theorem site_sum {I : Type} [Fintype I] (m f e : I → ℝ)
    {d D ε t : ℝ} (hd : 0 < d) (hD : 0 < D) (hg : D ≤ 2*d)
    (hε : 0 ≤ ε) (ht : 0 ≤ t) (hm : ∑ i, m i ≤ d)
    (hs : ∀ i, m i * f i ≤ ε*m i + e i)
    (he : (∑ i, e i)/D ≤ t) :
    ∑ i, m i / d * f i ≤ ε + 2*t := by
  have hh := sum_le_sum (s:=univ) fun i _ => hs i
  rw [sum_add_distrib,← mul_sum] at hh
  have he' := (div_le_iff₀ hD).mp he
  calc
    _ = (∑ i, m i * f i) / d := by
      rw [sum_div]
      exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
    _ ≤ ε + 2*t := by
      apply (div_le_iff₀ hd).mpr
      exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hm hε)
        (he'.trans (mul_le_mul_of_nonneg_left hg ht))).trans_eq (by ring))

variable [∀ i, Nonempty (X i)]

theorem site_growth (i : ℕ) (hε : 0 ≤ ε i) (hε' : ε i ≤ 1/2) :
    (Fintype.card (N.Extended hG z R i) : ℝ) ≤ 2 * Fintype.card (X (r i)) := by
  haveI : ∀ A, Nonempty (R i A).Z := fun A => ⟨(R i A).ne.choose⟩
  exact raw_growth (Store.raw (T.S (r i))) (fun A => (R i A).e)
    (Store.raw_separate _) hε hε' (fun A => (R i A).full)
    (inferInstance : Fintype (N.Extended hG z R i))

omit [∀ i, Nonempty (X i)] in
theorem site_err (i : ℕ) (V : Perm (X (r i))) (A : (T.S (r i)).Cell)
    (b : twoCenter (N.G.L (r i) A).H) :
    (Fintype.card ((T.S (r i)).Space A) : ℝ) * siteError (Store.raw (T.S (r i)) A)
      V ((N.G.L (r i) A).u b.val) ≤ ε i * Fintype.card ((T.S (r i)).Space A) +
      countMiss (fun y => Store.move (T.S (r i)) (R i) V (N.embed hG z R i A y))
        (N.shiftsIn hG z R i A b) := by
  exact (R i A).site_charge (Store.raw _ A) (Store.old _ (R i)) (Store.put _ (R i) A)
    V (Store.move _ (R i) V) (Store.old_eq _ (R i) A) (Store.move_old _ (R i) V) b

theorem site_packet (i : ℕ) (hε : 0 ≤ ε i) (hε' : ε i ≤ 1/2)
    (V : Perm (X (r i)))
    (M : Matrix (N.Extended hG z R i) (N.Extended hG z R i) ℂ)
    (hM : InShifts (N.embed hG z R i) (fun A => (R i A).act) M) :
    (∑ A, ((Fintype.card ((T.S (r i)).Space A) : ℝ) / Fintype.card (X (r i))) *
      siteError (Store.raw (T.S (r i)) A) V
        ((N.G.L (r i) A).u (N.modeIn hG z R i (Store.move (T.S (r i)) (R i) V) A).val)) ≤
      ε i + 2 * Internal.delta (pointColumns (Store.move (T.S (r i)) (R i) V)) M := by
  let S := T.S (r i)
  let W := Store.move S (R i) V
  let E := N.embed hG z R i
  let P := fun A => (R i A).act
  let b := N.modeIn hG z R i W
  let err := fun A => countMiss (fun y => W (E A y)) (Halo.shifts E P A (b A))
  haveI : Nonempty (N.Extended hG z R i) :=
    ⟨Store.old S (R i) (Classical.arbitrary (X (r i)))⟩
  have hc := N.site_growth hG z R i hε hε'
  have hq := Halo.mode_from_class E (Store.separate S (R i)) P hM W
  have ht' : 0 ≤ Internal.delta (pointColumns W) M := by
    unfold Internal.delta
    exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  refine site_sum (fun A => (Fintype.card (S.Space A) : ℝ))
      (fun A => siteError (Store.raw S A) V ((N.G.L (r i) A).u (b A).val))
      err (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
      hc hε ht'
      (Halo.sum_bound (Store.raw S) (Store.raw_separate S)) ?_ hq
  exact fun A => N.site_err hG z R i V A (b A)

end LinearTest.Path.Network
