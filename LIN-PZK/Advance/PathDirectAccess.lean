import Recovery.FrFamily

/-! # The exact unframed access cost

For each sampled occurrence the label at the inverse translated slot
is transported by the corresponding backward isomorphism. There is no
conditioning on the external address or on the chosen rank. -/
noncomputable section
namespace LinearTest.Framing
open Finset Equiv ChartsRecovery BitGame BitGame.ExternalPorts Character
open scoped BigOperators Classical
attribute [local instance] allFrames

variable {B X K J M H E A : Type} [CommGroup B] {p : ℕ} [Fact p.Prime]
    {r : A → ℕ} (D : X → Patch (Atom.Pt r) B p)
    (Y : K → Perm X) (a : K → X → MulAut B) (lab : J × H → X → B)
    (S : Name M J E → Perm (Atom.Pt r)) (q : Access M K J H)

def returned (x : X) (i : Fin q.native.k) : B :=
  back Y a (q.internal i) x (lab ((q.native.u i).2,q.address i) (read Y (q.internal i) x))

def occurrence (x : X) (i : Fin q.native.k) : ℕ :=
  native (D x) (shift S q.native.u i) (returned Y a lab q x i)

def directPort (x : X) : ℝ :=
  ((univ.sup (occurrence D Y a lab S q x) : ℕ) : ℝ) / (D x).size

theorem returned_label (x : X) (s : MulAut B) (i : Fin q.native.k) :
    labels (lift Y a) (name lab) (chart q) (x,s) i = s (returned Y a lab q x i) := by
  have h : target (lift Y a) (chart q) (x,s) i =
      (read Y (q.internal i) x,s * back Y a (q.internal i) x) := read_lift ..
  rw [labels,h]
  rfl

theorem transport_exact (x : X) (s : MulAut B) :
    ExternalPorts.transport (patches D) (lift Y a) (name lab) S q (x,s) =
      directPort D Y a lab S q x := by
  unfold ExternalPorts.transport ExternalPorts.shiftCount directPort
  have he (i : Fin q.native.k) :
      (patches D (x,s)).τ ((labels (lift Y a) (name lab) (chart q) (x,s) i)⁻¹) =
        (D x).τ ((returned Y a lab q x i)⁻¹) := by
    rw [returned_label]
    change (D x).τ (s.symm ((s _)⁻¹)) = _
    rw [map_inv,MulEquiv.symm_apply_apply]
  simp_rw [he]
  rfl

theorem displacement_exact [Fintype X] [Fintype B] :
    ExternalPorts.displacement (patches D) (lift Y a) (name lab) S q =
      𝔼 x, directPort D Y a lab S q x := by
  rw [ExternalPorts.displacement,avg_prod]
  simp only [transport_exact,Fintype.expect_const]

theorem directPort_nn (x : X) : 0 ≤ directPort D Y a lab S q x := by
  unfold directPort
  positivity

theorem directPort_le (x : X) :
    directPort D Y a lab S q x ≤
      ∑ i, (occurrence D Y a lab S q x i : ℝ) / (D x).size := by
  rw [directPort,← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  exact Finset.sup_le fun i hi => single_le_sum (fun _ _ => Nat.zero_le _) hi

section Geometry
open Draw Draw.Plan
variable {r k p : ℕ} {O : Type} [Fact p.Prime]
    {P : Plan r k O} {S : P.Points p} (G : Geometry S) (A : Connection G)

def directAccess : ℝ := weighted G.mass fun j =>
  𝔼 z, 𝔼 x, directPort (G.patch j) (G.perm j) (A j) (G.lab j) (assignment S) (P.probe z) x

theorem directAccess_exact : (extend G A).accessError = directAccess G A := by
  unfold Geometry.accessError directAccess weighted
  refine sum_congr rfl fun j _ => ?_
  apply congrArg (fun t => G.mass j * t)
  exact expect_congr rfl (fun z _ =>
    displacement_exact (G.patch j) (G.perm j) (A j) (G.lab j) (assignment S) (P.probe z))

end Geometry
end LinearTest.Framing
