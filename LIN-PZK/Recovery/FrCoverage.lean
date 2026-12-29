import Recovery.FrAmbient
import Recovery.FrFamily

/-! A commuting square can be tested on the original points before
choosing a rank. The bound uses the mixture of the point laws. -/
noncomputable section
namespace LinearTest.Framing
open Finset Filter Equiv BitGame BitGame.ExternalPorts ChartsRecovery Draw Draw.Plan Character
open scoped BigOperators Classical Topology
variable {r k p : ℕ} {O : Type} [Fact p.Prime]
    {P : Plan r k O} {S : P.Points p} (G : Geometry S)

def onLinks (U V : Perm (Atom.Pt S.dim)) := weighted G.mass fun j =>
  𝔼 x, (ham ((U * V) ∘ (G.patch j x).link) ((V * U) ∘ (G.patch j x).link) : ℝ) /
    (G.patch j x).size

theorem onLinks_le {C : ℝ} (hc : MixtureCoverage G.mass G.patch C)
    (U V : Perm (Atom.Pt S.dim)) : onLinks G U V ≤ C * gap U V := by
  let F : Atom.Pt S.dim → ZMod p := fun a => if (U * V) a = (V * U) a then 0 else 1
  have h (x : Atom.Pt S.dim) : F x ≠ 0 ↔ (U * V) x ≠ (V * U) x := by
    unfold F
    split <;> simp_all only [ne_eq,not_true_eq_false,one_ne_zero,not_false_eq_true]
  have he : Atom.failure F = gap U V := by
    unfold Atom.failure gap Hamming.d ExpanderMass.density ExpanderMass.points
    apply congrArg (fun s : Finset (Atom.Pt S.dim) => (s.card : ℝ) / Fintype.card (Atom.Pt S.dim))
    ext x
    simp only [mem_filter,h,Set.mem_setOf_eq]
  have hj (j : G.I) (x : G.X j) :
      ham (F ∘ (G.patch j x).link) 0 =
        ham ((U * V) ∘ (G.patch j x).link) ((V * U) ∘ (G.patch j x).link) := by
    unfold ham
    congr 1
    ext z
    simp only [mem_filter,Function.comp_apply,Pi.zero_apply,h]
  simpa only [he,hj] using mixture_bound G.mass G.patch hc F

theorem onLinks_nn (hn : ∀ j, 0 ≤ G.mass j)
    (U V : Perm (Atom.Pt S.dim)) : 0 ≤ onLinks G U V :=
  sum_nonneg fun j _ => mul_nonneg (hn j) (expect_nonneg fun _ _ => by positivity)

def ambient (V : O → Shape r) : ℝ :=
  𝔼 z : P.target.Ω, ∑ i : Fin (P.target.ar z), ∑ t : Ground r,
    onLinks G (Framing.motion S (guardWord (V (P.target.ty (P.target.name z i))) t))
      (atSite S (P.target.name z i))

theorem ambient_le {C b : ℝ} (hc : MixtureCoverage G.mass G.patch C) (hn : 0 ≤ C)
    (V : O → Shape r) (h : ∀ j : P.J × Residue P.m, ∀ t,
      gap (Framing.motion S (guardWord (V (P.ty j)) t)) (atSite S j) ≤ b) :
    ambient G V ≤ k * (Fintype.card (Ground r) * (C * b)) := by
  have hi (z : P.target.Ω) :
      (∑ _ : Fin (P.target.ar z), ∑ _ : Ground r, C * b) =
        k * (Fintype.card (Ground r) * (C * b)) := by
    simp [Plan.target]
  have hb : ambient G V ≤ 𝔼 z : P.target.Ω, ∑ _ : Fin (P.target.ar z), ∑ _ : Ground r, C * b :=
    expect_le_expect fun z _ => sum_le_sum fun i _ => sum_le_sum fun t _ =>
      (onLinks_le G hc _ _).trans (mul_le_mul_of_nonneg_left (h (P.target.name z i) t) hn)
  letI : Nonempty P.target.Ω := ⟨(fun _ => false,(fun _ => false, fun _ => false))⟩
  simpa only [hi,Fintype.expect_const] using hb

theorem ambient_nn (hn : ∀ j, 0 ≤ G.mass j) (V : O → Shape r) : 0 ≤ ambient G V :=
  expect_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => onLinks_nn G hn _ _

end LinearTest.Framing
