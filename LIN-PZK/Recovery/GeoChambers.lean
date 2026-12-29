import Recovery.GeoCover

/-! # The actual selected triangles in the original flag set

The incidence map identifies the six flags of each selected triangle
with precisely the orbit in the original system. All distances below
are normalized over the retained set. We prove the conversions to and
from the original measure used in the pruning estimates. -/
noncomputable section
namespace LinearTest.Repair
open Finset Star Flags Flags.Chart Selection Pruning Filter
open scoped BigOperators Classical Topology
variable {p m M : ℕ} [Fact p.Prime] {δ η : ℝ} {A : Source p}

def Source.orbit (A : Source p) (x : A.F) : Finset A.F :=
  {x,A.H.flip x,A.H.swap x,A.H.flip (A.H.swap x),A.H.swap (A.H.flip x),
    A.H.flip (A.H.swap (A.H.flip x))}

namespace Cover
variable (D : Cover A M δ η) (q : ℕ)

def Realizes : Prop :=
  ∀ i (j : (D.chosen q i).F),
    ¬ A.H.erased ((D.S.keep q).flag ⟨i,j⟩) ∧
    (D.S.keep q).flag ⟨i,(D.chosen q i).G.flip j⟩ = A.H.flip ((D.S.keep q).flag ⟨i,j⟩) ∧
    (univ.filter fun k => (D.chosen q i).G.tri k = (D.chosen q i).G.tri j).image
      (fun k => (D.S.keep q).flag ⟨i,k⟩) = A.orbit ((D.S.keep q).flag ⟨i,j⟩)

abbrev Triangles := Σ i, (D.chosen q i).T
abbrev Positions := Σ i, (D.chosen q i).F

def relativeWeight (f : D.Word q) :=
  𝔼 t : D.Triangles q, ind (f t.1 t.2 ≠ 0)

def relativeError (X : A.Input) (f : D.Word q) :=
  𝔼 j : D.Positions q, ind (A.value X ((D.S.keep q).flag j) ≠
    f j.1 ((D.chosen q j.1).G.tri j.2))

theorem weighted_triangles (f : ∀ i, (D.chosen q i).T → ℝ) :
    (∑ i, fraction A (D.chosen q) i * 𝔼 t, f i t) =
    (6 * ∑ t : D.Triangles q, f t.1 t.2) / Fintype.card A.F := by
  rw [Fintype.sum_sigma,mul_sum,sum_div]
  apply sum_congr rfl
  intro i _
  rw [← (D.chosen q i).G.triangle_sum (D.chosen q i).six (f i),
    ← (D.chosen q i).G.triangle_mean (D.chosen q i).six (f i)]
  simp only [fraction,div_mul_eq_mul_div,Fintype.card_mul_expect]

theorem density_triangles :
    D.density q = 6 * (Fintype.card (D.Triangles q) : ℝ) / Fintype.card A.F := by
  rw [density,← show (∑ _t : D.Triangles q, (1:ℝ)) =
    (Fintype.card (D.Triangles q) : ℝ) from by simp,← D.weighted_triangles q (fun _ _ => 1)]
  apply sum_congr rfl
  intro i _
  let C := D.chosen q i
  letI : Nonempty C.T := ⟨C.G.tri (Classical.choice C.nonemp)⟩
  rw [expect_const univ_nonempty,mul_one]

theorem density_positions :
    D.density q = (Fintype.card (D.Positions q) : ℝ) / Fintype.card A.F := by
  rw [density,← show (∑ _j : D.Positions q, (1:ℝ)) =
    (Fintype.card (D.Positions q) : ℝ) from by simp,
    ← Selection.sampling (A:=A) (C:=D.chosen q) (fun _ _ => 1)]
  simp only [expect_const univ_nonempty,mul_one]

theorem density_le_one : D.density q ≤ 1 := by
  rw [D.density_positions,div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card A.F),one_mul]
  exact_mod_cast Fintype.card_le_of_injective _ (D.S.keep q).flag.injective

theorem weight_eq (f : D.Word q) :
    D.weight q f = D.density q * D.relativeWeight q f := by
  unfold weight mass relativeWeight
  rw [D.weighted_triangles q (fun i t => ind (f i t ≠ 0)),D.density_triangles,
    div_mul_eq_mul_div,mul_assoc,Fintype.card_mul_expect]

theorem distance_retained (hp : Sufficient m p δ η) (hq : 0 < q)
    (f : D.Word q) (hf : f ∈ D.code q) (hn : f ≠ 0) :
    lower (1/Real.sqrt p) η / (2*(q:ℝ)) ≤ D.relativeWeight q f := by
  have hw := D.distance hp hq f hf hn
  rw [D.weight_eq] at hw
  exact hw.trans (mul_le_of_le_one_left (expect_nonneg fun _ _ => (ind_mem _).1)
    (D.density_le_one q))

theorem discrepancy_product (X : A.Input) (f : D.Word q) :
    D.discrepancy q X f = D.density q * D.relativeError q X f := by
  unfold discrepancy relativeError
  rw [D.density_positions,div_mul_eq_mul_div,Fintype.card_mul_expect]

theorem error_limit {A : ℕ → Source p} (D : ∀ n, Cover (A n) M δ η)
    (hd : Tendsto (fun n => (D n).density q) atTop (𝓝 1))
    (X : ∀ n, (A n).Input) (f : ∀ n, (D n).Word q)
    (he : Tendsto (fun n => (D n).discrepancy q (X n) (f n)) atTop (𝓝 0)) :
    Tendsto (fun n => (D n).relativeError q (X n) (f n)) atTop (𝓝 0) := by
  have h := he.div hd one_ne_zero
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [hd.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
  exact ((congrArg (· / (D n).density q) ((D n).discrepancy_product q (X n) (f n))).trans
    (mul_div_cancel_left₀ _ (ne_of_gt hn)))

end Cover

namespace Source.Assembly
variable {L : Type} [Group L] [MulAction L A.F] [MulAction L A.V] [MulAction L A.E]
    (G : A.Assembly m) (h : A.Transports L) (B : Set A.V) {R : Set A.E} (hs : A.H.Symm R)
    [Fintype A.E] (ht : A.H.Stable δ η B R)

theorem realizes (q : ℕ) : (G.cover h B hs ht).Realizes q := by
  intro i j
  refine ⟨fun he => j.property.1 (.inl he),rfl,?_⟩
  apply Eq.trans _ (Deck.fiber i.val j)
  apply congrArg (Finset.image (Subtype.val : (G.deck h B hs).Positions i.val → A.F))
  exact Finset.filter_congr_decidable univ (fun k => Deck.tri i.val k = Deck.tri i.val j)
    (fun _ => Classical.propDecidable _)

end Source.Assembly
end LinearTest.Repair
