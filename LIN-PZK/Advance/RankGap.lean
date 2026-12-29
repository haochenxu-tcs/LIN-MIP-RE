import Advance.RankCost
import Advance.RankMix
import Advance.BlockGap

/-! A simultaneous projection partition and spectral gap for the doubled tuple. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  {S F B R P Q : Matrix n n ℂ} {κ α η : ℝ}


def rankRate (κ : ℝ) := (rankA κ / 16)^2

theorem rankRate_bounds (hk : 0 < κ) (hk' : κ ≤ 1) :
    0 < rankRate κ ∧ rankRate κ ≤ 1 := by
  unfold rankRate rankA
  exact ⟨by positivity,pow_le_one₀ (by positivity) (by linarith only [hk'])⟩

def RankPartition (v : J → unitaryGroup n ℂ) (κ : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (E : I → Matrix n n ℂ),
    (∀ i, Projection (E i)) ∧ (∀ i, E i ≠ 0) ∧
    (∀ i j, i ≠ j → E i * E j = 0) ∧
    (∑ i, E i) = 1 ∧
    (∀ j i, Commute (v j).val (E i)) ∧
    ∀ i X, E i * X = X → X * E i = X →
      rankRate κ * ‖X - (X.trace / (E i).trace) • E i‖^2 ≤ boundary v X

omit [Nonempty J] in
theorem rank_trim {I : Type} [Fintype I] {E : I → Matrix n n ℂ}
    {v : J → unitaryGroup n ℂ}
    (he : ∀ i, Projection (E i)) (ho : ∀ i j, i ≠ j → E i * E j = 0)
    (hs : ∑ i, E i = 1) (hc : ∀ j i, Commute (v j).val (E i))
    (hg : ∀ i X, E i * X = X → X * E i = X →
      rankRate κ * ‖X - (X.trace / (E i).trace) • E i‖^2 ≤ boundary v X) :
    RankPartition v κ := by
  classical
  let K := {i : I // E i ≠ 0}
  refine ⟨K,inferInstance,fun i => E i.val,fun i => he i.val,fun i => i.property,
    fun i j hij => ho i.val j.val (fun h => hij (Subtype.ext h)),?_,
    fun j i => hc j i.val,fun i => hg i.val⟩
  rw [← sum_subtype (univ.filter (fun i => E i ≠ 0)) (by simp) E]
  exact (sum_subset (filter_subset _ _) (fun i hi hi' => by
    by_contra h
    exact hi' (mem_filter.mpr ⟨hi,h⟩))).trans hs

theorem rank_partition [Nonempty n] {u : J → unitaryGroup n ℂ}
    (h : Improved u κ α R) (hk : 0 < κ) (hk' : κ ≤ 1) (ha : 0 ≤ α)
    (hp : 0 < η) (hr : η ≤ κ/4096) (he : 9*α ≤ Real.exp (-(η^4)⁻¹)) :
    ∃ v : J × Bool → unitaryGroup n ℂ, RankPartition v κ ∧
      defect (fun j : J × Bool => u j.1) v 1 ≤ rankCost κ * η := by
  obtain ⟨k,P,w,ξ,hP,hO,_,ht,hw,hd,hξ,hξ',hE⟩ := rank_expanding h hk hk' ha hp hr he
  have ha' : 0 < rankA κ := by unfold rankA;positivity
  obtain ⟨I,hI,E,v,hE',ho,hs,hc,hed,hg⟩ := prune_double ha' hP hO hw hξ hE
  exact ⟨v,rank_trim hE' ho hs hc hg,rank_cost_est hk hp (by linarith only [hr,hk'])
    (rank_double_defect u w) hd hξ' ht hed⟩

theorem rank_fallback (J n : Type) [Fintype J] [Nonempty J] [Fintype n] [DecidableEq n]
    (hk : 0 < κ) : ∃ v : J × Bool → unitaryGroup n ℂ, RankPartition v κ := by
  have ha : 0 < rankA κ := by unfold rankA;positivity
  obtain ⟨I,hI,E,v,hE,ho,hs,hc,_,hg⟩ := prune_double
    (w:=fun _ : J => (1 : unitaryGroup n ℂ)) (P:=fun _ : Fin 0 => 0)
    (ξ:=fun _ => 0) ha (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun _ i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  exact ⟨v,rank_trim hE ho hs hc hg⟩

end LinearTest.Internal.Improvement
