import Advance.LocalSignal
import LinearTest.DecompTransfer

/-! Total weight of all expanding components with conditional color
density at least 1/72. The bound is independent of the number of
components and uses vertex weights. -/
noncomputable section
namespace LinearTest.Expand.Stage
open Filter ExpanderMass Finset Decomp
open scoped Classical Topology BigOperators
variable {G I Ω : Type} [Fintype I] [Fintype Ω] {a : I → G} {h : ℝ} {p : ℕ}
    (s : Stage a h Ω) (f : Ω → ZMod p)

abbrev Signal := {A : s.Cell // 1/72 ≤ density {x : s.Space A | f x.val ≠ 0}}

def signalTotal := ∑ j : s.Signal f, density j.val.val

def signalWeight (j : s.Signal f) := density j.val.val / s.signalTotal f

theorem signalWeight_nonneg (j : s.Signal f) : 0 ≤ s.signalWeight f j :=
  div_nonneg (density_nonneg _) (sum_nonneg fun _ _ => density_nonneg _)

theorem signalWeight_sum (ht : 1/288 ≤ s.signalTotal f) :
    ∑ j : s.Signal f, s.signalWeight f j = 1 := by
  unfold signalWeight
  rw [← sum_div]
  exact div_self (show 0 < s.signalTotal f from lt_of_lt_of_le (by norm_num) ht).ne'

theorem signal_nonempty (ht : 1/288 ≤ s.signalTotal f) : Nonempty (s.Signal f) := by
  by_contra h
  letI : IsEmpty (s.Signal f) := not_nonempty_iff.mp h
  have hh := s.signalWeight_sum f ht
  simp at hh

theorem signal_floor [Nonempty Ω] :
    Atom.failure f ≤ 1/72 + density (missing s.K) + s.signalTotal f := by
  let M := s.K.filter (fun A : Set Ω => density {x : A | f x.val ≠ 0} < 1/72)
  have hM : M ⊆ s.K := filter_subset _ _
  have hd : density (missing M) ≤ density (missing s.K) + s.signalTotal f := by
    let D := missing M \ missing s.K
    have hu : density D ≤ s.signalTotal f := by
      apply Decomp.cover_bound univ D (fun j : s.Signal f => j.val.val)
      rintro x ⟨hm,hk⟩
      change ¬∀ A ∈ s.K, x ∉ A at hk
      push_neg at hk
      obtain ⟨A,ha,hx⟩ := hk
      have hh : 1/72 ≤ density {y : A | f y.val ≠ 0} :=
        le_of_not_gt fun he => hm A (mem_filter.mpr ⟨ha,he⟩) hx
      exact ⟨⟨⟨A,ha⟩,hh⟩,mem_univ _,hx⟩
    refine (density_union_bound (t:=missing s.K) (w:=D) ?_).trans
      (add_le_add le_rfl hu)
    intro x hx
    exact or_iff_not_imp_left.mpr fun hk => ⟨hx,hk⟩
  let F := fun x => 1 - LinearTest.Repair.ind (f x ≠ 0)
  have hn (x) : 0 ≤ F x := sub_nonneg.mpr (LinearTest.Repair.ind_mem _).2
  have hl (A : Set Ω) (ha : A ∈ M) : 1 - 1/72 ≤ mean F A := by
    haveI : Nonempty A := (s.ne A (hM ha)).to_subtype
    rw [mean]
    simp only [F,expect_sub_distrib,expect_const univ_nonempty]
    exact sub_le_sub_left ((nz_mean (fun x : A => f x.val)).trans_le
      (mem_filter.mp ha).2.le) _
  have hc := weight_bound M (fun _ hA _ hB => s.disj (hM hA) (hM hB))
    (fun A ha => s.ne A (hM ha)) F hn hl
  rw [density_compl] at hc
  simp only [F,expect_sub_distrib,expect_const univ_nonempty] at hc
  have he : (𝔼 x, LinearTest.Repair.ind (f x ≠ 0)) = Atom.failure f := by
    rw [nz_mean,density,Atom.failure]
    congr 2
    apply congrArg Finset.card
    ext x
    simp
  linarith only [hd,hc,he,density_nonneg (missing M)]

theorem signal_total [Nonempty Ω] (hm : density (missing s.K) ≤ 1/288)
    (hf : 1/48 < Atom.failure f) : 1/288 ≤ s.signalTotal f := by
  linarith only [s.signal_floor f,hm,hf]

end LinearTest.Expand.Stage
