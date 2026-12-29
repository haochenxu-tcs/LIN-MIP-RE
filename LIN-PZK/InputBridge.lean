import InputRecovery
import InputTransducer
import ResampleGame
import OnNames

/-!
## The implications of §§9–10 for the decoded arithmetic predicates

No uniform gap, RE reduction, simulator, support enumeration of the
transformed games or access to a minimizing strategy is a premise.
The hypotheses on the original games are stated explicitly below.
-/
noncomputable section
namespace PZK.Input
open Transducer LinearTest.Game LinearTest.Reduction Nat.Partrec Filter
open scoped Topology

variable (G : Instance → LCS)

def family (c : Code) : Family := fun x => ResampleGame.game (G (instanceOfCode c x))

/-- Obligations of the word-test construction and recovery proof.
The same game family has to work for arbitrary programs. The error in
the last field is required to tend to zero on a subsequence. -/
structure GameConstruction : Prop where
  width : ∀ w, ArityFour (G w)
  sparse : ∃ K : ℝ, 0 < K ∧ ∀ w, (supp (G w) : ℝ) ≤ K * Address.count w.m
  uniform : ∀ c, Uniform (family G c)
  realize : ∀ w, ∃ N : ℕ, 0 < N ∧ ∀ (M : ℕ) [NeZero M] (a : Tables w.L M),
    1024 ∣ M → N ∣ M → a.Exact w.E → attained (G w)
  extract : ∃ J K : ℕ, ∀ (w : ℕ → Instance) (T : ∀ i, Strategy (G (w i))),
    Tendsto (fun i => 1 - score (T i)) atTop (𝓝 0) →
      ∃ (f : ℕ → ℕ) (err : ℕ → ℝ), StrictMono f ∧ Tendsto err atTop (𝓝 0) ∧
        ∀ᶠ i in atTop, realizable (w (f i)) J K (err i)

namespace GameConstruction
variable {G} (h : GameConstruction G)
include h

theorem yes (w : Instance) (hw : Halt w.E) : attained (G w) := by
  obtain ⟨N,hn,hr⟩ := h.realize w
  obtain ⟨M,_,a,hgrid,hdiv,ha⟩ := complete w hw N hn
  exact hr M a hgrid hdiv ha

theorem gap : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ w, ¬Halt w.E → value (G w) ≤ s := by
  apply (uniform_gap_iff G (fun w => Halt w.E)).mpr
  rintro ⟨w,T,hn,ht⟩
  obtain ⟨_,_,he⟩ := h.extract
  obtain ⟨f,err,_,hl,hm⟩ := he w T ht
  obtain ⟨i,hi⟩ := (eventual hl hm).exists
  exact hn (f i) hi

theorem short (c : Code) : ShortTape (family G c) := by
  obtain ⟨K,hK,hb⟩ := h.sparse
  obtain ⟨C,hC,hc⟩ := count_code c
  refine ⟨Real.logb 2 (K*C) + 2, fun x hx => ?_⟩
  let w := instanceOfCode c x
  have hu : (supp (G w) : ℝ) ≤ K*C*scale x.length := by
    rw [mul_assoc]
    exact (hb w).trans (mul_le_mul_of_nonneg_left (hc x hx) hK.le)
  have hm := clog_bound hx (supp_pos (G w)) (mul_pos hK hC) hu
  change ((ResampleGame.game (G w)).tape : ℝ) ≤ _
  rw [ResampleGame.game_tape,Nat.cast_add,Nat.cast_one]
  unfold supp at hm
  linarith only [hm]

theorem lower : ShortTapeLower := by
  obtain ⟨s,hs,ht,hn⟩ := h.gap
  obtain ⟨hp,hu⟩ := PZK.threshold hs ht (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨_,hp,hu,fun A hA => ?_⟩
  obtain ⟨c,hc⟩ := exists_code (A := A) hA
  refine ⟨family G c,h.uniform c,fun x => h.width _,h.short c,fun x hx => ?_,fun x hx => ?_⟩
  · exact ResampleGame.perfect _ (h.yes _ ((hc x).mp hx))
  · exact transformed_sound (by norm_num : (1:ℝ) ≤ 2) (ResampleGame.sound _)
      (hn _ (mt (hc x).mpr hx))

theorem conclusion : Theorem10_1 := theorem_10_1_of_short_tape h.lower

theorem public : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ PZKLog s = RE ∧
    ∀ A ∈ RE, OnNames s A ∧ Precise s A := public_result h.lower

end GameConstruction
end PZK.Input
