import Recovery.MassCut
import Mathlib.Topology.Ultrafilter

/-!
# Failure of a finite cut estimate gives an internal bad cut

The boundary tolerance is selected *after* the desired mass tolerance.
In the contrapositive the size of the mass violation stays fixed, while
the boundary tends to zero along a free ultrafilter.
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Filter
open scoped Classical Topology

private theorem diagonal_select (P : ℕ → ℕ → Prop)
    (h : ∀ k m, ∃ n ≥ m, P k n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P k (φ k) := by
  choose p hp hh using h
  let φ : ℕ → ℕ := Nat.rec (p 0 0) (fun k i => p (k+1) (i+1))
  refine ⟨φ,strictMono_nat_of_lt_succ fun k => ?_,?_⟩
  · exact hp (k+1) (φ k + 1)
  · rintro (_|k)
    · exact hh 0 0
    · exact hh (k+1) (φ k + 1)

variable {F V E : ℕ → Type} [∀ n, Fintype (F n)]
    (G : ∀ n, Corners (F n) (V n) (E n)) {q : ℕ}

theorem cut_witness (hn : ¬ CutFloor G q) :
    ∃ (a : ℝ) (U : Ultrafilter ℕ) (B : ∀ n, Set (V n)), 0 < a ∧
      (U : Filter ℕ) ≤ atTop ∧
      Tendsto (fun n => (G n).edgeGap (B n)) (U : Filter ℕ) (𝓝 0) ∧
      ∀ᶠ n in (U : Filter ℕ), a <
        (G n).Bmass (B n) * (1 - q*(G n).Bmass (B n)) := by
  unfold CutFloor at hn
  simp only [eventually_atTop] at hn
  push_neg at hn
  obtain ⟨a,ha,h⟩ := hn
  let P (k n : ℕ) := ∃ B : Set (V n), (G n).edgeGap B ≤ 1/((k:ℝ)+1) ∧
    a < (G n).Bmass B * (1 - q*(G n).Bmass B)
  obtain ⟨φ,hφ,hp⟩ := diagonal_select P (fun k m => h (1/((k:ℝ)+1)) (by positivity) m)
  let c (n : ℕ) := if hh : ∃ k, φ k = n then hh.choose else (0:ℕ)
  have hc (k : ℕ) : c (φ k) = k := by
    have he : ∃ j, φ j = φ k := ⟨k,rfl⟩
    unfold c
    rw [dif_pos he]
    exact hφ.injective he.choose_spec
  let B (n : ℕ) := if hh : P (c n) n then hh.choose else ∅
  have hh (k : ℕ) : (G (φ k)).edgeGap (B (φ k)) ≤ 1/((k:ℝ)+1) ∧
      a < (G (φ k)).Bmass (B (φ k)) * (1 - q*(G (φ k)).Bmass (B (φ k))) := by
    have he : P (c (φ k)) (φ k) := by rw [hc]; exact hp k
    unfold B
    rw [dif_pos he]
    have hw := he.choose_spec
    exact ⟨hw.1.trans_eq (by rw [hc]),hw.2⟩
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  refine ⟨a,U.map φ,B,ha,?_,?_,?_⟩
  · rw [Ultrafilter.coe_map]
    exact hφ.tendsto_atTop.mono_left hu
  · rw [Ultrafilter.coe_map,tendsto_map'_iff]
    refine (squeeze_zero (fun k => (G (φ k)).edgeGap_nn (B (φ k)))
      (fun k => (hh k).1) tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hu
  · rw [Ultrafilter.coe_map,eventually_map]
    exact Eventually.of_forall fun k => (hh k).2

end LinearTest.Pruning.Corners
