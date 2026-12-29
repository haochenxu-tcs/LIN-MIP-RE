import LinearTest.Hamming
import LinearTest.AtomFamily

/-! Commutation estimates uniform in the moving offset. -/
noncomputable section
namespace LinearTest.Framing
open Filter Equiv Hamming Words
open scoped Topology
variable {X I : Type} [Fintype X]

def gap (u v : Perm X) := d (u*v) (v*u)

theorem gap_reverse (u v : Perm X) : gap u v = gap v u := invariant.symm _ _

private theorem single_defect (u v : Perm X) :
    defect (fun _ : Unit => v) u = gap u v := by simp [defect,gap]

theorem gap_inv (u v : Perm X) : gap u⁻¹ v = gap u v := by
  simpa only [single_defect] using defect_inv (fun _ : Unit => v) u

theorem gap_mul (u v z : Perm X) : gap (u*v) z ≤ gap u z + gap v z := by
  simpa only [single_defect] using defect_mul (fun _ : Unit => z) u v

theorem gap_conj (u v z : Perm X) : gap u (v * z * v⁻¹)⁻¹ ≤ gap z u + 2 * gap v u := by
  rw [gap_reverse,gap_inv]
  have h := gap_mul (v*z) v⁻¹ u
  rw [gap_inv] at h
  linarith [gap_mul v z u]

theorem gap_one (u : Perm X) : gap 1 u = 0 := by simp [gap,invariant.self]

theorem gap_nonneg (u v : Perm X) : 0 ≤ gap u v := by
  unfold gap d ExpanderMass.density
  positivity

variable {Y J : ℕ → Type} [∀ i, Fintype (Y i)] {l : Filter ℕ}
    (T : ∀ i, I → Perm (Y i)) (R : ∀ i, J i → Perm (Y i))

/-- Only the finite word must remain fixed. The whole family of external
labels may grow with i, and the estimate is simultaneous in those labels. -/
theorem gap_word (h : ∀ a, ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧
    ∀ i s, gap (R i s) (T i a) ≤ b i) (w : List (I × Bool)) :
    ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ i s,
      gap (R i s) (word (Atom.orient (T i)) w) ≤ b i := by
  induction w with
  | nil => exact ⟨fun _ => 0,tendsto_const_nhds,fun i s => by
      rw [word,gap_reverse,gap_one]⟩
  | cons a w ih =>
    obtain ⟨b,hb,hb'⟩ := h a.1
    obtain ⟨c,hc,hc'⟩ := ih
    refine ⟨fun i => b i + c i,by simpa using hb.add hc,fun i s => ?_⟩
    rw [word,gap_reverse]
    refine (gap_mul ..).trans (add_le_add ?_ ?_)
    · unfold Atom.orient
      split <;> try rw [gap_inv]
      all_goals rw [gap_reverse]; exact hb' i s
    · rw [gap_reverse]
      exact hc' i s

end LinearTest.Framing
