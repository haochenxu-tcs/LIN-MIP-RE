import LinearTest.SmoothLevi
import LinearTest.SmoothBlocks
/-! # P K.5 for the chart group and the split stabilizers

Direct proof from property (T) of the diagonal factor. Each elementary
shear, with arbitrary parameter, acts on a fixed coordinate. The resulting
differences give every row and every permitted column in boundedly many
steps. Their commutators give the central translations.
-/
noncomputable section
namespace LinearTest.Levi
open Chart ChartsRecovery Matrix Finset
open scoped Matrix
variable {d r s : ℕ}

theorem generate_chart (hd : 2 ≤ d) (S : Subgroup (ℕ → Block d r))
    (hl : ∀ l : ℕ → SL d, (fun n => diag r (l n)) ∈ S)
    (hr : ∀ i : Fin d, (fun _ => row r (axis i)) ∈ S)
    (b : Fin r → Fin r → ℤ)
    (hc : ∀ (i : Fin d) (j : Fin r), (fun _ => col (slot i (b j))) ∈ S)
    (g : ℕ → Block d r)
    (hB : ∀ n i, ∑ j, (g n).B i j • b j = (g n).B i)
    (hZ : ∀ n, ∑ j, (g n).Z j • b j = (g n).Z) :
    g ∈ S := by
  letI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hallR (x : ℕ → Fin d → ℤ) : (fun n => row r (x n)) ∈ S := by
    have hm (j : Fin d) : (fun n => row r (x n j • axis j)) ∈ S := by
      obtain ⟨i,hij⟩ := exists_ne j
      exact difference S (hr i) (hl (fun n => shear hij (x n j)))
        (fun n => shear_row r hij (x n j))
    simpa only [axis_expand] using sum_mem S (row r) rfl (row_add r) univ
      (fun n i => x n i • axis i) hm
  have hallC (i : Fin d) (z : ℕ → Fin r → ℤ) (hz : ∀ n, ∑ j, z n j • b j = z n) :
      (fun n => col (slot i (z n))) ∈ S := by
    obtain ⟨j,hji⟩ := exists_ne i
    have hm (k : Fin r) : (fun n => col (slot i (z n k • b k))) ∈ S := by
      exact difference' S (hl (fun n => shear hji.symm (z n k))) (hc j k)
        (fun n => shear_col hji.symm (z n k) (b k))
    have hzero : col (slot i (0 : Fin r → ℤ)) = 1 := by
      have hs : slot i (0 : Fin r → ℤ) = 0 := by ext a b; simp [slot]
      rw [hs]
      rfl
    simpa only [hz] using sum_mem S (fun z => col (slot i z)) hzero
      (fun z t => by simp only [slot_add,col_add]) univ (fun n k => z n k • b k) hm
  have hbc : (fun n => col (g n).B) ∈ S := by
    simpa only [slot_build] using sum_mem S col rfl col_add univ
      (fun n i => slot i ((g n).B i)) (fun i => hallC i _ (fun n => hB n i))
  let i : Fin d := ⟨0,by omega⟩
  have hzc : (fun n => translation d (g n).Z) ∈ S :=
    difference S (hr i) (hallC i _ hZ) (fun n => make_center i (g n).Z)
  have hg : g = (fun n => col (g n).B) * (fun n => diag r (g n).S) *
      (fun n => row r (g n).A) * (fun n => translation d (g n).Z) :=
    funext fun n => factor (g n)
  rw [hg]
  exact S.mul_mem (S.mul_mem (S.mul_mem hbc (hl _)) (hallR _)) hzc

/-- The chart block group K, from the diagonal SL group only. -/
theorem chart (hd : 2 ≤ d) (h : RelativeT.Property (SL d) ⊤) (r : ℕ) :
    RelativeT.Property (Block d r) ⊤ := by
  apply criterion (MonoidHom.id _) (fun _ _ e => e) (diag r) h
  intro S hf hl g
  exact generate_chart hd S hl (fun i => hf _) axis (fun _ _ => hf _) g
    (fun _ _ => axis_expand _) (fun _ => axis_expand _)

theorem projected (v : Matrix (Fin r) (Fin s) ℤ) (w : Matrix (Fin s) (Fin r) ℤ)
    (z : Fin r → ℤ) (hz : z ᵥ* v = 0) :
    ∑ j, z j • kernelProj v w (axis j) = z := by
  have he := congrArg (kernelProj v w) (axis_expand z)
  rw [map_sum] at he
  simp only [map_zsmul] at he
  rw [he]
  change z - (z ᵥ* v) ᵥ* w = z
  simp [hz]

/-- The stabilizer K_v with split columns, from the diagonal SL group only. -/
theorem chart_stabilizer (hd : 2 ≤ d) (h : RelativeT.Property (SL d) ⊤)
    (v : Matrix (Fin r) (Fin s) ℤ) (w : Matrix (Fin s) (Fin r) ℤ) (hw : w * v = 1) :
    RelativeT.Property (stabilizer d v) ⊤ := by
  let ρ := (diag r).codRestrict (stabilizer d v) (diag_stable v)
  apply criterion (stabilizer d v).subtype Subtype.val_injective ρ h
  intro S hf hl g
  refine generate_chart hd S hl (fun i => hf ⟨_,row_stable v (axis i)⟩)
    (fun j => kernelProj v w (axis j))
    (fun i j => hf ⟨_,slot_stable v i (kernelProj_mem v w hw (axis j))⟩)
    (fun n => (g n).val) ?_ ?_
  · intro n i
    exact projected v w _ (((mem_stabilizer v _).mp (g n).property).2 i)
  · intro n
    exact projected v w _ (((mem_stabilizer v _).mp (g n).property).1)

end LinearTest.Levi
