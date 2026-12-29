import LinearTest.RepairStar
import LinearTest.StarAgreement

/-!
# Mixed star distance by a four-step walk

Starting from a nonzero chamber of a codeword, sample a uniform row
neighbor, then a line neighbor, another row neighbor, and another
line neighbor. Each step loses at most 1/p of the nonzero mass.
Conditional on a fixed nonzero first line increment, the final point
is exactly uniform. The exceptional increment costs another 1/p.
This replaces the polynomial degree estimate in P Lemma 4.1.
-/
noncomputable section
namespace LinearTest.Star
open Finset Repair
open scoped BigOperators Classical
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
variable {X Y : W V p → ZMod p}

def rowLoss (X Q : W V p → ZMod p) (x : W V p) := ind (∃ a, X (row a x) ≠ Q (row a x))
def lineLoss (Y Q : W V p → ZMod p) (x : W V p) := ind (∃ b, Y (line b x) ≠ Q (line b x))

theorem panel_agreement (hp : 12 < p) (hX : Row X) (hY : Line Y)
    (ht : cost (X-Y) < 1 / 10^12) :
    ∃ Q, Row Q ∧ Line Q ∧
      ((𝔼 x, rowLoss X Q x) + (𝔼 x, lineLoss Y Q x))/2 ≤ 150000000001 * cost (X-Y) := by
  obtain ⟨Q,hr,hl,h1,h2⟩ := agreement hp hX hY ht
  refine ⟨Q,hr,hl,?_⟩
  unfold rowLoss lineLoss
  linarith only [h1,h2,row_panel hX hr,line_panel hY hl]

def jump (a : V) (x : W V p) : W V p := (a,x.2)

omit [Module (ZMod p) V] in
theorem survives_row (hr : Row X) (x : W V p) :
    nz (X x) - 1/(p:ℝ) ≤ 𝔼 a, nz (X (jump a x)) := by
  have he : (𝔼 a, nz (X (row a x))) = 𝔼 a, nz (X (jump a x)) :=
    Fintype.expect_equiv (Equiv.addLeft x.1) _ _ fun _ => rfl
  rw [← he]
  by_cases hn : X x = 0
  · rw [hn,nz,if_pos rfl]
    exact (sub_nonpos.mpr (by positivity)).trans
      (expect_nonneg fun _ _ => by rw [nz_ind];exact (ind_mem _).1)
  rw [nz,if_neg hn]
  exact affine_distance (fun a => X (row a x)) (row_affine hr x) ⟨0,by simpa [row] using hn⟩

omit [Fintype V] in
theorem survives_line (hl : Line X) (x : W V p) :
    nz (X x) - 1/(p:ℝ) ≤ 𝔼 b, nz (X (line b x)) := by
  by_cases hn : X x = 0
  · rw [hn,nz,if_pos rfl]
    exact (sub_nonpos.mpr (by positivity)).trans
      (expect_nonneg fun _ _ => by rw [nz_ind];exact (ind_mem _).1)
  rw [nz,if_neg hn]
  exact affine_distance (fun b => X (line b x)) (line_affine hl x) ⟨0,by simpa [line] using hn⟩

def endpoint (x : W V p) (a : V) (b : ZMod p) (c : V) (d : ZMod p) :=
  line d (jump c (line b (jump a x)))

theorem survives_four (hr : Row X) (hl : Line X) (x : W V p) :
    nz (X x) - 4/(p:ℝ) ≤ 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, nz (X (endpoint x a b c d)) := by
  have h1 := survives_row hr x
  have h2 := expect_le_expect (s:=univ) fun a _ => survives_line hl (jump a x)
  have h3 := expect_le_expect (s:=univ) fun a _ =>
    expect_le_expect (s:=univ) fun b _ => survives_row hr (line b (jump a x))
  have h4 := expect_le_expect (s:=univ) fun a _ =>
    expect_le_expect (s:=univ) fun b _ =>
      expect_le_expect (s:=univ) fun c _ => survives_line hl (jump c (line b (jump a x)))
  simp only [expect_sub_distrib,Fintype.expect_const] at h2 h3 h4
  unfold endpoint
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 ⊢
  linarith only [h1,h2,h3,h4]

theorem uniform_given (X : W V p → ZMod p) (x : W V p) {b : ZMod p} (hb : b ≠ 0) :
    (𝔼 a, 𝔼 c, 𝔼 d, nz (X (endpoint x a b c d))) = cost X := by
  have h1 (c : V) (d : ZMod p) :
      (𝔼 a, nz (X (endpoint x a b c d))) = 𝔼 z, nz (X (c,x.2.1+b+d,z)) := by
    let φ := fun a : V => x.2.2 + b • a + d • c
    have hh : Function.Bijective φ := by
      refine Function.bijective_iff_has_inverse.mpr ⟨fun z => b⁻¹ • (z - d • c - x.2.2),?_,?_⟩
      · intro a
        simp [φ,inv_smul_smul₀ hb]
      · intro z
        simp [φ,smul_inv_smul₀ hb]
    exact Fintype.expect_bijective φ hh _ _ fun _ => rfl
  have h2 (c : V) : (𝔼 a, 𝔼 d, nz (X (endpoint x a b c d))) =
      𝔼 y, 𝔼 z, nz (X (c,y,z)) := by
    rw [expect_comm]
    simp only [h1]
    exact Fintype.expect_equiv (Equiv.addLeft (x.2.1+b)) _ _ fun _ => rfl
  rw [expect_comm]
  simp only [h2,cost,W,← expect_product',univ_product_univ]

theorem star_distance (hr : Row X) (hl : Line X) (hn : X ≠ 0) :
    1 - 5/(p:ℝ) ≤ cost X := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  have hs := survives_four hr hl x
  change X x ≠ 0 at hx
  rw [nz,if_neg hx,expect_comm] at hs
  have hh (b : ZMod p) : (𝔼 a, 𝔼 c, 𝔼 d, nz (X (endpoint x a b c d))) ≤
      cost X + (if b = 0 then (1:ℝ) else 0) := by
    split
    · have hc : 0 ≤ cost X := expect_nonneg fun _ _ => by rw [nz_ind];exact (ind_mem _).1
      apply le_trans _ (le_add_of_nonneg_left hc)
      exact expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ =>
        expect_le univ_nonempty fun _ _ => by rw [nz_ind];exact (ind_mem _).2
    · rename_i hb
      exact (uniform_given X x hb).le.trans (le_add_of_nonneg_right le_rfl)
  have he := hs.trans (expect_le_expect fun b _ => hh b)
  have hz : (𝔼 b : ZMod p, if b = 0 then (1:ℝ) else 0) = 1/(p:ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [ZMod.card]
  rw [expect_add_distrib,Fintype.expect_const,hz] at he
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

end LinearTest.Star
