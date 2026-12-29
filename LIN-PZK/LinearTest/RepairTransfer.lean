import LinearTest.RepairExtend

/-! # Punctured local agreement and punctured vertex distance. -/
noncomputable section
namespace LinearTest.Repair.Flags.Chart
open Finset Star
open scoped BigOperators Classical
variable {F V E T : Type} [Fintype F] {G : Flags F V E T}
variable {v : V} {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U]
  [Module (ZMod p) U] [Fintype U] (C : G.Chart v p U)
variable {L : V → Submodule (ZMod p) (T → ZMod p)} {P : E → Submodule (ZMod p) (T → ZMod p)}

def tol : ℝ := 1/10^15

def Dense := 1 - tol ≤ 𝔼 x, C.m x

theorem dense_pos (hd : C.Dense) : 0 < 𝔼 x, C.m x :=
  lt_of_lt_of_le (by norm_num [tol]) hd

theorem mass_one (f : W U p → ℝ) : (𝔼 x, C.m x) * G.avg v (fun i => f (C.θ i)) =
    𝔼 x, C.m x * f x := by
  have h := C.mass f f
  simp only [ite_self,mul_add,expect_add_distrib] at h
  linarith only [h]

theorem to_full (f : W U p → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 x, f x) ≤ G.avg v (fun i => f (C.θ i)) + (1 - 𝔼 x, C.m x) := by
  have h (x) : f x ≤ C.m x * f x + (1-C.m x) := by
    rcases C.mask x with h|h
    · simpa only [h,zero_mul,zero_add,sub_zero] using (hf x).2
    · simp [h]
  have hm : (𝔼 x, C.m x) ≤ 1 := expect_le univ_nonempty fun x _ =>
    by rcases C.mask x with h|h <;> simp [h]
  have hh := expect_le_expect (s:=univ) fun x _ => h x
  rw [expect_add_distrib,expect_sub_distrib,Fintype.expect_const,← C.mass_one] at hh
  exact hh.trans (add_le_add (mul_le_of_le_one_left (expect_nonneg fun _ _ => (hf _).1) hm) le_rfl)

theorem from_full (hd : C.Dense) (f g : W U p → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    G.avg v (fun i => if G.side i = 1 then f (C.θ i) else g (C.θ i)) ≤
      (𝔼 x, f x) + (𝔼 x, g x) := by
  have hh : (𝔼 x, C.m x * (f x + g x)) ≤ 𝔼 x, (f x + g x) := by
    apply expect_le_expect
    intro x _
    exact mul_le_of_le_one_left (add_nonneg (hf x) (hg x))
      (by rcases C.mask x with h|h <;> simp [h])
  rw [expect_add_distrib] at hh
  have hm : 1/2 ≤ 𝔼 x, C.m x := le_trans (by norm_num [tol]) (show 1 - tol ≤ _ from hd)
  apply le_of_mul_le_mul_left _ (C.dense_pos hd)
  rw [C.mass]
  linarith only [hh,mul_le_mul_of_nonneg_right hm (add_nonneg
    (expect_nonneg (s:=univ) fun x _ => hf x) (expect_nonneg (s:=univ) fun x _ => hg x))]

theorem vertex_distance (hp : 12 < p) (hd : C.Dense) (hl : C.VertexModel L)
    (a : T → ZMod p) (ha : a ∈ L v) (hn : ∃ i ∈ G.star v, a (G.tri i) ≠ 0) :
    1/2 ≤ G.avg v (fun i => ind (a (G.tri i) ≠ 0)) := by
  obtain ⟨Q,hQ,hQ',he⟩ := (hl a).mp ha
  obtain ⟨i,hi,hn⟩ := hn
  have hne : Q ≠ 0 := fun hh => hn (by rw [← he _ hi,hh];rfl)
  have hlb := star_distance hQ hQ' hne
  have hh := C.to_full (fun x => nz (Q x)) (fun x => by simp only [nz_ind];exact ind_mem _)
  have he' : G.avg v (fun i => nz (Q (C.θ i))) = G.avg v (fun i => ind (a (G.tri i) ≠ 0)) := by
    apply expect_congr rfl
    intro j hj
    rw [nz_ind,he _ hj]
  rw [he'] at hh
  have hp' : (12:ℝ) < p := by exact_mod_cast hp
  have hpp : 5/(p:ℝ) ≤ 5/12 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp'.le
  unfold cost at hlb
  unfold Dense tol at hd
  linarith only [hlb,hd,hh,hpp]

theorem local_agreement (hp : 12 < p) (hd : C.Dense) (hl : C.VertexModel L)
    (he : C.PanelModel P) (Z : F → ZMod p) (hz : G.supplied P v Z)
    (ht : G.avg v (fun i => ind (Z i ≠ Z (G.flip i))) < tol) :
    ∃ a ∈ L v, G.avg v (G.panelLoss Z a) < 1/16 := by
  obtain ⟨X,Y,hX,hY,hxy⟩ := C.fill he hz
  have hc : cost (X-Y) < 2*tol := by
    have hh := C.to_full (fun x => nz ((X-Y) x)) (fun x => by simp only [nz_ind];exact ind_mem _)
    have hm : G.avg v (fun i => nz ((X-Y) (C.θ i))) =
        G.avg v (fun i => ind (Z i ≠ Z (G.flip i))) := by
      apply expect_congr rfl
      intro i hi
      have hi' : G.flip i ∈ G.star v := by simpa only [G.mem_star,G.base_flip] using hi
      simp only [Pi.sub_apply,nz_ind,sub_ne_zero]
      rw [← hxy i hi,← hxy (G.flip i) hi',C.flip i hi,G.side_flip]
      by_cases hs : G.side i = 1
      · norm_num [hs]
      · have hs' : -G.side i = 1 := by
          rcases sq_eq_one_iff.mp (G.side_sq i) with h|h
          · exact (hs h).elim
          · simp [h]
        rw [if_neg hs,if_pos hs',ne_comm]
    rw [hm] at hh
    unfold Dense at hd
    unfold cost
    linarith only [ht,hd,hh]
  obtain ⟨Q,hr,hq,hb⟩ := panel_agreement hp hX hY (hc.trans (by norm_num [tol]))
  obtain ⟨a,ha,ha'⟩ : ∃ a ∈ L v, ∀ i ∈ G.star v, Q (C.θ i) = a (G.tri i) := by
    let A := fun i => Q (C.θ i)
    have ht' : ∀ i ∈ G.star v, ∀ j ∈ G.star v, G.tri i = G.tri j → A i = A j := by
      intro i hi j hj hij
      exact congrArg Q (C.unique i hi j hj hij)
    have hg (t : T) : ∃ y, ∀ i ∈ G.star v, G.tri i = t → A i = y := by
      by_cases h : ∃ i ∈ G.star v, G.tri i = t
      · obtain ⟨i,hi,rfl⟩ := h
        exact ⟨A i,fun j hj hji => ht' j hj i hi hji⟩
      · exact ⟨0,fun i hi hit => (h ⟨i,hi,hit⟩).elim⟩
    choose a ha using hg
    have haa : ∀ i ∈ G.star v, Q (C.θ i) = a (G.tri i) := fun i hi => ha _ i hi rfl
    exact ⟨a,(hl a).mpr ⟨Q,hr,hq,haa⟩,haa⟩
  refine ⟨a,ha,?_⟩
  have hh := C.from_full hd (rowLoss X Q) (lineLoss Y Q)
    (fun _ => (ind_mem _).1) (fun _ => (ind_mem _).1)
  apply lt_of_le_of_lt _ (hh.trans_lt (by unfold tol at hc;linarith only [hc,hb]))
  apply expect_le_expect
  intro i hi
  split
  · rename_i hs
    apply ind_mono
    rintro ⟨j,hj,h⟩
    have hj' := G.mem_star.mpr ((G.edge_base hj).trans (G.mem_star.mp hi))
    obtain ⟨b,hb'⟩ := C.edge_row hi hs hj
    refine ⟨b,?_⟩
    rw [hb',ha' j hj']
    rw [← hxy _ hj',if_pos ((G.side_edge hj).trans hs)] at h
 
    exact Ne.symm h
  · rename_i hs
    apply ind_mono
    rintro ⟨j,hj,h⟩
    have hj' := G.mem_star.mpr ((G.edge_base hj).trans (G.mem_star.mp hi))
    obtain ⟨b,hb'⟩ := C.edge_line hi hs hj
    refine ⟨b,?_⟩
    rw [hb',ha' j hj']
    rw [← hxy _ hj',if_neg (by rwa [G.side_edge hj])] at h
    exact Ne.symm h

end LinearTest.Repair.Flags.Chart
