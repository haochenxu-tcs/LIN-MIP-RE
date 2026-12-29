import LinearTest.StarCounts

/-! # Mixed and same-edge counts on unpunctured links -/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair
open scoped BigOperators Classical

variable {F V E : Type} [Fintype F] (G : Corners F V E)
    {p v e γ : ℝ} {B : Set V} {R : Set E}

theorem Bmass_nn (B : Set V) : 0 ≤ G.Bmass B := expect_nonneg fun _ _ => (ind_mem _).1
theorem Rmass_nn (R : Set E) : 0 ≤ G.Rmass R := expect_nonneg fun _ _ => (ind_mem _).1
theorem rate_mem (R : Set E) (x : V) : G.rate R x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨expect_nonneg fun _ _ => (ind_mem _).1,expect_le (G.star_pos x) fun _ _ => (ind_mem _).2⟩

theorem Z_le (B : Set V) (R : Set E) : G.Z B R ≤ Real.sqrt (G.Bmass B * G.Rmass R) := by
  have h₀ : 0 ≤ G.Z B R := expect_nonneg fun _ _ => mul_nonneg (ind_mem _).1 (ind_mem _).1
  have hr : G.Z B R ≤ G.Rmass R := expect_le_expect fun _ _ =>
    mul_le_of_le_one_right (ind_mem _).1 (ind_mem _).2
  have hb : G.Z B R ≤ G.Bmass B := by
    apply le_trans _ (le_of_eq (Fintype.expect_equiv (G.flip.trans G.swap)
      (fun i => ind (G.head (G.flip i) ∈ B))
      (fun i => ind (G.base i ∈ B)) (fun _ => rfl)))
    exact expect_le_expect fun _ _ => mul_le_of_le_one_left (ind_mem _).1 (ind_mem _).2
  exact (Real.le_sqrt h₀ (mul_nonneg (G.Bmass_nn B) (G.Rmass_nn R))).mpr
    (by rw [pow_two]; exact mul_le_mul hb hr h₀ (G.Bmass_nn B))

variable [Fintype V]

theorem mean_rate (R : Set E) : G.mean (G.rate R) = G.Rmass R :=
  condition G.base (fun i => ind (G.edge i ∈ R))

theorem second_rate (R : Set E) : G.second (G.rate R) ≤ G.Rmass R := by
  rw [← G.mean_rate]
  apply expect_le_expect
  intro i _
  rw [pow_two]
  exact mul_le_of_le_one_right (G.rate_mem _ _).1 (G.rate_mem _ _).2

theorem rate_cap (hp : 0 < p) (hv : 0 ≤ v) (h : G.Reach p v e B R) :
    G.second (G.rate R) ≤ (v+1/p)*G.Rmass R := by
  rw [← G.mean_rate,mean,mul_expect]
  apply expect_le_expect
  intro i _
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right ((G.history hp hv h).2.1 _) (G.rate_mem _ _).1

theorem global_cross (hc : G.Cross γ) (f g : F → ℝ)
    (hf : ∀ i j, G.edge i = G.edge j → f i = f j)
    (hg : ∀ i j, G.edge i = G.edge j → g i = g j)
    (hf' : ∀ i, 0 ≤ f i) (hg' : ∀ i, 0 ≤ g i) :
    (𝔼 i, f i * g (G.flip i)) ≤
    2 * (𝔼 i, G.avg (G.base i) f * G.avg (G.base i) g) +
      γ/2 * ((𝔼 i, (f i)^2) + (𝔼 i, (g i)^2)) := by
  have h := expect_le_expect (s := univ) fun i _ => hc (G.base i) f g hf hg hf' hg'
  simp only [expect_add_distrib,← mul_expect,avg,star,condition] at h
  exact h

theorem W_bound (hc : G.Cross γ) (hp : 0 < p) (hv : 0 ≤ v) (h : G.Reach p v e B R) :
    G.W R ≤ (2*(v+1/p)+γ)*G.Rmass R := by
  let f := fun i => ind (G.edge i ∈ R)
  have hf : ∀ i j, G.edge i = G.edge j → f i = f j :=
    fun i j hij => by simp only [f,hij]
  have hh := G.global_cross hc f f hf hf (fun _ => (ind_mem _).1) (fun _ => (ind_mem _).1)
  simp only [f,ind_sq,← pow_two] at hh
  apply hh.trans
  change 2 * G.second (G.rate R) + γ / 2 * (G.Rmass R + G.Rmass R) ≤ _
  linarith only [G.rate_cap hp hv h]

theorem Z_scaled (hc : G.Cross γ) (B : Set V) (R : Set E) {u t : ℝ}
    (hu : 0 ≤ u) (ht : 0 ≤ t) :
    (u*t) * G.Z B R ≤ 2 * (u*t) * G.pair (G.rate R) (fun x => ind (x ∈ B)) +
      γ/2 * (u^2 * G.Rmass R + t^2 * G.Bmass B) := by
  let f := fun i => ind (G.edge i ∈ R)
  let g := fun i => ind (G.head i ∈ B)
  have hh := G.global_cross hc (fun i => u*f i) (fun i => t*g i)
    (fun i j hij => by simp only [f,hij])
    (fun i j hij => by simp only [g,head,G.edge_head hij])
    (fun _ => mul_nonneg hu (ind_mem _).1) (fun _ => mul_nonneg ht (ind_mem _).1)
  have hm : (𝔼 i, g i) = G.Bmass B := G.swap_avg (fun i => ind (G.base i ∈ B))
  have hfg : (𝔼 i, G.avg (G.base i) f * G.avg (G.base i) g) =
      G.pair (G.rate R) (fun x => ind (x ∈ B)) :=
    weight G.base (G.rate R) g
  have hs (a b : ℝ) : u*a*(t*b) = (u*t)*(a*b) := by ring
  have ha (x : V) : G.avg x (fun i => u*f i) = u*G.avg x f := (mul_expect _ _ _).symm
  have hb (x : V) : G.avg x (fun i => t*g i) = t*G.avg x g := (mul_expect _ _ _).symm
  have hf (i) : (f i)^2 = f i := ind_sq _
  have hg (i) : (g i)^2 = g i := ind_sq _
  simp only [ha,hb,mul_pow,hf,hg,hs,← mul_expect,hm,hfg] at hh
  rw [mul_assoc 2]
  exact hh

theorem Z_mix (hc : G.Cross γ) (B : Set V) (R : Set E) :
    Real.sqrt (G.Bmass B * G.Rmass R) * G.Z B R ≤
      2 * Real.sqrt (G.Bmass B * G.Rmass R) * G.pair (G.rate R) (fun x => ind (x ∈ B)) +
      γ * (G.Bmass B * G.Rmass R) := by
  have h := G.Z_scaled hc B R (Real.sqrt_nonneg (G.Bmass B)) (Real.sqrt_nonneg (G.Rmass R))
  rw [← Real.sqrt_mul (G.Bmass_nn B),Real.sq_sqrt (G.Bmass_nn B),
    Real.sq_sqrt (G.Rmass_nn R)] at h
  linarith only [h]

end LinearTest.Pruning.Corners
