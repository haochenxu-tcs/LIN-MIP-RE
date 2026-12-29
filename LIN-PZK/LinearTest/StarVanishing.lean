import LinearTest.StarPrefix

/-! # Vanishing deletion mass and vanishing corner loss along sequences -/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair Filter
open scoped BigOperators Classical Topology

variable {p v e q l γ : ℝ}

section Loss
variable {F V E : Type} [Fintype F] (G : Corners F V E)

def loss (B : Set V) (R : Set E) := 𝔼 i, ind (G.lost B R i)

theorem missing_mass (B : Set V) (R : Set E) :
    (𝔼 i, ind (G.missing B R i)) ≤ G.Rmass R + 2 * G.Bmass B := by
  have h (i : F) : ind (G.missing B R i) ≤
      ind (G.edge i ∈ R) + (ind (G.base i ∈ B) + ind (G.head i ∈ B)) :=
    (ind_or _ _).trans (add_le_add le_rfl (ind_or _ _))
  have he : (𝔼 i, ind (G.head i ∈ B)) = G.Bmass B :=
    G.swap_avg (fun i => ind (G.base i ∈ B))
  have hh := expect_le_expect (s := univ) fun i _ => h i
  rw [expect_add_distrib,expect_add_distrib,he] at hh
  rw [two_mul]
  exact hh

theorem loss_bound (B : Set V) (R : Set E) :
    G.loss B R ≤ G.error + 6 * (G.Bmass B + G.Rmass R) := by
  let f := fun i => ind (G.missing B R i)
  have h (i : F) : ind (G.lost B R i) ≤
      ind (G.erased i) + (f i + (f (G.flip i) + f (G.flip (G.swap i)))) :=
    (ind_or _ _).trans (add_le_add le_rfl
      ((ind_or _ _).trans (add_le_add le_rfl (ind_or _ _))))
  have hf : (𝔼 i, f (G.flip i)) = 𝔼 i, f i := Fintype.expect_equiv G.flip _ _ (fun _ => rfl)
  have hh := expect_le_expect (s := univ) fun i _ => h i
  simp only [expect_add_distrib,G.swap_avg (fun i => f (G.flip i)),hf] at hh
  change G.loss B R ≤ G.error + _ at hh
  have ht : (𝔼 i, f i) ≤ G.Rmass R + 2 * G.Bmass B := G.missing_mass B R
  linarith only [G.Rmass_nn R,ht,hh]

end Loss

variable {F V E : ℕ → Type} [∀ n, Fintype (F n)] [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]
    (G : ∀ n, Corners (F n) (V n) (E n))
    (B : ∀ n, ℕ → Set (V n)) (R : ∀ n, ℕ → Set (E n)) (K : ℕ → ℕ)

theorem prune_limit {δ ε : ℕ → ℝ}
    (hq : 0 < q) (hl : 0 ≤ l) (hg : 0 ≤ γ) (hp : 0 < p)
    (h₄ : Thresholds l γ p v e)
    (hε : ∀ n, 0 ≤ ε n) (hew : Tendsto ε atTop (𝓝 0))
    (hmask : Tendsto (fun n => (G n).error) atTop (𝓝 0))
    (hw : ∀ n, (G n).ApproxH1 q l (ε n)) (hc : ∀ n, (G n).Cross γ)
    (hreach : ∀ n k, k ≤ K n → (G n).Reach p v e (B n k) (R n k))
    (h₀ : ∀ n, B n 0 = ∅ ∧ R n 0 = ∅)
    (hs : ∀ n k, k < K n → (G n).Bmass (B n (k+1)) + (G n).Rmass (R n (k+1)) ≤
      (G n).Bmass (B n k) + (G n).Rmass (R n k) + δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (G n).Bmass (B n (K n)) + (G n).Rmass (R n (K n))) atTop (𝓝 0) ∧
    Tendsto (fun n => (G n).loss (B n (K n)) (R n (K n))) atTop (𝓝 0) := by
  suffices hh : Tendsto (fun n => (G n).Bmass (B n (K n)) + (G n).Rmass (R n (K n)))
      atTop (𝓝 0) by
    refine ⟨hh,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => expect_nonneg fun _ _ => (ind_mem _).1) (fun n => (G n).loss_bound _ _)⟩
    simpa using hmask.add (hh.const_mul 6)
  apply Pruning.vanishing h₄ hq
    (fun n k => (G n).Bmass (B n k)) (fun n k => (G n).Rmass (R n k)) K
    (fun n k _ => ⟨(G n).Bmass_nn _,(G n).Bmass_le _⟩)
    (fun n k _ => (G n).Rmass_nn _)
    (fun n => by simp [Bmass,Rmass,(h₀ n).1,(h₀ n).2,ind]) hs hδ
  intro φ j hφ hj b r hb hr
  have he := hew.comp hφ.tendsto_atTop
  have hm := hmask.comp hφ.tendsto_atTop
  constructor
  · have ht := (((hb.pow 2).const_mul q).add (hb.const_mul l)).add hr
    have ht' := ht.add he
    rw [add_zero] at ht'
    exact le_of_tendsto_of_tendsto (hb.const_mul v) ht' (Eventually.of_forall fun n =>
      (G (φ n)).H2 hp h₄.vertex_pos.le (hreach _ _ (hj n)) (hw _))
  · have hcoef := ((((hb.add hr).const_mul (2*q)).add_const (4*l)).add_const γ)
    have ht := ((hcoef.mul (hb.mul hr).sqrt).add (hr.const_mul (4*v+4/p+2*γ))).add
      (hm.add he.sqrt)
    rw [Real.sqrt_zero,add_zero,add_zero] at ht
    exact le_of_tendsto_of_tendsto (hr.const_mul e) ht (Eventually.of_forall fun n =>
      (G (φ n)).H3 hp h₄.vertex_pos.le (hreach _ _ (hj n)) hq.le hl hg (hε _) (hw _) (hc _))

end LinearTest.Pruning.Corners
