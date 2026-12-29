import LinearTest.StarPrune

/-! # Counting lost positions in an arbitrary deletion prefix

The two competing other edges give equal counts under the matching
permutation. Initially erased positions contribute an explicit additive
term. Fiberwise counting uses the original degrees throughout.
-/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair
open scoped BigOperators Classical

variable {F V E : Type} [Fintype F]

theorem condition {I : Type} [Fintype I] (a : F → I) (f : F → ℝ) :
    (𝔼 i, 𝔼 j ∈ univ.filter (fun j => a j = a i), f j) = 𝔼 i, f i := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  congr 1
  rw [← sum_fiberwise univ a f,← sum_fiberwise univ a]
  apply sum_congr rfl
  intro x _
  have hh : (∑ i ∈ univ.filter (fun i => a i = x),
      𝔼 j ∈ univ.filter (fun j => a j = a i), f j) =
      ∑ _i ∈ univ.filter (fun i => a i = x), 𝔼 j ∈ univ.filter (fun j => a j = x), f j :=
    sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [hh,sum_const,nsmul_eq_mul,card_mul_expect]

theorem weight {I : Type} [Fintype I] (a : F → I) (g : I → ℝ) (f : F → ℝ) :
    (𝔼 i, g (a i) * (𝔼 j ∈ univ.filter (fun j => a j = a i), f j)) =
      𝔼 i, g (a i) * f i := by
  rw [← condition a (fun i => g (a i) * f i)]
  apply expect_congr rfl
  intro i _
  rw [mul_expect]
  apply expect_congr rfl
  intro j hj
  rw [(mem_filter.mp hj).2]

theorem trigger {I : Type} [Fintype I] (a : F → I) (g : Set I) (f : F → ℝ) {c : ℝ}
    (h : ∀ x ∈ g, c ≤ 𝔼 j ∈ univ.filter (fun j => a j = x), f j) :
    c * (𝔼 i, ind (a i ∈ g)) ≤ 𝔼 i, ind (a i ∈ g) * f i := by
  rw [← weight a (fun x => ind (x ∈ g)) f,mul_expect]
  apply expect_le_expect
  intro i _
  by_cases ha : a i ∈ g
  · simpa [ind,ha] using h _ ha
  simp [ind,ha]

theorem ind_sq (P : Prop) : ind P ^ 2 = ind P := by unfold ind; split <;> norm_num

variable (G : Corners F V E)

def mean (f : V → ℝ) := 𝔼 i, f (G.base i)
def pair (f g : V → ℝ) := 𝔼 i, f (G.base i) * g (G.head i)
def second (f : V → ℝ) := G.mean (fun x => (f x)^2)
def Z (B : Set V) (R : Set E) :=
  𝔼 i, ind (G.edge i ∈ R) * ind (G.head (G.flip i) ∈ B)
def W (R : Set E) :=
  𝔼 i, ind (G.edge i ∈ R) * ind (G.edge (G.flip i) ∈ R)

theorem swap_avg (f : F → ℝ) : (𝔼 i, f (G.swap i)) = 𝔼 i, f i :=
  Fintype.expect_equiv G.swap _ _ (fun _ => rfl)

theorem pair_symm (f g : V → ℝ) : G.pair f g = G.pair g f := by
  unfold pair
  rw [← G.swap_avg]
  simp only [head_swap]
  exact expect_congr rfl fun _ _ => mul_comm _ _

variable {p v e : ℝ} {B : Set V} {R : Set E}

theorem vertex_count [Fintype V] (hp : 0 < p) (hv : 0 ≤ v) (h : G.Reach p v e B R) :
    v * G.Bmass B ≤ G.Rmass R + G.pair (fun x => ind (x ∈ B)) (fun x => ind (x ∈ B)) := by
  have ht := trigger G.base B (fun i => ind (G.witnessV B R i)) (G.history hp hv h).2.2.1
  apply ht.trans
  rw [Rmass,pair,← expect_add_distrib]
  apply expect_le_expect
  intro i _
  by_cases hi : G.base i ∈ B
  · rw [show ind (G.base i ∈ B) = 1 by simp [ind,hi],one_mul,one_mul]
    exact ind_or _ _
  · simpa [ind,hi] using (ind_mem (G.edge i ∈ R)).1

theorem edge_count [Fintype E] (hp : 0 < p) (hv : 0 ≤ v) (h : G.Reach p v e B R) :
    e * G.Rmass R ≤ G.error + G.Z B R + 2 * G.W R := by
  obtain ⟨hs,_,_,he⟩ := G.history hp hv h
  have ht := trigger G.edge R (fun i => ind (G.witnessE B R i)) he
  have hw : (𝔼 i, ind (G.edge i ∈ R) * ind (G.edge (G.flip (G.swap i)) ∈ R)) = G.W R := by
    unfold W
    rw [← G.swap_avg (fun i => ind (G.edge i ∈ R) * ind (G.edge (G.flip i) ∈ R))]
    exact expect_congr rfl fun i _ => by rw [hs i]
  apply ht.trans
  rw [two_mul]
  have hstep (i : F) : ind (G.edge i ∈ R) * ind (G.witnessE B R i) ≤
      ind (G.erased i) + ind (G.edge i ∈ R) * ind (G.head (G.flip i) ∈ B) +
        (ind (G.edge i ∈ R) * ind (G.edge (G.flip i) ∈ R) +
         ind (G.edge i ∈ R) * ind (G.edge (G.flip (G.swap i)) ∈ R)) := by
    by_cases hi : G.edge i ∈ R
    · rw [show ind (G.edge i ∈ R) = 1 by simp [ind,hi]]
      simp only [one_mul,witnessE,add_assoc]
      exact (ind_or _ _).trans (add_le_add le_rfl
        ((ind_or _ _).trans (add_le_add le_rfl (ind_or _ _))))
    · rw [show ind (G.edge i ∈ R) = 0 by simp [ind,hi]]
      simpa only [zero_mul,add_zero] using (ind_mem (G.erased i)).1
  have h' := expect_le_expect (s := univ) fun i _ => hstep i
  simp only [expect_add_distrib,hw] at h'
  exact h'

end LinearTest.Pruning.Corners
