import LinearTest.StarCosts

/-! # From the lattice certificate to ordinary directional differences

The shear step v = b x is not independent of the base chamber. To use
the uniform bound for fixed v, replace a row value by the mean of two
opposite translates with a fresh random offset.
-/
noncomputable section
namespace LinearTest.Star
open Finset
open scoped BigOperators Classical

theorem small_nonzero {p n : ℕ} (h : 0 < n) (hp : n < p) :
    (n : ZMod p) ≠ 0 := (ZMod.natCast_zmod_eq_zero_iff_dvd n p).not.mpr
      (Nat.not_dvd_of_pos_of_lt h hp)

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {X Y : W V p → ZMod p}

def shear (b : ZMod p) (x : W V p) : W V p := center (b • x.1) x

theorem shear_perm (b : ZMod p) : Function.Bijective (shear (V := V) b) := by
  exact Function.bijective_iff_has_inverse.mpr
    ⟨shear (-b),fun x => by simp [shear,center],fun x => by simp [shear,center]⟩

omit [Module (ZMod p) V] in
theorem opposite (hX : Row X) (a : V) (x : W V p) :
    X (row a x) + X (row (-a) x) = 2 * X x := by
  have h := hX a (-a) x
  rw [show row a (row (-a) x) = x by simp [row]] at h
  linear_combination -h

theorem shear_point (hp : 12 < p) (hX : Row X) (a : V) (b : ZMod p) (x : W V p) :
    nz (diff (shear b) 3 X x) ≤
      nz (diff (center (b • x.1)) 3 X (row a x)) +
      nz (diff (center (b • x.1)) 3 X (row (-a) x)) := by
  let F := diff (center (b • x.1)) 3 X
  have h : F (row a x) + F (row (-a) x) = 2 * diff (shear b) 3 X x := by
    let u := center (p := p) (b • x.1)
    have h0 := opposite hX a x
    have h1 := opposite hX a (u x)
    have h2 := opposite hX a (u (u x))
    have h3 := opposite hX a (u (u (u x)))
    simp only [F,diff,Function.iterate_succ_apply',Function.iterate_zero_apply,delta,
      u,shear,center,row] at h0 h1 h2 h3 ⊢
    linear_combination h3 - 3 * h2 + 3 * h1 - h0
  have hn : (2 : ZMod p) ≠ 0 := by
    simpa using (small_nonzero (show 0 < 2 by decide) (show 2 < p by omega))
  have hz : nz (diff (shear b) 3 X x) = nz (2 * diff (shear b) 3 X x) := by
    simp [nz,hn]
  rw [hz,← h]
  have he := nz_sub (F (row a x)) (-F (row (-a) x))
  simpa only [sub_neg_eq_add,nz,neg_eq_zero] using he

variable [Fintype V]

omit [Module (ZMod p) V] in
theorem reroot (f : V → W V p → ℝ) :
    (𝔼 x : W V p, 𝔼 a, f x.1 (row a x)) = 𝔼 v, 𝔼 x, f v x := by
  rw [← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro v _
  rw [expect_comm,← univ_product_univ,expect_product]
  exact Fintype.expect_equiv (Equiv.addLeft v) _ _ (fun a => rfl)

theorem shear_cost (hp : 12 < p) (hX : Row X) (hY : Line Y) (b : ZMod p) :
    cost (diff (shear b) 3 X) ≤ 720 * cost (X-Y) := by
  let G (v : V) (x : W V p) := nz (diff (center (b • v)) 3 X x)
  have he : (𝔼 x : W V p, 𝔼 a, G x.1 (row a x)) ≤ 360 * cost (X-Y) := by
    rw [reroot]
    exact expect_le univ_nonempty fun v _ => central_cost hp hX hY (b • v)
  rw [show (720:ℝ) = 360 + 360 by norm_num,add_mul]
  apply le_trans _ (add_le_add he he)
  rw [cost,← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  have hh : (𝔼 a, G x.1 (row a x)) = (𝔼 a, G x.1 (row (-a) x)) :=
    (Fintype.expect_equiv (Equiv.neg V) _ _ (fun _ => rfl)).symm
  exact (show nz (diff (shear b) 3 X x) ≤ (𝔼 a, G x.1 (row a x)) +
      (𝔼 a, G x.1 (row (-a) x)) by
    rw [← expect_add_distrib,← Fintype.expect_const (ι := V) (nz _)]
    exact expect_le_expect fun a _ => shear_point hp hX a b x).trans (by rw [← hh])

def step {Ω : Type} [Add Ω] (a : Ω) (x : Ω) := x + a

theorem all_directions (hp : 12 < p) (hX : Row X) (hY : Line Y) (v : W V p) :
    cost (diff (step v) 7 X) ≤ 5000000000 * cost (X-Y) := by
  rcases v with ⟨a,b,c⟩
  have h1 : diff (row a) 2 X = 0 := by
    funext x
    change X (row a (row a x)) - X (row a x) - (X (row a x) - X x) = 0
    linear_combination hX a a x
  have h2 : cost (diff (line b) 2 X) ≤ 4 * cost (X-Y) := line_cost hY b b X
  have h3 := diagonal_bound (row_perm a) (center_perm c) (by intro x; rfl) 4 2 3 (by decide) X
  rw [h1,cost_zero] at h3
  have h4 := diagonal_bound (line_perm b) (shear_perm (-b)) (by
    intro x
    simp only [line,shear,center]
    congr 2
    abel) 4 2 3 (by decide) X
  have hun : (line b ∘ shear (-b) : W V p → W V p) = fun x => (x.1,x.2.1+b,x.2.2) := by
    funext x
    simp [line,shear,center]
  have hc : Function.Commute (row a ∘ center c) (line b ∘ shear (-b)) := by
    rw [hun]
    intro x
    rfl
  have h5 := diagonal_bound ((row_perm a).comp (center_perm c))
    ((line_perm b).comp (shear_perm (-b))) hc 7 4 4 (by decide) X
  rw [hun] at h4 h5
  change cost (diff (step (a,b,c)) 7 X) ≤ _ at h5
  linarith only [h2,h3,h4,h5,central_cost hp hX hY c,shear_cost hp hX hY (-b),cost_nn (X-Y)]

end LinearTest.Star
