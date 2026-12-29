import LinearTest.StarPredict

/-! # Simultaneous exact correction of both panel systems

A prediction based at an individual chamber works with high probability for
each of the two input words. The affine symmetries of the chamber space
transport predictions by permutations of their random directions. A single
random direction therefore proves each of the four-point constraints.
-/
noncomputable section
namespace LinearTest.Star
open Finset
open scoped BigOperators Classical

variable {Ω : Type} [AddCommGroup Ω] {p : ℕ}

theorem predict_affine (φ A : Ω → Ω) (hφ : ∀ x h, φ (x+h) = φ x + A h)
    (F : Ω → ZMod p) (x h : Ω) :
    predict h (F ∘ φ) x = predict (A h) F (φ x) := by
  have hd (n : ℕ) (x : Ω) :
      diff (step h) n (F ∘ φ) x = diff (step (A h)) n F (φ x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [diff_succ,diff_succ,delta,delta,ih,ih,step,step,hφ]
  simp only [predict,Pi.add_apply,hd,Function.comp_apply]

variable [Fintype Ω] {F Q : Ω → ZMod p} {e : ℝ}

def Accurate (F Q : Ω → ZMod p) (e : ℝ) : Prop :=
  ∀ x, (𝔼 h, nz (Q x - predict h F x)) ≤ e

theorem Accurate.pull (h : Accurate F Q e) {φ A : Ω → Ω}
    (hφ : ∀ x k, φ (x+k) = φ x + A k) (hA : Function.Bijective A) :
    Accurate (F ∘ φ) (Q ∘ φ) e := by
  intro x
  apply le_trans _ (h (φ x))
  exact le_of_eq <| Fintype.expect_equiv (Equiv.ofBijective A hA) _ _
    (fun k => by rw [predict_affine φ A hφ]; rfl)

theorem Accurate.sub {F' Q' : Ω → ZMod p} {e' : ℝ}
    (h : Accurate F Q e) (h' : Accurate F' Q' e') :
    Accurate (F-F') (Q-Q') (e+e') := by
  intro x
  apply le_trans _ (add_le_add (h x) (h' x))
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro k _
  rw [predict_sub,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm]
  exact nz_sub _ _

theorem Accurate.eq_zero (h : Accurate 0 Q e) (he : e < 1) : Q = 0 := by
  have hz (k : Ω) : predict k (0 : Ω → ZMod p) = 0 := by
    simpa using predict_sub k (0 : Ω → ZMod p) 0
  funext x
  change Q x = 0
  by_contra hx
  have hh := h x
  simp [hz,nz,hx] at hh
  exact (not_le.mpr he) hh

theorem Accurate.square (h : Accurate F Q e) (he : 4*e < 1)
    {φ ψ A B : Ω → Ω} (hφ : ∀ x k, φ (x+k) = φ x + A k) (hA : Function.Bijective A)
    (hψ : ∀ x k, ψ (x+k) = ψ x + B k) (hB : Function.Bijective B)
    (hF : ∀ x, F (φ (ψ x)) - F (φ x) - F (ψ x) + F x = 0) (x : Ω) :
    Q (φ (ψ x)) - Q (φ x) - Q (ψ x) + Q x = 0 := by
  have hf : (F ∘ φ ∘ ψ - F ∘ φ) - (F ∘ ψ - F) = 0 := by
    funext y
    simp only [Pi.sub_apply,Function.comp_apply,Pi.zero_apply,sub_sub_eq_add_sub]
    linear_combination hF y
  have hh := (((h.pull hφ hA).pull hψ hB).sub (h.pull hφ hA)).sub
    ((h.pull hψ hB).sub h)
  rw [Function.comp_assoc,hf] at hh
  have hx := congrFun (hh.eq_zero (by linarith)) x
  simp only [Pi.sub_apply,Function.comp_apply,Pi.zero_apply] at hx
  linear_combination hx

variable [Fact p.Prime] [Module (ZMod p) Ω]

theorem correct (hp : 12 < p) (F : Ω → ZMod p)
    (hd : ∀ h, cost (diff (step h) 7 F) ≤ e) :
    ∃ Q, Accurate F Q (14*e) ∧ cost (F-Q) ≤ 15*e := by
  have hx (x : Ω) : ∃ a, (𝔼 k, nz (a - predict k F x)) ≤ 14*e := by
    obtain ⟨h,_,hh⟩ := univ.exists_min_image
      (fun h => 𝔼 k, nz (predict h F x - predict k F x)) univ_nonempty
    refine ⟨predict h F x, le_trans ?_ (predict_pair hp F hd x)⟩
    exact le_expect univ_nonempty hh
  choose Q hQ using hx
  refine ⟨Q,hQ,?_⟩
  have hk (k : Ω) : (𝔼 x, nz (F x - predict k F x)) ≤ e := by
    simp_rw [nz_symm (F _)]
    simpa only [← predict_error, cost, Pi.sub_apply] using hd k
  have h1 : (𝔼 x, 𝔼 k, nz (F x - predict k F x)) ≤ e := by
    rw [expect_comm]
    exact expect_le univ_nonempty (fun k _ => hk k)
  have h2 : (𝔼 x, 𝔼 k, nz (Q x - predict k F x)) ≤ 14*e :=
    expect_le univ_nonempty (fun x _ => hQ x)
  rw [show 15*e = e + 14*e by ring]
  apply le_trans _ (add_le_add h1 h2)
  rw [cost,← expect_add_distrib]
  apply expect_le_expect
  intro x _
  rw [← expect_add_distrib]
  apply le_expect univ_nonempty
  intro k _
  rw [nz_symm (Q x)]
  exact nz_tri _ _ _

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {X Y : W V p → ZMod p}

/-- Agreement on chambers, with constants uniform even in the dimension of V. -/
theorem agreement (hp : 12 < p) (hX : Row X) (hY : Line Y)
    (ht : cost (X-Y) < 1 / 10^12) :
    ∃ Q, Row Q ∧ Line Q ∧ cost (X-Q) ≤ 75000000000 * cost (X-Y) ∧
      cost (Y-Q) ≤ 75000000001 * cost (X-Y) := by
  obtain ⟨Q,hQ,hc⟩ := correct hp X (all_directions hp hX hY)
  have hR (a : V) (x k : W V p) : row a (x+k) = row a x + id k := by
    ext <;> simp [row]
    abel
  have hL (b : ZMod p) (x k : W V p) : line b (x+k) = line b x + shear b k := by
    ext <;> simp [line,shear,center,smul_add] <;> abel
  have hQY : Accurate Y Q (14 * (5000000000 * cost (X-Y)) + 7 * cost (X-Y)) := by
    intro x
    apply le_trans _ (add_le_add (hQ x) (predict_compare hp X Y x))
    rw [← expect_add_distrib]
    exact expect_le_expect fun _ _ => nz_tri _ _ _
  refine ⟨Q,fun a b => hQ.square (by linarith) (hR a) Function.bijective_id
      (hR b) Function.bijective_id (hX a b),
    fun a b => hQY.square (by linarith) (hL a) (shear_perm a) (hL b) (shear_perm b)
      (hY a b), by linarith, ?_⟩
  have hd := cost_sub (X-Q) (X-Y)
  rw [sub_sub_sub_cancel_left] at hd
  linarith

end LinearTest.Star
