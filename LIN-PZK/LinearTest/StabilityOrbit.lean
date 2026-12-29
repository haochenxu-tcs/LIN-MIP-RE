import LinearTest.StabilityCore

/-!
# The invariant quotient of the good orbit centers (P A1)

Index each shift by the original good point and the translating group
element. The score is the distance to a specified original center, which
suffices for the simultaneous-shift argument and the packing estimate.
-/
noncomputable section
namespace LinearTest.Stability
open Finset
open scoped BigOperators Classical

variable {F X : Type} [Group F] [Fintype F]

omit [Group F] in
private theorem d_self (u : F → X) : d u u = 0 := by simp [d]

omit [Group F] in
private theorem d_symm (u v : F → X) : d u v = d v u := by
  unfold d
  exact expect_congr rfl fun i _ => by simp [fail,eq_comm]

omit [Group F] in
private theorem d_triangle (u v w : F → X) : d u w ≤ d u v + d v w := by
  unfold d
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro g _
  by_cases he : u g = v g
  · simp [he]
  by_cases he' : v g = w g
  · simp [he']
  rw [fail_ne he, fail_ne he']
  unfold fail
  split <;> norm_num

private theorem d_shift (u v : F → X) (h : F) : d (shift h u) (shift h v) = d u v :=
  Fintype.expect_equiv (Equiv.mulRight h) _ _ fun _ => rfl

private theorem d_center (V : F → Equiv.Perm X) {x y : X} (h : x ≠ y) :
    d (center V x) (center V y) = 1 := by
  have he (g : F) : fail (center V x g) (center V y g) = 1 :=
    fail_ne (fun q => h ((V g).injective q))
  simp only [d, he, Fintype.expect_const]

variable (V : F → Equiv.Perm X) (t : ℝ)

abbrev Shifted := {x // Good V t x} × F

def point (u : Shifted V t) := shift u.2 (center V u.1.val)

def translate (h : F) (u : Shifted V t) : Shifted V t := (u.1,h*u.2)

def label (u : Shifted V t) (h : F) := V (h*u.2) u.1.val

def score (u : Shifted V t) (h : F) := err V u.1.val (h*u.2)

private theorem translate_point (u : Shifted V t) (h : F) :
    point V t (translate V t h u) = shift h (point V t u) := by
  funext g
  simp [point,shift,translate,mul_assoc]

private theorem score_eq (u : Shifted V t) (h : F) :
    score V t u h = d (shift h (point V t u)) (center V (label V t u h)) := by
  rw [← translate_point]
  rfl

private theorem score_avg (u : Shifted V t) : (𝔼 h, score V t u h) ≤ t^2 := by
  have he : (𝔼 h, score V t u h) = 𝔼 h, err V u.1.val h :=
    Fintype.expect_equiv (Equiv.mulRight u.2) _ _ fun _ => rfl
  rw [he]
  exact u.1.property

private theorem same_label (u v : Shifted V t) (h : F) (he : label V t u h = label V t v h) :
    d (point V t u) (point V t v) ≤ score V t u h + score V t v h := by
  rw [score_eq, score_eq, he, ← d_shift _ _ h, d_symm (shift h (point V t v))]
  exact d_triangle _ _ _

variable (ht : 0 < t) (hu : t < 1/8)
include ht hu

private theorem gap (u v : Shifted V t) :
    d (point V t u) (point V t v) ≤ 2*t ∨
      1 - 2*t ≤ d (point V t u) (point V t v) := by
  have hsmall : (𝔼 h, (score V t u h + score V t v h)) < 2*t := by
    rw [expect_add_distrib]
    exact (add_le_add (score_avg V t u) (score_avg V t v)).trans_lt (by nlinarith)
  obtain ⟨h,_,hh⟩ := exists_lt_of_expect_lt univ_nonempty hsmall
  by_cases he : label V t u h = label V t v h
  · exact Or.inl ((same_label V t u v h he).trans hh.le)
  right
  have he' := d_triangle (center V (label V t u h)) (shift h (point V t u))
    (center V (label V t v h))
  rw [d_center V he, d_symm (center V (label V t u h)), ← score_eq] at he'
  have he'' := d_triangle (shift h (point V t u)) (shift h (point V t v))
    (center V (label V t v h))
  rw [d_shift, ← score_eq] at he''
  linarith only [he',he'',hh]

def close : Setoid (Shifted V t) where
  r u v := d (point V t u) (point V t v) ≤ 2*t
  iseqv := {
    refl u := by rw [d_self]; linarith
    symm := fun {u v} h => by rwa [d_symm]
    trans := fun {u v w} huv hvw => by
      rcases gap V t ht hu u w with h | h
      · exact h
      · have he := d_triangle (point V t u) (point V t v) (point V t w)
        linarith }

abbrev Classes := Quotient (close V t ht hu)

def cls (u : Shifted V t) : Classes V t ht hu := Quotient.mk _ u

def act (h : F) : Classes V t ht hu → Classes V t ht hu :=
  Quotient.map (translate V t h) (by
    intro u v he
    change d (point V t (translate V t h u)) (point V t (translate V t h v)) ≤ 2*t
    rw [translate_point,translate_point,d_shift]
    exact he)

private theorem act_one (u : Classes V t ht hu) : act V t ht hu 1 u = u := by
  refine Quotient.inductionOn u fun x => ?_
  change cls V t ht hu (translate V t 1 x) = cls V t ht hu x
  simp [translate]

private theorem act_mul (g h : F) (u : Classes V t ht hu) :
    act V t ht hu (g*h) u = act V t ht hu g (act V t ht hu h u) := by
  refine Quotient.inductionOn u fun x => ?_
  change cls V t ht hu (translate V t (g*h) x) =
    cls V t ht hu (translate V t g (translate V t h x))
  simp [translate,mul_assoc]

def action : F →* Equiv.Perm (Classes V t ht hu) where
  toFun h := {
    toFun := act V t ht hu h
    invFun := act V t ht hu h⁻¹
    left_inv x := by rw [← act_mul, inv_mul_cancel, act_one]
    right_inv x := by rw [← act_mul, mul_inv_cancel, act_one] }
  map_one' := Equiv.Perm.ext (act_one V t ht hu)
  map_mul' g h := Equiv.Perm.ext (act_mul V t ht hu g h)

omit ht hu in
private theorem origin (x : {x // Good V t x}) :
    point V t (x,1) = center V x.val := by
  ext g
  simp [point,shift]

def goodClass (x : {x // Good V t x}) : Classes V t ht hu := cls V t ht hu (x,1)

theorem goodClass_injective : Function.Injective (goodClass V t ht hu) := by
  intro x y h
  have he : d (point V t (x,1)) (point V t (y,1)) ≤ 2*t := Quotient.exact h
  rw [origin, origin] at he
  apply Subtype.ext
  by_contra hn
  rw [d_center V hn] at he
  linarith

theorem goodClass_shift (h : F) (x : X) (hx : Good V t x) (hy : Good V t (V h x))
    (he : err V x h ≤ t) :
    action V t ht hu h (goodClass V t ht hu ⟨x,hx⟩) =
      goodClass V t ht hu ⟨V h x,hy⟩ := by
  apply Quotient.sound
  change d (point V t (translate V t h (⟨x,hx⟩,1))) (point V t (⟨V h x,hy⟩,1)) ≤ 2*t
  rw [translate_point,origin,origin]
  exact he.trans (by linarith)

variable [Fintype X]

theorem classes_card [Fintype (Classes V t ht hu)] :
    (1 - t) * Fintype.card (Classes V t ht hu) ≤ (Fintype.card X : ℝ) := by
  let q (u : Classes V t ht hu) (h : F) := score V t u.out h
  let s (h : F) := univ.filter (fun u : Classes V t ht hu => q u h ≤ t)
  have hc (h : F) : (s h).card ≤ Fintype.card X := by
    let f (u : Classes V t ht hu) := label V t u.out h
    have hin : Set.InjOn f (s h : Set (Classes V t ht hu)) := by
      intro u hu' v hv' he
      have hsum : q u h + q v h ≤ 2*t := by
        rw [two_mul]
        exact add_le_add (mem_filter.mp hu').2 (mem_filter.mp hv').2
      have heq : cls V t ht hu u.out = cls V t ht hu v.out :=
        Quotient.sound ((same_label V t u.out v.out h he).trans hsum)
      exact u.out_eq.symm.trans (heq.trans v.out_eq)
    rw [← card_image_iff.mpr hin]
    exact card_le_univ _
  have hi (h : F) : (∑ u, (1 - q u h / t)) ≤ (Fintype.card X : ℝ) := by
    calc
      _ ≤ ∑ u, if q u h ≤ t then (1:ℝ) else 0 := by
        refine sum_le_sum fun u _ => ?_
        split
        · exact sub_le_self _ (div_nonneg (err_nonneg _ _ _) ht.le)
        · rename_i hn
          exact sub_nonpos.mpr ((one_le_div ht).mpr (le_of_not_ge hn))
      _ ≤ _ := by rw [sum_boole]; exact_mod_cast hc h
  have hl (u : Classes V t ht hu) : 1 - t ≤ 𝔼 h, (1 - q u h / t) := by
    rw [expect_sub_distrib, Fintype.expect_const, ← expect_div]
    exact sub_le_sub_left ((div_le_iff₀ ht).mpr (by
      rw [← sq]
      exact score_avg V t u.out)) _
  calc
    _ = ∑ _u : Classes V t ht hu, (1-t) := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ u, 𝔼 h, (1 - q u h / t) := sum_le_sum fun u _ => hl u
    _ ≤ _ := by
      rw [← expect_sum_comm]
      exact expect_le univ_nonempty fun h _ => hi h

end LinearTest.Stability
