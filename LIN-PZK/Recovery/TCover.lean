import Recovery.TDefect
import Recovery.TBounded
import Mathlib.GroupTheory.PresentedGroup

/-! # Compactness for normalized displacement vectors

Take an ultraproduct of the bounded differences, without assuming a
bound on the original vectors. All identities of the quotient are
imposed eventually, so the resulting orbit factors through it. -/
noncomputable section
namespace LinearTest.Kazhdan.Cover
open RelativeT Smooth Finset Filter UniformSpace
open scoped Topology InnerProductSpace

variable {G I A : Type} [Group G] [Group A] [Fintype I]
    {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    (π : ∀ i, G →* (E i ≃ₗᵢ[ℂ] E i)) (x : ∀ i, E i)

def Limited : Prop := ∀ a, ∃ R : ℝ, ∀ n, ‖π n a (x n) - x n‖ ≤ R

theorem limited (s : I → G) (hs : Subgroup.closure (Set.range s) = ⊤)
    (hp : ∀ n, power (π n ∘ s) (x n) = 1) : Limited π x := by
  intro a
  have ha : a ∈ Subgroup.closure (Set.range s) := by rw [hs]; trivial
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    refine ⟨1,fun n => ?_⟩
    have h : ‖π n (s i) (x n) - x n‖^2 ≤ 1 := by
      rw [← hp n]
      exact single_le_sum (f := fun j => ‖π n (s j) (x n) - x n‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
    nlinarith
  | one =>
    refine ⟨0,fun n => ?_⟩
    rw [map_one]
    change ‖x n - x n‖ ≤ 0
    simp
  | inv a _ ha =>
    obtain ⟨R,hR⟩ := ha
    refine ⟨R,fun n => ?_⟩
    rw [← (π n a).norm_map (π n (a⁻¹) (x n) - x n),map_sub,← act_mul,mul_inv_cancel,map_one]
    change ‖x n - π n a (x n)‖ ≤ R
    rw [norm_sub_rev]
    exact hR n
  | mul a b _ _ ha hb =>
    obtain ⟨R,hR⟩ := ha
    obtain ⟨T,hT⟩ := hb
    refine ⟨T+R,fun n => ?_⟩
    rw [act_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (π n a (x n)) _).trans
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact add_le_add (hT n) (hR n)

def trivialAction (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] (n : ℕ) (_ : Unit) : E n ≃ₗᵢ[ℂ] E n := 1

variable (hp : Limited π x)

def diff (hp : Limited π x) (a : G) : vectors (trivialAction E) :=
  ⟨fun n => π n a (x n) - x n,hp a,fun _ _ => Eventually.of_forall fun _ => rfl⟩

def v (hp : Limited π x) (a : G) : H (trivialAction E) := diff π x hp a

theorem v_norm (a : G) :
    Tendsto (fun n => distance (π n) (x n) a) (U : Filter ℕ) (𝓝 (‖v π x hp a‖^2)) := by
  unfold v
  rw [Completion.norm_coe]
  exact (norm_lim _ (diff π x hp a)).pow 2

theorem v_one : v π x hp 1 = 0 := by
  have h : ‖v π x hp 1‖^2 = 0 := by
    apply tendsto_nhds_unique (v_norm π x hp 1)
    refine tendsto_const_nhds.congr (fun n => ?_)
    rw [distance,map_one]
    change _ = ‖x n - x n‖^2
    simp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem v_inv (a g k : G) :
    ‖v π x hp (a*g) - v π x hp (a*k)‖ = ‖v π x hp g - v π x hp k‖ := by
  unfold v
  rw [← Completion.coe_sub,← Completion.coe_sub,Completion.norm_coe,Completion.norm_coe]
  apply tendsto_nhds_unique (norm_lim _ (diff π x hp (a*g)-diff π x hp (a*k)))
  refine (norm_lim _ (diff π x hp g-diff π x hp k)).congr (fun n => ?_)
  simp only [diff,Submodule.coe_sub,Pi.sub_apply,sub_sub_sub_cancel_right,act_mul,
    ← map_sub,LinearIsometryEquiv.norm_map]

theorem v_bound [Countable A] (ht : Property A ⊤)
    (q : G →* A) (hq : Function.Surjective q)
    (hrel : ∀ a b, q a = q b → ∀ᶠ n in atTop, π n a = π n b) :
    ∃ B : ℝ, ∀ g, ‖v π x hp g‖^2 ≤ B := by
  choose r hr using fun a => hq a
  let y := fun a => v π x hp (r a)
  have hq' (a : G) : y (q a) = v π x hp a := by
    apply Smooth.equal
    filter_upwards [hrel _ _ (hr (q a))] with n hn
    exact congrArg (fun u : E n ≃ₗᵢ[ℂ] E n => u (x n)-x n) hn
  have hy (a b c : A) : ‖y (a*b) - y (a*c)‖ = ‖y b - y c‖ := by
    obtain ⟨a,rfl⟩ := hq a
    obtain ⟨b,rfl⟩ := hq b
    obtain ⟨c,rfl⟩ := hq c
    rw [← map_mul,← map_mul,hq',hq',hq',hq']
    exact v_inv π x hp _ _ _
  letI : InnerProductSpace ℝ (H (trivialAction E)) :=
    InnerProductSpace.rclikeToReal ℂ _
  obtain ⟨B,hB⟩ := bounded y hy ht
  refine ⟨B,fun g => ?_⟩
  have h := hB (q g)
  rwa [← map_one q,hq',hq',v_one,sub_zero] at h

theorem v_growth (s : I → G) (hpow : ∀ n, power (π n ∘ s) (x n) = 1)
    (hlap : ∀ n, ‖lap (π n ∘ s) (x n)‖ ≤ 1 / ((n:ℝ)+1)) (g : G) :
    growth s (fun a => ‖v π x hp a‖^2) g = 2 := by
  obtain ⟨R,hR⟩ := hp (g⁻¹)
  have hz : Tendsto (fun n => (⟪lap (π n ∘ s) (x n),π n (g⁻¹) (x n) - x n⟫_ℂ).re)
      atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)*R) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const R
    refine squeeze_zero_norm ?_ ht
    intro n
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans
      ((norm_inner_le_norm (𝕜 := ℂ) (lap (π n ∘ s) (x n)) (π n (g⁻¹) (x n) - x n)).trans
        (mul_le_mul (hlap n) (hR n) (norm_nonneg _) (by positivity)))
  apply tendsto_nhds_unique (f := fun n => growth s (distance (π n) (x n)) g)
    (tendsto_finset_sum univ fun i _ => ((v_norm π x hp (g*s i)).add
      (v_norm π x hp (g*(s i)⁻¹))).sub ((v_norm π x hp g).const_mul 2))
  simp only [growth_formula,hpow,mul_one]
  simpa only [mul_zero,add_zero] using ((hz.const_mul 2).const_add 2).mono_left u_le

theorem growth_absurd (s : I → G) (d : G → ℝ) (hg : ∀ g, growth s d g = 2)
    (B : ℝ) (hB : ∀ g, d g ≤ B) : False := by
  let z := sSup (Set.range d)
  have hz : ∀ g, d g ≤ z := fun g =>
    le_csSup (show BddAbove (Set.range d) from ⟨B,by rintro _ ⟨a,rfl⟩; exact hB _⟩)
      (Set.mem_range_self g)
  have he : (0:ℝ) < 1/((Fintype.card I:ℝ)+1) := Nat.one_div_pos_of_nat
  obtain ⟨_,⟨g,rfl⟩,hg'⟩ := exists_lt_of_lt_csSup
    (Set.range_nonempty d) (sub_lt_self z he)
  have h : (2:ℝ) ≤ ∑ _i : I, (z+z-2*d g) := by
    apply (hg g).symm.trans_le
    exact sum_le_sum fun i _ => sub_le_sub (add_le_add (hz _) (hz _)) le_rfl
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  have e : (z-d g) * ((Fintype.card I:ℝ)+1) < 1 :=
    (lt_div_iff₀ (by positivity)).mp (by linarith only [hg'])
  nlinarith [hz g]

end LinearTest.Kazhdan.Cover

end

/-! # Finite presentations with property (T) covering a generated group

The generating tuple is fixed at the outset. We impose finite subsets
of the relations in the given group. No finite presentability of the
given group, or decision procedure for its word problem, is assumed. -/
noncomputable section
namespace LinearTest.Kazhdan.Cover
open RelativeT Smooth Finset Filter
open scoped Topology Classical

variable {A I : Type} [Group A] [Fintype I]

omit [Fintype I] in
theorem surj_lift (s : I → A) (hs : Subgroup.closure (Set.range s) = ⊤) :
    Function.Surjective (FreeGroup.lift s) := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← hs]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨FreeGroup.of i,FreeGroup.lift.of⟩

theorem countable_free : Countable (FreeGroup I) := by
  have hs : Function.Surjective (FreeGroup.mk (α:=I)) := by
    rintro ⟨a⟩
    exact ⟨a,rfl⟩
  exact hs.countable

theorem eventually_property [Countable A] (ht : Property A ⊤)
    (q : FreeGroup I →* A) (hq : Function.Surjective q)
    (R : ℕ → Set (FreeGroup I))
    (hR : ∀ a, q a = 1 → ∀ᶠ n in atTop, a ∈ R n) :
    ∃ n, Property (PresentedGroup (R n)) ⊤ := by
  by_contra! hn
  choose E nE iE π x hp hl using fun n => failure _ (PresentedGroup.closure_range_of (R n))
    (hn n) n
  letI : ∀ n, NormedAddCommGroup (E n) := nE
  letI : ∀ n, InnerProductSpace ℂ (E n) := iE
  let ρ := fun n => (π n).comp (PresentedGroup.mk (R n))
  have hlim : Limited ρ x := limited ρ x FreeGroup.of (FreeGroup.closure_range_of I) hp
  have hrel (a b : FreeGroup I) (he : q a = q b) : ∀ᶠ n in atTop, ρ n a = ρ n b := by
    filter_upwards [hR (a * b⁻¹) (by rw [map_mul,map_inv,he,mul_inv_cancel])] with n hr
    exact congrArg (π n) (PresentedGroup.mk_eq_mk_of_mul_inv_mem hr)
  obtain ⟨B,hB⟩ := v_bound ρ x hlim ht q hq hrel
  exact growth_absurd FreeGroup.of _ (v_growth ρ x hlim FreeGroup.of hp hl) B hB

theorem finite_relations (s : I → A) (hs : Subgroup.closure (Set.range s) = ⊤)
    (ht : Property A ⊤) :
    ∃ R : Finset (FreeGroup I), (∀ r ∈ R, FreeGroup.lift s r = 1) ∧
      Property (PresentedGroup (R : Set (FreeGroup I))) ⊤ := by
  haveI := countable_free (I := I)
  haveI := (surj_lift s hs).countable
  obtain ⟨f,hf⟩ := exists_surjective_nat (FreeGroup I)
  let R (n : ℕ) := ((range n).image f).filter (fun a => FreeGroup.lift s a = 1)
  have hR (a : FreeGroup I) (ha : FreeGroup.lift s a = 1) : ∀ᶠ n in atTop, a ∈ R n := by
    obtain ⟨m,rfl⟩ := hf a
    filter_upwards [eventually_gt_atTop m] with n hn
    exact mem_filter.mpr ⟨mem_image_of_mem f (mem_range.mpr hn),ha⟩
  obtain ⟨n,h⟩ := eventually_property ht _ (surj_lift s hs) (fun n => R n) hR
  exact ⟨R n,fun _ hr => (mem_filter.mp hr).2,h⟩

theorem finite_cover (s : I → A) (hs : Subgroup.closure (Set.range s) = ⊤)
    (ht : Property A ⊤) :
    ∃ (R : Finset (FreeGroup I))
      (q : PresentedGroup (R : Set (FreeGroup I)) →* A),
      Function.Surjective q ∧ (∀ i, q (PresentedGroup.of i) = s i) ∧
      Property (PresentedGroup (R : Set (FreeGroup I))) ⊤ := by
  obtain ⟨R,hR,h⟩ := finite_relations s hs ht
  let q : PresentedGroup (R : Set (FreeGroup I)) →* A := PresentedGroup.toGroup hR
  have hq (i : I) : q (PresentedGroup.of i) = s i := PresentedGroup.toGroup.of hR
  refine ⟨R,q,?_,hq,h⟩
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← hs]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨PresentedGroup.of i,hq i⟩

end LinearTest.Kazhdan.Cover

end
