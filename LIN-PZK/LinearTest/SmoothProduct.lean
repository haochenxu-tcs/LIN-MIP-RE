import LinearTest.SmoothTagGen

/-! # The products and quotients in P E.1–E.3

This includes the external chart group and finite products of the groups
of a fixed cover. The existence of a finitely presented cover is separate.
-/
noncomputable section
namespace LinearTest.Levi
open RelativeT Filter Chart
open scoped Topology Classical
variable {G H I J : Type} [Group G] [Group H]

def left : G →* G × H where
  toFun g := (g,1)
  map_one' := rfl
  map_mul' _ _ := Prod.ext rfl (one_mul _).symm

def right : H →* G × H where
  toFun h := (1,h)
  map_one' := rfl
  map_mul' _ _ := Prod.ext (one_mul _).symm rfl

def productGen (a : I → G) (b : J → H) : I ⊕ J → G × H := Sum.elim (left ∘ a) (right ∘ b)

theorem productGen_closure (a : I → G) (ha : Subgroup.closure (Set.range a) = ⊤)
    (b : J → H) (hb : Subgroup.closure (Set.range b) = ⊤) :
    Subgroup.closure (Set.range (productGen a b)) = ⊤ := by
  let S := Subgroup.closure (Set.range (productGen a b))
  have hl : Subgroup.closure (Set.range a) ≤ S.comap left := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨k,rfl⟩
    exact Subgroup.subset_closure ⟨Sum.inl k,rfl⟩
  have hr : Subgroup.closure (Set.range b) ≤ S.comap right := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨k,rfl⟩
    exact Subgroup.subset_closure ⟨Sum.inr k,rfl⟩
  rw [ha] at hl
  rw [hb] at hr
  apply S.eq_top_iff'.mpr
  rintro ⟨x,y⟩
  have hx : (x,(1:H)) ∈ S := hl (Subgroup.mem_top x)
  have hy : ((1:G),y) ∈ S := hr (Subgroup.mem_top y)
  simpa using S.mul_mem hx hy

private theorem of_slow
    (h : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (π : G →* (E ≃ₗᵢ[ℂ] E)) (v : ℕ → E),
      (∀ g, Tendsto (fun n => ‖π g (v n) - v n‖) atTop (𝓝 0)) →
      ∀ g, g ∈ slow π v) : Property G ⊤ := by
  intro E _ _ _ π v hu hv
  by_contra hn
  have far (n : ℕ) : ∃ g, 1/2 < ‖π g (v n) - v n‖ := by
    by_contra! hb
    have hk := Internal.project_mem π (v n) (Metric.closedBall (v n) (1/2))
      Metric.isClosed_closedBall (convex_closedBall _ _) (fun g => by
        rw [Metric.mem_closedBall,dist_eq_norm]
        exact hb g)
    refine hn ⟨Internal.project π (v n),?_,Internal.project_fixed π _⟩
    intro hz
    rw [hz,Metric.mem_closedBall,dist_eq_norm,zero_sub,norm_neg,hu] at hk
    norm_num at hk
  choose g hg using far
  have ht : Tendsto (fun n => ‖π (g n) (v n) - v n‖) atTop (𝓝 0) := h E π v hv g
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)).exists
  exact not_lt_of_ge hn.le (hg n)

theorem product_property (hg : Property G ⊤) (hh : Property H ⊤) : Property (G × H) ⊤ := by
  apply of_slow
  intro E _ _ _ π v hv f
  have h₁ : (fun n => ((f n).1,(1:H))) ∈ slow π v :=
    UniformT.uniform (E := fun _ => E) hg (fun _ => π.comp left) v
      (fun g => hv (g,1)) (fun n => (f n).1)
  have h₂ : (fun n => ((1:G),(f n).2)) ∈ slow π v :=
    UniformT.uniform (E := fun _ => E) hh (fun _ => π.comp right) v
      (fun g => hv (1,g)) (fun n => (f n).2)
  have he : (fun n => ((f n).1,(1:H))) * (fun n => ((1:G),(f n).2)) = f := by
    funext n
    simp
  rw [←he]
  exact (slow π v).mul_mem h₁ h₂

def position (i : I) : G →* (I → G) where
  toFun g j := if j = i then g else 1
  map_one' := by funext j; simp
  map_mul' g h := by funext j; by_cases e : j = i <;> simp [e]

theorem copies [Fintype I] (hg : Property G ⊤) : Property (I → G) ⊤ := by
  apply of_slow
  intro E _ _ _ π v hv f
  have hm (i : I) : (fun n => position i (f n i)) ∈ slow π v :=
    UniformT.uniform (E := fun _ => E) hg (fun _ => π.comp (position i)) v
      (fun g => hv (position i g)) (fun n => f n i)
  have h (s : Finset I) : (fun n i => if i ∈ s then f n i else 1) ∈ slow π v := by
    induction s using Finset.induction_on with
    | empty => simpa using (slow π v).one_mem
    | @insert i s hi ih =>
      have he : (fun n j => if j ∈ insert i s then f n j else 1) =
          (fun n => position i (f n i)) * (fun n j => if j ∈ s then f n j else 1) := by
        funext n j
        by_cases hj : j = i
        · subst j
          simp [position,hi]
        simp [position,hj]
      rw [he]
      exact (slow π v).mul_mem (hm i) ih
  simpa using h Finset.univ

theorem quotient_property (hg : Property G ⊤) (f : G →* H) (hf : Function.Surjective f) :
    Property H ⊤ := by
  intro E _ _ _ π v hu hv
  obtain ⟨x,hx,hfix⟩ := hg E (π.comp f) v hu (fun g => hv (f g))
  refine ⟨x,hx,fun y _ => ?_⟩
  obtain ⟨g,rfl⟩ := hf y
  exact hfix g (Subgroup.mem_top _)

theorem joint_property [Fintype I] (hg : Property G ⊤) (f : (I → G) →* H)
    (hf : Function.Surjective f) : Property H ⊤ :=
  quotient_property (copies hg) f hf

variable {d k : ℕ}

theorem external_generates (hd : 2 ≤ d) (r : ℕ) :
    Subgroup.closure (Set.range (productGen (chartGen (unitShears d) r) Draw.choose)) = ⊤ :=
  productGen_closure _ (chart_all hd r) _ Draw.choose_generates

theorem external_property (hd : 2 ≤ d) (r : ℕ)
    (h : Property (SL d) ⊤) (he : Property Draw.Gamma ⊤) :
    Property (Block d r × Draw.Gamma) ⊤ := product_property (chart hd h r) he

theorem tag_chart_generates (hk : 3 ≤ k) (hd : 2 ≤ d) (r : ℕ) :
    Subgroup.closure (Set.range (TagPart.tagGen k
      (TagPart.ringGen (chartGen (unitShears d) r)))) = ⊤ :=
  TagPart.groupRing_generates hk _ (chart_all hd r)

theorem tag_external_generates (hk : 3 ≤ k) (hd : 2 ≤ d) (r : ℕ) :
    Subgroup.closure (Set.range (TagPart.tagGen k
      (TagPart.ringGen (productGen (chartGen (unitShears d) r) Draw.choose)))) = ⊤ :=
  TagPart.groupRing_generates hk _ (external_generates hd r)

end LinearTest.Levi
