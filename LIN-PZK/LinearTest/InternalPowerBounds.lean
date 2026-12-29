import LinearTest.InternalRounding

/-! # Power-map estimates on the full operator unit ball

These are the simultaneous estimates for contractions preceding (2.9)
in the projection-improvement argument of Alekseev, Liu and Thom.
The error is chosen for all contractions at a coordinate.
-/
noncomputable section
namespace LinearTest.Internal
open Matrix Adjoint Filter Center Finset
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {J n : Type} [Fintype J] [Fintype n] [DecidableEq n]

def normalizedEnergy (v : J → unitaryGroup n ℂ) (A : Matrix n n ℂ) :=
  1 / (4 * Fintype.card J) * energy v A

theorem normalizedEnergy_nonneg (v : J → unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    0 ≤ normalizedEnergy v A :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

variable [Nonempty J]

theorem normalizedEnergy_eq (v : J → unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    normalizedEnergy v A = Cheeger.energy (lazyMatrix v) A / Fintype.card n := by
  rw [lazy_energy_matrix,expect_eq_sum_div_card,card_univ,normalizedEnergy,energy]
  simp only [move,delta,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),← Finset.sum_div]
  ring

omit [DecidableEq n] in
theorem delta_unit (A B : Matrix n n ℂ) (ha : OpBound A 1) (hb : OpBound B 1) :
    delta A B ≤ 2 := by
  have ha' := norm_scaled_le zero_le_one ha
  have hb' := norm_scaled_le zero_le_one hb
  rw [norm_scaled] at ha' hb'
  unfold delta
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [add_div]
  linarith only [ha',hb']

theorem normalizedEnergy_le (v : J → unitaryGroup n ℂ) (A : Matrix n n ℂ) (ha : OpBound A 1) :
    normalizedEnergy v A ≤ 1 := by
  have hm (j : J) : move (v j) A ≤ 2 := by
    have hb := norm_scaled_le zero_le_one ha
    rw [norm_scaled] at hb
    unfold move delta
    refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [HS.left,HS.right,add_div]
    linarith only [hb]
  have he : energy v A ≤ ∑ _ : J, (2:ℝ)^2 := sum_le_sum (fun j _ =>
    pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (hm j) _)
  rw [sum_const,card_univ,nsmul_eq_mul] at he
  rw [normalizedEnergy,one_div,inv_mul_le_iff₀ (by positivity)]
  linarith only [he]

private theorem error_schedule {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    (P : ℕ → ℝ → Prop) (big : ∀ i, P i 2)
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter ℕ), P i ε) :
    ∃ β : ℕ → ℝ, (∀ i, 0 < β i) ∧ Tendsto β (U : Filter ℕ) (𝓝 0) ∧ ∀ i, P i (β i) := by
  classical
  let r (m : ℕ) := 1/((m:ℝ)+1)
  have hr (m : ℕ) : 0 < r m := by unfold r; positivity
  let Q (i m : ℕ) := P i (r m)
  let L (i : ℕ) := Nat.findGreatest (Q i) i
  have he (m : ℕ) : ∀ᶠ i in (U : Filter ℕ), P i (r (L i)) ∧ m ≤ L i := by
    filter_upwards [small _ (hr m),hu (eventually_ge_atTop m)] with i hi hmi
    exact ⟨Nat.findGreatest_spec (P:=Q i) hmi hi,Nat.le_findGreatest (P:=Q i) hmi hi⟩
  have hl : Tendsto L (U : Filter ℕ) atTop := tendsto_atTop.mpr fun m =>
    (he m).mono fun _ h => h.2
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun i => if P i (r (L i)) then r (L i) else 2,fun i => ?_,?_,fun i => ?_⟩
  · dsimp only
    split
    · exact hr _
    · norm_num
  · exact (ht.comp hl).congr' ((he 0).mono fun i hi => (if_pos hi.1).symm)
  · dsimp only
    split
    · assumption
    · exact big i

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {U : Ultrafilter ℕ} {u : J → ∀ i, unitaryGroup (X i) ℂ} {P : Equations J}

def PowerBounds (v : J → unitaryGroup n ℂ) (a : ℕ) (κ β : ℝ) : Prop :=
  ∀ A, OpBound A 1 →
    delta A ((lazyMatrix v ^ a) A) ≤ Real.sqrt (normalizedEnergy v A) / Real.sqrt κ + β ∧
    normalizedEnergy v ((lazyMatrix v ^ a) A) ≤ β^2

theorem Solves.power_bounds (h : Solves (U : Filter ℕ) u P)
    (hu : (U : Filter ℕ) ≤ atTop) (hT : RelativeT.Property (Presented P) ⊤) :
    ∃ (κ : ℝ) (L : ℕ → ℕ), 0 < κ ∧ Tendsto L (U : Filter ℕ) atTop ∧
    ∀ b : ℕ → ℕ, Tendsto b (U : Filter ℕ) atTop → (∀ᶠ i in (U : Filter ℕ), b i ≤ L i) →
    ∃ β : ℕ → ℝ, (∀ i, 0 < β i) ∧ Tendsto β (U : Filter ℕ) (𝓝 0) ∧
      ∀ i, PowerBounds (fun j => u j i) (b i) κ (β i) := by
  obtain ⟨k,hk,hg⟩ := h.energy hT
  obtain ⟨L,hL,hp⟩ := h.slow_powers hu hT
  let κ := k^2 / (4 * Fintype.card J)
  have hκ : 0 < κ := by unfold κ; positivity
  refine ⟨κ,L,hκ,hL,fun b hb hb' => ?_⟩
  apply error_schedule hu (fun i ε => PowerBounds (fun j => u j i) (b i) κ ε)
  · intro i A ha
    exact ⟨(delta_unit _ _ ha (power_bound _ _ ha)).trans (le_add_of_nonneg_left (by positivity)),
      (normalizedEnergy_le _ _ (power_bound _ _ ha)).trans (by norm_num)⟩
  intro ε hε
  unfold PowerBounds
  apply transfer zero_le_one
  intro A _
  let B := powerSeq u b A
  have he : (B : Space U X) = project (action h.multiplicative) (A : Space U X) := hp b hb hb' A
  have hfixed (j : J) : conjMap U (u j) (B : Space U X) = (B : Space U X) := by
    rw [← h.conjugation,he]
    exact project_fixed _ _ _ (Subgroup.mem_top _)
  let E (Z : Seq U X) := (1 / (4 * Fintype.card J)) *
    ∑ j, ‖conjMap U (u j) (Z : Space U X) - (Z : Space U X)‖^2
  have ht (Z : Seq U X) : Tendsto (fun i => normalizedEnergy (fun j => u j i) (Z.val i))
      (U : Filter ℕ) (𝓝 (E Z)) := (tendsto_energy u Z).const_mul _
  have hzero : E B = 0 := by simp [E,hfixed]
  have hh : dist (A : Space U X) (B : Space U X) ≤ Real.sqrt (E A) / Real.sqrt κ := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hκ),mul_comm]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt hκ.le,dist_eq_norm,he]
    exact hg _
  have hh' := (tendsto_dist A B).eventually_lt
    (((ht A).sqrt.div_const (Real.sqrt κ)).add_const ε) (hh.trans_lt (lt_add_of_pos_right _ hε))
  have hz := ht B
  rw [hzero] at hz
  filter_upwards [hh',hz.eventually_le_const (pow_pos hε 2)] with i hi hi'
  exact ⟨hi.le,hi'⟩

section Product
variable {v : J → unitaryGroup n ℂ} {A B : Matrix n n ℂ} {a : ℕ} {κ β : ℝ}

theorem PowerBounds.idempotence (h : PowerBounds v a κ β) (hb : 0 ≤ β)
    (ha : OpBound A 1) :
    delta ((lazyMatrix v ^ a) A) ((lazyMatrix v ^ a) ((lazyMatrix v ^ a) A)) ≤
      β / Real.sqrt κ + β := by
  have he := (h _ ha).2
  refine (h _ (power_bound v a ha)).1.trans (add_le_add ?_ le_rfl)
  exact div_le_div_of_nonneg_right ((Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq hb))
    (Real.sqrt_nonneg _)

private theorem move_product (w : unitaryGroup n ℂ) (ha : OpBound A 1) (hb : OpBound B 1) :
    move w (A * B) ≤ move w A + move w B := by
  unfold move delta
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have he : w.val * (A * B) - A * B * w.val =
      (w.val * A - A * w.val) * B + A * (w.val * B - B * w.val) := by
    rw [Matrix.sub_mul,Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  rw [he]
  simpa only [one_mul] using (norm_add_le ..).trans
    (add_le_add (hb.right (w.val * A - A * w.val)) (ha (w.val * B - B * w.val)))

/-- For any two contractions with small generator commutators, the image
of their product is again a contraction of small energy and remains
close to their product. This is an approximate closure estimate only. -/
theorem PowerBounds.product (h : PowerBounds v a κ β) (he : 0 ≤ β)
    (ha : OpBound A 1) (hb : OpBound B 1) (ha' : A ∈ cut v β) (hb' : B ∈ cut v β) :
    let W := (lazyMatrix v ^ a) (A*B)
    OpBound W 1 ∧ normalizedEnergy v W ≤ β^2 ∧
      delta (A*B) W ≤ β / Real.sqrt κ + β := by
  have ht : OpBound (A * B) 1 := by
    intro Y
    rw [Matrix.mul_assoc]
    simpa only [one_mul] using (ha (B * Y)).trans (mul_le_mul_of_nonneg_left (hb Y) zero_le_one)
  refine ⟨power_bound v a ht,(h _ ht).2,(h _ ht).1.trans ?_⟩
  have hm : energy v (A*B) ≤ ∑ _ : J, (β+β)^2 := by
    apply sum_le_sum
    intro j _
    exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      ((move_product (v j) ha hb).trans (add_le_add (ha' j) (hb' j))) 2
  rw [sum_const,card_univ,nsmul_eq_mul] at hm
  have hn : normalizedEnergy v (A*B) ≤ β^2 := by
    rw [normalizedEnergy,one_div,inv_mul_le_iff₀ (by positivity)]
    exact hm.trans_eq (by ring)
  exact add_le_add (div_le_div_of_nonneg_right
    ((Real.sqrt_le_sqrt hn).trans_eq (Real.sqrt_sq he)) (Real.sqrt_nonneg _)) le_rfl

end Product
end LinearTest.Internal
