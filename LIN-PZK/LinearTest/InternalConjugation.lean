import LinearTest.InternalTrace

/-! # The conjugation representation on the normalized trace Hilbert space

No coordinate lift of the group representation is postulated. Only
multiplication in normalized Hilbert–Schmidt distance along the ultrafilter
is required.
-/
noncomputable section
namespace LinearTest.Internal
open Matrix Adjoint Center Filter UniformSpace
open scoped Matrix Topology InnerProductSpace
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

section Extension
variable {E : Type} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

def extend (f : E →ₗᵢ[ℂ] E) : Completion E →ₗᵢ[ℂ] Completion E where
  toFun := Completion.map f
  map_add' x y := by
    induction x,y using Completion.induction_on₂ with
    | hp => exact isClosed_eq (Completion.continuous_map.comp
        (continuous_fst.add continuous_snd)) ((Completion.continuous_map.comp continuous_fst).add
        (Completion.continuous_map.comp continuous_snd))
    | ih x y =>
      rw [← Completion.coe_add, Completion.map_coe f.isometry.uniformContinuous,
        Completion.map_coe f.isometry.uniformContinuous, Completion.map_coe f.isometry.uniformContinuous,
        map_add,Completion.coe_add]
  map_smul' a x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (Completion.continuous_map.comp
        (continuous_const.smul continuous_id)) (continuous_const.smul Completion.continuous_map)
    | ih x =>
      rw [← Completion.coe_smul,Completion.map_coe f.isometry.uniformContinuous,
        Completion.map_coe f.isometry.uniformContinuous,map_smul,Completion.coe_smul]
      rfl
  norm_map' x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq Completion.continuous_map.norm continuous_norm
    | ih x =>
      change ‖Completion.map f (x : Completion E)‖ = _
      rw [Completion.map_coe f.isometry.uniformContinuous, Completion.norm_coe,
        Completion.norm_coe,f.norm_map]

theorem extend_coe (f : E →ₗᵢ[ℂ] E) (x : E) :
    extend f (x : Completion E) = (f x : Completion E) :=
  Completion.map_coe f.isometry.uniformContinuous x

end Extension

variable {U : Ultrafilter ℕ} {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

theorem opBound_act {n : Type} [Fintype n] [DecidableEq n] (u : unitaryGroup n ℂ)
    {A : Matrix n n ℂ} {R : ℝ} (ha : OpBound A R) : OpBound (act u A) R := by
  intro Y
  simp only [act,Matrix.mul_assoc,HS.left]
  simpa only [HS.left] using ha ((u⁻¹).val * Y)

def conjSeq (u : ∀ i, unitaryGroup (X i) ℂ) (A : Seq U X) : Seq U X :=
  ⟨fun i => act (u i) (A.val i),by
    obtain ⟨R,hr,ha⟩ := A.property
    exact ⟨R,hr,fun i => opBound_act (u i) (ha i)⟩⟩

omit [∀ i, DecidableEq (X i)] in
@[ext] theorem Seq.ext (A B : Seq U X) (h : ∀ i, A.val i = B.val i) : A = B :=
  Subtype.ext (funext h)

theorem conjSeq_val (u : ∀ i, unitaryGroup (X i) ℂ) (A : Seq U X) (i : ℕ) :
    (conjSeq u A).val i = act (u i) (A.val i) := rfl

def conjIso (U : Ultrafilter ℕ) (u : ∀ i, unitaryGroup (X i) ℂ) :
    Seq U X →ₗᵢ[ℂ] Seq U X where
  toFun := conjSeq u
  map_add' A B := by
    apply Seq.ext
    intro i
    change (u i).val * (A.val i + B.val i) * ((u i)⁻¹).val = _
    rw [Matrix.mul_add,Matrix.add_mul]
    rfl
  map_smul' z A := by
    apply Seq.ext
    intro i
    change (u i).val * (z • A.val i) * ((u i)⁻¹).val = _
    rw [Matrix.mul_smul,Matrix.smul_mul]
    rfl
  norm_map' A := by
    apply tendsto_nhds_unique (tendsto_norm (conjSeq u A))
    simpa only [conjSeq_val, act, HS.right, HS.left] using tendsto_norm A

def conjMap (U : Ultrafilter ℕ) (u : ∀ i, unitaryGroup (X i) ℂ) :
    Space U X →ₗᵢ[ℂ] Space U X := extend (conjIso U u)

theorem conjMap_coe (u : ∀ i, unitaryGroup (X i) ℂ) (A : Seq U X) :
    conjMap U u (A : Space U X) = (conjSeq u A : Space U X) :=
  extend_coe (conjIso U u) A

theorem conjMap_mul (u v : ∀ i, unitaryGroup (X i) ℂ) (x : Space U X) :
    conjMap U (fun i => u i * v i) x = conjMap U u (conjMap U v x) := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq (conjMap U (fun i => u i * v i)).continuous
      ((conjMap U u).continuous.comp (conjMap U v).continuous)
  | ih A =>
    rw [conjMap_coe,conjMap_coe,conjMap_coe]
    congr 1
    exact Seq.ext _ _ (fun i => act_mul (u i) (v i) (A.val i))

theorem act_dist {n : Type} [Fintype n] [DecidableEq n] (u v : unitaryGroup n ℂ)
    {A : Matrix n n ℂ} {R : ℝ} (ha : OpBound A R) :
    ‖act u A - act v A‖ ≤ 2 * R * ‖u.val - v.val‖ := by
  have he : ‖(u⁻¹).val - (v⁻¹).val‖ = ‖u.val - v.val‖ := by
    change ‖u.valᴴ - v.valᴴ‖ = _
    rw [← conjTranspose_sub, frobenius_norm_conjTranspose]
  rw [mul_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub (act u A)
    (v.val * A * (u⁻¹).val) (act v A)).trans ?_
  rw [act,act,← Matrix.sub_mul,← Matrix.sub_mul,HS.right,
    ← Matrix.mul_sub,Matrix.mul_assoc,HS.left,two_mul]
  exact add_le_add (ha.right _) ((ha _).trans_eq (congrArg (R * ·) he))

theorem conjMap_congr {u v : ∀ i, unitaryGroup (X i) ℂ}
    (h : Tendsto (fun i => HS.dist₂ (u i) (v i)) (U : Filter ℕ) (𝓝 0)) (x : Space U X) :
    conjMap U u x = conjMap U v x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (conjMap U u).continuous (conjMap U v).continuous
  | ih A =>
    rw [conjMap_coe,conjMap_coe,coe_eq_iff]
    obtain ⟨R,_,ha⟩ := A.property
    have ht := h.const_mul (2*R)
    rw [mul_zero] at ht
    refine squeeze_zero (fun i => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_ ht
    intro i
    rw [HS.dist₂,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (act_dist (u i) (v i) (ha i)) (Real.sqrt_nonneg _)

variable {G : Type} [Group G] {ρ : G → ∀ i, unitaryGroup (X i) ℂ}

def Multiplicative (U : Ultrafilter ℕ) (ρ : G → ∀ i, unitaryGroup (X i) ℂ) : Prop :=
  ∀ g h, Tendsto (fun i => HS.dist₂ (ρ (g*h) i) (ρ g i * ρ h i)) (U : Filter ℕ) (𝓝 0)

theorem Multiplicative.mul (h : Multiplicative U ρ) (a b : G) (x : Space U X) :
    conjMap U (ρ (a*b)) x = conjMap U (ρ a) (conjMap U (ρ b) x) :=
  (conjMap_congr (v := fun i => ρ a i * ρ b i) (h a b) x).trans (conjMap_mul _ _ x)

theorem Multiplicative.one (h : Multiplicative U ρ) (x : Space U X) :
    conjMap U (ρ 1) x = x := by
  apply (conjMap U (ρ 1)).injective
  rw [← h.mul, one_mul]

def equiv (h : Multiplicative U ρ) (a : G) : Space U X ≃ₗᵢ[ℂ] Space U X where
  toFun := conjMap U (ρ a)
  invFun := conjMap U (ρ a⁻¹)
  left_inv x := by rw [← h.mul,inv_mul_cancel,h.one]
  right_inv x := by rw [← h.mul,mul_inv_cancel,h.one]
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' := (conjMap U (ρ a)).norm_map

def action (h : Multiplicative U ρ) : G →* (Space U X ≃ₗᵢ[ℂ] Space U X) where
  toFun := equiv h
  map_one' := LinearIsometryEquiv.ext (h.one)
  map_mul' a b := LinearIsometryEquiv.ext (h.mul a b)

theorem action_coe (h : Multiplicative U ρ) (g : G) (A : Seq U X) :
    action h g (A : Space U X) = (conjSeq (ρ g) A : Space U X) :=
  conjMap_coe _ _

end LinearTest.Internal
