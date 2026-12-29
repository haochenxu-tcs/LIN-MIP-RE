import Advance.UnitSpan

/-! Each corrected corner of the orthogonal projection onto the unit
algebra is precisely the Hilbert–Schmidt projection onto one line.
This also covers the zero directions. -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
  {E : I → Matrix n n ℂ} {t : Finset I}
  {H : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {δ : ℝ}
  {R : I → I → Prop} {W : I → I → Matrix n n ℂ}


omit [DecidableEq n] in
theorem unit_trace_cut {P Q V : Matrix n n ℂ}
    (hp : Projection P) (hq : Projection Q) (hl : P*V=V) (hr : V*Q=V)
    (A : Matrix n n ℂ) :
    (Vᴴ * (P*A*Q)).trace = (Vᴴ*A).trace := by
  have hl' : Vᴴ*P=Vᴴ := by
    simpa only [conjTranspose_mul,hp.herm] using congrArg conjTranspose hl
  have hr' : Q*Vᴴ=Vᴴ := by
    simpa only [conjTranspose_mul,hq.herm] using congrArg conjTranspose hr
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hl',trace_mul_comm _ Q,
    ← Matrix.mul_assoc,hr']

theorem unit_trace_expectation (C : Subalgebra ℂ (Matrix n n ℂ))
    {V : Matrix n n ℂ} (hv : V ∈ C) (A : Matrix n n ℂ) :
    (Vᴴ*A).trace = (Vᴴ * matrixExpectation C A).trace := by
  have h := congrArg star (expectation_orthogonal C A V hv)
  rwa [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,star_zero,
    Matrix.mul_sub,trace_sub,sub_eq_zero] at h

omit [DecidableEq n] in
theorem unit_to_line {V X Y : Matrix n n ℂ} (htr : (Vᴴ * X).trace = (Vᴴ * Y).trace)
    (he : ∃ c : ℂ, Y = c • V) : Y = lineProjection V X := by
  obtain ⟨c,rfl⟩ := he
  by_cases hv : V=0
  · simp [hv,lineProjection]
  have ht : (Vᴴ*V).trace ≠ 0 := by
    intro hh
    have hn := pow_pos (norm_pos_iff.mpr hv) 2
    rw [HS.sq_trace,hh,Complex.zero_re] at hn
    exact (lt_irrefl _) hn
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul] at htr
  rw [lineProjection,htr,mul_div_cancel_right₀ _ ht]

namespace InexactUnits
variable (h : InexactUnits E t H δ R W)
  (ho : ∀ i j, i ≠ j → E i * E j = 0)

theorem entry_scalar {A : Matrix n n ℂ} (ha : A ∈ h.algebra ho) (i j : I) :
    ∃ c : ℂ, W i i * A * W j j = c • W i j := by
  change A ∈ Submodule.span ℂ (unitSet W) at ha
  induction ha using Submodule.span_induction with
  | mem X hx =>
    rcases hx with rfl|⟨k,l,rfl⟩
    · rw [Matrix.mul_one]
      by_cases hij : i=j
      · subst j; exact ⟨1,by rw [(h.diag_proj i).square,one_smul]⟩
      · exact ⟨0,by rw [h.diag_disjoint ho i j hij,zero_smul]⟩
    by_cases hik : i=k
    · subst k
      rw [h.support_left]
      by_cases hlj : l=j
      · subst l;exact ⟨1,by rw [h.support_right,one_smul]⟩
      · exact ⟨0,by rw [h.orth ho i l j j hlj,zero_smul]⟩
    · exact ⟨0,by rw [h.orth ho i i k l hik,Matrix.zero_mul,zero_smul]⟩
  | zero => exact ⟨0,by simp⟩
  | add X Y _ _ hX hY =>
    obtain ⟨c,hc⟩ := hX
    obtain ⟨d,hd⟩ := hY
    exact ⟨c+d,by rw [Matrix.mul_add,Matrix.add_mul,hc,hd,add_smul]⟩
  | smul a X _ hX =>
    obtain ⟨c,hc⟩ := hX
    exact ⟨a*c,by rw [Matrix.mul_smul,Matrix.smul_mul,hc,smul_smul]⟩

theorem expectation_entry (he : ∀ i, Projection (E i)) (i j : I) (A : Matrix n n ℂ) :
    W i i * matrixExpectation (h.algebra ho) A * W j j =
      lineProjection (W i j) (E i*A*E j) := by
  apply unit_to_line _ (h.entry_scalar ho (expectation_mem _ A) i j)
  rw [unit_trace_cut (he i) (he j) (h.left i j) (h.right i j),
    unit_trace_cut (h.diag_proj i) (h.diag_proj j) (h.support_left i j) (h.support_right i j)]
  exact unit_trace_expectation _ (h.unit_mem ho i j) A

end InexactUnits

end LinearTest.Internal.Improvement
