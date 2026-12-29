import LinearTest.InternalSample

/-! # Transfer of the spectral gap to simultaneous finite-dimensional estimates

The matrix to be approximated ranges over an entire operator ball at each
coordinate. No exceptional coordinates depend on that matrix.
-/
noncomputable section
namespace LinearTest.Internal
open Matrix Filter Center Finset
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {J : Type} {n : Type} [Fintype n] [DecidableEq n]

def delta (A B : Matrix n n ℂ) := ‖A-B‖ / Real.sqrt (Fintype.card n : ℝ)

def move (v : unitaryGroup n ℂ) (A : Matrix n n ℂ) :=
  delta (v.val * A) (A * v.val)

def energy [Fintype J] (v : J → unitaryGroup n ℂ) (A : Matrix n n ℂ) :=
  ∑ j, (move (v j) A)^2

def cut (v : J → unitaryGroup n ℂ) (ε : ℝ) : Set (Matrix n n ℂ) :=
  {A | ∀ j, move (v j) A ≤ ε}

/-- Uniform approximation by a commutator sublevel set, at fixed radius. -/
def UniformCut [Fintype J] (v : J → unitaryGroup n ℂ) (k ε R : ℝ) : Prop :=
  ∀ A, OpBound A R → ∃ B, OpBound B R ∧ B ∈ cut v ε ∧
    k^2 * delta A B ^ 2 ≤ energy v A + ε

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {U : Ultrafilter ℕ} {u : J → ∀ i, unitaryGroup (X i) ℂ} {P : Equations J}

theorem tendsto_move (v : ∀ i, unitaryGroup (X i) ℂ) (A : Seq U X) :
    Tendsto (fun i => move (v i) (A.val i)) (U : Filter ℕ)
      (𝓝 ‖conjMap U v (A : Space U X) - (A : Space U X)‖) := by
  rw [conjMap_coe,← dist_eq_norm]
  refine (tendsto_dist (conjSeq v A) A).congr' (Eventually.of_forall fun i => ?_)
  change ‖Adjoint.act (v i) (A.val i) - A.val i‖ / _ = _
  rw [← Adjoint.norm_vec]
  exact congrArg (· / Real.sqrt (Fintype.card (X i) : ℝ)) (Adjoint.norm_move (v i) (A.val i))

theorem tendsto_energy [Fintype J] (u : J → ∀ i, unitaryGroup (X i) ℂ) (A : Seq U X) :
    Tendsto (fun i => energy (fun j => u j i) (A.val i)) (U : Filter ℕ)
      (𝓝 (∑ j, ‖conjMap U (u j) (A : Space U X) - (A : Space U X)‖^2)) :=
  tendsto_finset_sum univ (fun j _ => (tendsto_move (u j) A).pow 2)

omit [∀ i, DecidableEq (X i)] in
theorem transfer {R : ℝ} (hr : 0 ≤ R)
    (p : ∀ i, Matrix (X i) (X i) ℂ → Prop)
    (h : ∀ A : Seq U X, (∀ i, OpBound (A.val i) R) →
      ∀ᶠ i in (U : Filter ℕ), p i (A.val i)) :
    ∀ᶠ i in (U : Filter ℕ), ∀ A, OpBound A R → p i A := by
  classical
  by_contra hbad
  have he (i : ℕ) : ∃ A, OpBound A R ∧ ((∃ B, OpBound B R ∧ ¬ p i B) → ¬ p i A) := by
    by_cases hh : ∃ B, OpBound B R ∧ ¬ p i B
    · obtain ⟨B,hb,hb'⟩ := hh
      exact ⟨B,hb,fun _ => hb'⟩
    · exact ⟨0,fun Y => by simpa using mul_nonneg hr (norm_nonneg Y),fun hb => (hh hb).elim⟩
  choose A ha hb using he
  let B : Seq U X := ⟨A,⟨R,hr,ha⟩⟩
  obtain ⟨i,hi,hi'⟩ := ((Ultrafilter.eventually_not.mpr hbad).and (h B ha)).exists
  apply hi
  intro Z hz
  exact by_contra fun hp => hb i ⟨Z,hz,hp⟩ hi'

variable [Fintype J]

theorem Solves.uniform_cut (h : Solves (U : Filter ℕ) u P)
    (hu : (U : Filter ℕ) ≤ atTop) (hT : RelativeT.Property (Presented P) ⊤) :
    ∃ k : ℝ, 0 < k ∧ ∀ R : ℝ, 0 ≤ R → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in (U : Filter ℕ), UniformCut (fun j => u j i) k ε R := by
  letI : Countable (Presented P) := countable_presented P
  obtain ⟨k,hk,hk'⟩ := generator_energy (action h.multiplicative) hT
    (PresentedGroup.closure_range_of (relators P))
  refine ⟨k,hk,fun R hr ε hε => ?_⟩
  unfold UniformCut
  apply transfer hr
  intro A ha
  obtain ⟨B,hb,he⟩ := project_bounded h.multiplicative hu A ha
  have hmove (j : J) : Tendsto (fun i => move (u j i) (B.val i)) (U : Filter ℕ) (𝓝 0) := by
    apply (conjMap_fixed_iff _ _).mp
    rw [← h.conjugation,he]
    exact project_fixed _ _ _ (Subgroup.mem_top _)
  have hc : ∀ᶠ i in (U : Filter ℕ), B.val i ∈ cut (fun j => u j i) ε := by
    have hh := (eventually_all_finset (univ : Finset J)).mpr
      (fun j _ => (hmove j).eventually_le_const hε)
    exact hh.mono fun i hi j => hi j (mem_univ _)
  have hg : k ^ 2 * dist (A : Space U X) (B : Space U X) ^ 2 ≤
      ∑ j, ‖conjMap U (u j) (A : Space U X) - (A : Space U X)‖ ^ 2 := by
    rw [dist_eq_norm,he]
    simpa only [h.conjugation] using hk' (A : Space U X)
  have ht := (((tendsto_dist A B).pow 2).const_mul (k^2)).eventually_lt
    ((tendsto_energy u A).add_const ε) (hg.trans_lt (lt_add_of_pos_right _ hε))
  filter_upwards [hc,ht] with i hi hi'
  exact ⟨B.val i,hb i,hi,hi'.le⟩

end LinearTest.Internal
