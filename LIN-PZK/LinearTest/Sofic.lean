import LinearTest.Cartesian
import LinearTest.Hamming
import LinearTest.SlowPower

/-! # Diagonal amplification with all tracked errors (P §5)

Take G to be the free group on the panel generators. An ultrafilter
selects the limiting quotient. The same exponent works for all words
in its kernel and for all other countably many specified errors. -/
noncomputable section
namespace LinearTest.Sofic
open Finset Filter Equiv Hamming
open scoped Topology Classical

section
variable {X : Type} [Fintype X] [Nonempty X]

theorem agree_eq (σ τ : Perm X) : agree σ τ = 1 - d σ τ := by
  have h := ExpanderMass.density_compl {x | σ x ≠ τ x}
  rw [show ({x | σ x ≠ τ x} : Set X)ᶜ = {x | σ x = τ x} by ext; simp] at h
  unfold agree
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact h

theorem d_pow (σ τ : Perm X) (k : ℕ) :
    d (diagonal X k σ) (diagonal X k τ) = 1 - (1 - d σ τ)^k := by
  have h := agree_pow σ τ k
  rw [agree_eq,agree_eq] at h
  linarith

theorem d_pow_le (σ τ : Perm X) (k : ℕ) :
    d (diagonal X k σ) (diagonal X k τ) ≤ k * d σ τ := by
  rw [d_pow]
  have h : 0 ≤ 1 - d σ τ := sub_nonneg.mpr (d_le_one _ _)
  have ht : 1 - d σ τ ≤ 1 := sub_le_self _ (invariant.nonneg _ _)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih, mul_le_mul_of_nonneg_right (pow_le_one₀ h ht (n := k))
      (invariant.nonneg σ τ)]

end

variable {G : Type} [Group G] {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  (σ : ∀ n, G →* Perm (X n)) (l : Filter ℕ)

omit [∀ n, Nonempty (X n)] in
private theorem limit_mul {g h : G}
    (hg : Tendsto (fun n => d (σ n g) 1) l (𝓝 0))
    (hh : Tendsto (fun n => d (σ n h) 1) l (𝓝 0)) :
    Tendsto (fun n => d (σ n (g*h)) 1) l (𝓝 0) := by
  have ht := hg.add hh
  rw [zero_add] at ht
  apply squeeze_zero (fun n => invariant.nonneg _ _) _ ht
  intro n
  simpa only [map_mul,one_mul] using invariant.mul (σ n g) (σ n h) 1 1

def kernel : Subgroup G where
  carrier := {g | Tendsto (fun n => d (σ n g) 1) l (𝓝 0)}
  one_mem' := by simp only [Set.mem_setOf_eq,map_one,invariant.self]; exact tendsto_const_nhds
  mul_mem' := fun ha hb => limit_mul σ l ha hb
  inv_mem' := by
    intro g hg
    change Tendsto (fun n => d (σ n g⁻¹) 1) l (𝓝 0)
    have hi (n) : d (σ n g⁻¹) 1 = d (σ n g) 1 := by
      simpa only [map_inv,inv_one] using invariant.inv (σ n g) 1
    simp_rw [hi]
    exact hg

omit [∀ n, Nonempty (X n)] in
theorem normal : (kernel σ l).Normal := by
  constructor
  intro g hg h
  change Tendsto (fun n => d (σ n (h*g*h⁻¹)) 1) l (𝓝 0)
  have he (n) : d (σ n (h*g*h⁻¹)) 1 = d (σ n g) 1 := by
    rw [map_mul,map_mul,map_inv,← invariant.right (σ n h),inv_mul_cancel_right,one_mul]
    simpa only [mul_one] using invariant.left (σ n h) (σ n g) 1
  simp_rw [he]
  exact hg

omit [∀ n, Nonempty (X n)] in
theorem away (U : Ultrafilter ℕ) (g : G) (h : g ∉ kernel σ U) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ᶠ n in (U : Filter ℕ), 1 - d (σ n g) 1 ≤ c := by
  have hm : ∃ a : ℝ, 0 < a ∧ ¬∀ᶠ n in (U : Filter ℕ), d (σ n g) 1 < a := by
    by_contra! he
    exact h (tendsto_order.mpr ⟨fun a ha => Eventually.of_forall
      (fun n => ha.trans_le (invariant.nonneg _ _)), fun a ha => by simpa using he a ha⟩)
  obtain ⟨a,ha,ht⟩ := hm
  refine ⟨max 0 (1-a),le_max_left ..,max_lt (by norm_num) (by linarith),?_⟩
  filter_upwards [Ultrafilter.eventually_not.mpr ht] with n hn
  exact (sub_le_sub_left (le_of_not_gt hn) _).trans (le_max_right ..)

theorem amplify [Countable G] {J : Type} [Countable J] (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) (ε : J → ℕ → ℝ)
    (hε : ∀ j, Tendsto (ε j) (U : Filter ℕ) (𝓝 0)) :
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r (U : Filter ℕ) atTop ∧
      (∀ j, Tendsto (fun n => (r n:ℝ) * ε j n) (U : Filter ℕ) (𝓝 0)) ∧
      (∀ g ∈ kernel σ U, Tendsto (fun n => d (diagonal (X n) (r n) (σ n g)) 1)
        (U : Filter ℕ) (𝓝 0)) ∧
      (∀ g, g ∉ kernel σ U → Tendsto (fun n => d (diagonal (X n) (r n) (σ n g)) 1)
        (U : Filter ℕ) (𝓝 1)) := by
  let E := Sum.elim ε (fun g : kernel σ U => fun n => d (σ n g) 1)
  have hE : ∀ j, Tendsto (E j) (U : Filter ℕ) (𝓝 0) := by
    rintro (j|g)
    · exact hε j
    · exact g.2
  obtain ⟨r,hpos,hr,hh⟩ := slow hu E hE
  refine ⟨r,hpos,hr,fun j => hh (.inl j),?_,?_⟩
  · intro g hg
    apply squeeze_zero (fun n => invariant.nonneg _ _) _ (hh (.inr ⟨g,hg⟩))
    intro n
    simpa only [map_one] using d_pow_le (σ n g) 1 (r n)
  intro g hg
  obtain ⟨c,hc,h1,he⟩ := away σ U g hg
  have ht : Tendsto (fun n => (1 - d (σ n g) 1) ^ r n) (U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => pow_nonneg
      (sub_nonneg.mpr (d_le_one _ _)) _) ?_ ((tendsto_pow_atTop_nhds_zero_of_lt_one hc h1).comp hr)
    filter_upwards [he] with n hn
    exact pow_le_pow_left₀ (sub_nonneg.mpr (d_le_one _ _)) hn _
  have hk (n) : d (diagonal (X n) (r n) (σ n g)) 1 = 1 - (1 - d (σ n g) 1) ^ r n := by
    simpa only [map_one] using d_pow (σ n g) 1 (r n)
  simp_rw [hk]
  simpa using ht.const_sub 1

end LinearTest.Sofic
