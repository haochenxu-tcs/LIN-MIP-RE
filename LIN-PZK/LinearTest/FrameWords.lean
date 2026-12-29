import LinearTest.FrameTransfer
import LinearTest.CenterCore

/-!
# Conjugation by structural words (P §2.3, Appendix L)

Here the realization of the relative commutant is an explicit hypothesis.
Vanishing commutators with each fixed generator then suffice, including
for a varying sequence of elements in the coordinate algebras.
-/
noncomputable section
namespace LinearTest.Frame
open Matrix Filter Words
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {l : Filter ℕ} {J : Type}
    {C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ)}
    {Γ : J → ∀ i, unitaryGroup (X i) ℂ}
    {S V W : ∀ i, unitaryGroup (X i) ℂ}

def AsymComm (l : Filter ℕ) (S V : ∀ i, unitaryGroup (X i) ℂ) : Prop :=
  Tendsto (fun i => HS.dist₂ (S i * V i) (V i * S i)) l (𝓝 0)

theorem AsymComm.symm (h : AsymComm l S V) : AsymComm l V S := by
  unfold AsymComm
  simp_rw [HS.invariant.symm (V _ * S _)]
  exact h

private theorem bi_comm_mul {G : Type} [Group G] {d : G → G → ℝ} (hd : BiInvariant d)
    (s v w : G) : d (s * (v * w)) (v * w * s) ≤ d (s * v) (v * s) + d (s * w) (w * s) := by
  have hb := hd.triangle (s * (v * w)) (v * (s * w)) (v * w * s)
  rw [← mul_assoc s,← mul_assoc v s,hd.right,mul_assoc v s,mul_assoc v w,hd.left] at hb
  simpa only [mul_assoc] using hb

private theorem bi_comm_inv {G : Type} [Group G] {d : G → G → ℝ} (hd : BiInvariant d)
    (s v : G) : d (s * v⁻¹) (v⁻¹ * s) = d (s * v) (v * s) := by
  rw [← hd.left v,← hd.right v,mul_assoc v (s * _),mul_inv_cancel_left,
    inv_mul_cancel_right,hd.symm]

theorem AsymComm.mul_right (h : AsymComm l S V) (k : AsymComm l S W) :
    AsymComm l S (fun i => V i * W i) := by
  unfold AsymComm at *
  have ht := h.add k
  rw [zero_add] at ht
  refine squeeze_zero (fun i => HS.invariant.nonneg _ _) (fun i => ?_) ht
  exact bi_comm_mul HS.invariant (S i) (V i) (W i)

theorem AsymComm.inv_right (h : AsymComm l S V) :
    AsymComm l S (fun i => (V i)⁻¹) := by
  unfold AsymComm
  simp only [bi_comm_inv HS.invariant]
  exact h

theorem AsymComm.word_right (h : ∀ j, AsymComm l S (Γ j)) (w : List (J × Bool)) :
    AsymComm l S (fun i => word (Atom.orient (fun j => Γ j i)) w) := by
  induction w with
  | nil =>
    simp only [word,AsymComm,one_mul,mul_one,HS.invariant.self]
    exact tendsto_const_nhds
  | cons a w ih =>
    rcases a with ⟨j,b⟩
    cases b
    · exact (h j).inv_right.mul_right ih
    · exact (h j).mul_right ih

theorem AsymComm.replace_right (h : AsymComm l S V)
    (k : Tendsto (fun i => HS.dist₂ (W i) (V i)) l (𝓝 0)) : AsymComm l S W := by
  unfold AsymComm at *
  have ht := (k.add h).add k
  rw [zero_add,zero_add] at ht
  refine squeeze_zero (fun i => HS.invariant.nonneg _ _) (fun i => ?_) ht
  refine (HS.invariant.triangle _ (V i * S i) _).trans (add_le_add ?_ ?_)
  · simpa only [HS.invariant.left] using
      HS.invariant.triangle (S i * W i) (S i * V i) (V i * S i)
  · rw [HS.invariant.right, HS.invariant.symm]
  
theorem AsymComm.conjugate (h : AsymComm l S (fun i => (V i)⁻¹ * W i * V i)) :
    AsymComm l (fun i => V i * S i * (V i)⁻¹) W := by
  have he (i : ℕ) :
      HS.dist₂ (V i * S i * (V i)⁻¹ * W i) (W i * (V i * S i * (V i)⁻¹)) =
      HS.dist₂ (S i * ((V i)⁻¹ * W i * V i)) ((V i)⁻¹ * W i * V i * S i) := by
    rw [← HS.invariant.left (V i)⁻¹,← HS.invariant.right (V i)]
    congr 1 <;> group
  unfold AsymComm
  simp only [he]
  exact h

def Represents (l : Filter ℕ) (C : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ))
    (Γ : J → ∀ i, unitaryGroup (X i) ℂ) : Prop :=
  ∀ S : ∀ i, unitaryGroup (X i) ℂ,
    Near l C (fun i => (S i).val) ↔ ∀ j, AsymComm l S (Γ j)

def Conjugates (l : Filter ℕ) (Γ : J → ∀ i, unitaryGroup (X i) ℂ)
    (V : ∀ i, unitaryGroup (X i) ℂ) : Prop :=
  ∀ j, ∃ w : List (J × Bool), Tendsto (fun i =>
    HS.dist₂ ((V i)⁻¹ * Γ j i * V i) (word (Atom.orient (fun j => Γ j i)) w)) l (𝓝 0)

theorem exact_near (l : Filter ℕ) (h : ∀ i, (S i).val ∈ C i) :
    Near l C (fun i => (S i).val) := by
  refine ⟨_,h,?_⟩
  simp only [sub_self,norm_zero,zero_div]
  exact tendsto_const_nhds

theorem Represents.conjugated (h : Represents l C Γ) (hv : Conjugates l Γ V)
    (hs : ∀ i, (S i).val ∈ C i) :
    Near l C (fun i => (V i * S i * (V i)⁻¹).val) := by
  apply (h (fun i => V i * S i * (V i)⁻¹)).mpr
  intro j
  obtain ⟨w,hw⟩ := hv j
  exact ((AsymComm.word_right ((h S).mp (exact_near l hs)) w).replace_right hw).conjugate

theorem Near.commutes_center (h : Near l C (fun i => (W i).val))
    (hs : ∀ i, (S i).val ∈ Center.center (C i)) : AsymComm l S W := by
  obtain ⟨B,hB,ht⟩ := h
  have he := ht.add ht
  rw [zero_add] at he
  refine squeeze_zero (fun i => HS.invariant.nonneg _ _) (fun i => ?_) he
  have hc := (Center.mem_center.mp (hs i)).2 (B i) (hB i)
  have hd := norm_sub_le_norm_sub_add_norm_sub ((S i).val * (W i).val)
    ((S i).val * B i) ((W i).val * (S i).val)
  rw [← Matrix.mul_sub,HS.left,hc.eq,← Matrix.sub_mul,HS.right,norm_sub_rev (B i)] at hd
  rw [← add_div]
  exact div_le_div_of_nonneg_right hd (Real.sqrt_nonneg _)

end LinearTest.Frame
