import Advance.LineSmall
import Advance.LineAnchor

/-! # Classification of the retained rectangles by high eigenvalues -/
noncomputable section
namespace LinearTest.Internal.Improvement
open Matrix Finset Cheeger Center
open scoped Matrix ComplexOrder
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
variable {n J I : Type} [Fintype n] [DecidableEq n] [Fintype J] [Nonempty J]
  [Fintype I] {P Q R V X Y Z A W : Matrix n n ℂ}
  {F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ μ : ℝ}

variable {E : I → Matrix n n ℂ} {t : Finset I} {r : I → I → Prop}
  {o : I → I} {U W : I → Matrix n n ℂ}


def linked (E : I → Matrix n n ℂ) (t : Finset I)
    (F : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : ℝ) (i j : I) : Prop :=
  i ∈ t ∧ j ∈ t ∧ HighPair F ρ (E i) (E j)

omit [Fintype I] in
theorem linked_refl (hf : Channel F)
    (hE : ∀ i, Projection (E i)) (hn : ∀ i, E i ≠ 0)
    (hb : ∀ i j A, F (E i*A*E j)=E i*F A*E j)
    (hr : 0 ≤ ρ) (i : I) (hi : i ∈ t) :
    linked E t F ρ i i := by
  have h := hb i i 1
  rw [hf.unital,Matrix.mul_one,(hE i).square] at h
  exact ⟨hi,hi,E i,1,(hE i).square,(hE i).square,hn i,by rw [one_smul];exact h,
    sub_le_self _ hr⟩

omit [Fintype I] in
theorem linked_symm (hf : Channel F)
    (hE : ∀ i, Projection (E i)) (i j : I)
    (h : linked E t F ρ i j) : linked E t F ρ j i :=
  ⟨h.2.1,h.1,h.2.2.symm hf (hE i) (hE j)⟩

omit [Fintype I] in
theorem linked_trans (v : J → unitaryGroup n ℂ) (b : ℕ)
    (hr : 0 < ρ) (hs : ρ ≤ 1/1024)
    (hE : ∀ i, Projection (E i)) (hn : ∀ i, 0 < (E i).trace.re)
    (hb : ∀ i j A, (lazyMatrix v ^ b) (E i*A*E j)=E i*(lazyMatrix v ^ b) A*E j)
    (hc : ∀ i j, (E i).trace.re ≤ (E j).trace.re →
      PolarControl (lazyMatrix v ^ b) ρ (E i) (E j))
    (hstrip : ∀ i ∈ t, ∀ j ∈ t, Strip (lazyMatrix v ^ b) ρ (E i) (E j))
    (i j k : I)
    (hij : linked E t (lazyMatrix v ^ b) ρ i j) (hjk : linked E t (lazyMatrix v ^ b) ρ j k) :
    linked E t (lazyMatrix v ^ b) ρ i k := by
  refine ⟨hij.1,hjk.2.1,high_trans v b hr hs (hE i) (hE j) (hE k) (hn i) (hn j) (hn k)
    (hc i j) (hc j i) (hc j k) (hc k j) hij.2.2 hjk.2.2 ?_⟩
  exact unrelated_small (power_channel v b) (hE i) (hb i k) hr.le (hstrip _ hij.1 _ hjk.2.1)

theorem anchor_walk (v : J → unitaryGroup n ℂ) (b : ℕ)
    (hr : 0 < ρ) (hs : ρ ≤ 1/1024)
    (hE : ∀ i, Projection (E i)) (hn : ∀ i, E i ≠ 0)
    (hb : ∀ i j A, (lazyMatrix v ^ b) (E i*A*E j)=E i*(lazyMatrix v ^ b) A*E j)
    (hc : ∀ i j, (E i).trace.re ≤ (E j).trace.re →
      PolarControl (lazyMatrix v ^ b) ρ (E i) (E j))
    (hstrip : ∀ i ∈ t, ∀ j ∈ t, Strip (lazyMatrix v ^ b) ρ (E i) (E j)) :
    ∃ (o : I → I) (U : I → Matrix n n ℂ),
      Anchored E t (lazyMatrix v ^ b) ρ (linked E t (lazyMatrix v ^ b) ρ) o U := by
  have hp (i : I) := zero_lt_one.trans_le ((hE i).tr_ge_one (hn i))
  have hf := power_channel v b
  exact choose_isometries hf (rank_walk_schwarz v b) hr (by linarith only [hs]) hE hp hc
    (linked_refl hf hE hn hb hr.le) (linked_symm hf hE)
    (linked_trans v b hr hs hE hp hb hc hstrip)
    (fun _ _ h => ⟨h.1,h.2.1⟩) (fun _ _ h => h.2.2)

end LinearTest.Internal.Improvement
