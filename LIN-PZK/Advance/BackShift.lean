import Advance.BackCover
/-! Approximate comparison of the *original* global permutations to
the exact shifts used by the decoder. -/
noncomputable section
namespace LinearTest.Expand
open PanelRepair Filter Finset ExpanderMass Pruning Equiv Repair BitGame
open scoped BigOperators Topology Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 360000
open LinearTest.Repair (ind ind_mem)
namespace Ready
variable {J I : Type} [Fintype I] {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    {ε : ℕ → ℝ} {σ : ∀ i, I → Perm (X i)}
    {M : ∀ i, Marks J I (X i) (σ i) (ε i)} {h : ℝ} {k : ℕ}
    (D : Ready M h k) {p : ℕ} [Fact p.Prime]
    (S : ∀ n, Slice ↥(D.Y n) (M (n+k)).A p)
    {c : ℝ} (hv : ∀ n, (S n).Valid (D.act n) c)
    (ht : Tendsto (fun n => (S n).retained) atTop (𝓝 1))

variable {Ω : ℕ → Type} (v : ∀ n, X (n+k) → Ω n)
    (g : ∀ n, Fin (S n).size → ZMod p)

def chart (n : ℕ) := (S n).decode (v n ∘ D.toOld n) (g n)

include hv ht in
theorem shift_limit (V : ∀ n, Ω n → Ω n) (a : ∀ n, (M (n+k)).A)
    (ha : Tendsto (fun n => density {x : X (n+k) |
      ¬∃ (hx : D.e n x ∈ D.Y n) (y : X (n+k)), V n (v n x) = v n y ∧
          ((D.act n).act (a n) ⟨D.e n x,hx⟩).val = D.e n y}) atTop (𝓝 0)) :
    Tendsto (fun n => (Character.ham (V n ∘ (D.chart S v g n).link)
      ((D.chart S v g n).link ∘ (D.chart S v g n).τ (a n)):ℝ) / (D.chart S v g n).size)
        atTop (𝓝 0) := by
  let E := fun n => {z : D.Z n | ∀ hz : z ∈ D.Y n,
    V n (v n (back (D.e n) z)) ≠ v n (D.toOld n ((D.act n).act (a n) ⟨z,hz⟩))}
  have he : Tendsto (fun n => density ((D.e n) ⁻¹' E n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => density_nonneg _) (fun n => Decomp.mono ?_) ha
    rintro x hx ⟨hz,y,hy,hy'⟩
    apply hx hz
    change V n (v n (back _ _)) = v n (back (D.e n) (((D.act n).act _ _).val))
    rw [hy', back_inv,back_inv,hy]
  apply (D.small_event S hv ht E he).congr'
  filter_upwards with n
  rw [LinearTest.Repair.Cover.ham_avg]
  refine expect_congr rfl fun i _ => ?_
  change ind (∀ hz : ((S n).link i).val ∈ D.Y n,
    V n (v n (D.toOld n ((S n).link i))) ≠
      v n (D.toOld n ((D.act n).act (a n) ⟨((S n).link i).val,hz⟩))) =
      ind (V n (v n (D.toOld n ((S n).link i))) ≠
        v n (D.toOld n ((S n).link ((S n).τ (a n) i))))
  rw [(hv n).equiv]
  exact congrArg ind (propext ⟨fun h => h ((S n).link i).property,fun h _ => h⟩)

end Ready
end LinearTest.Expand
