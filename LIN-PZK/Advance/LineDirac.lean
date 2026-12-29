import Advance.LineReduction

/-! # Specializing the tested law to a varying external query -/
noncomputable section
namespace LinearTest.Path
open Matrix Finset Equiv Filter Atom Draw Expand Test
open scoped Matrix Classical Topology BigOperators
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

def unitLaw {F : Type} (a x : F) : ℝ := if a = x then 1 else 0

theorem unitLaw_sum {F : Type} [Fintype F] (a : F) : ∑ x, unitLaw a x = 1 := by
  simp [unitLaw]

theorem unitLaw_nonneg {F : Type} (a x : F) : 0 ≤ unitLaw a x := by
  unfold unitLaw
  split <;> norm_num

theorem unitLaw_limit {F : ℕ → Type} [∀ i, Fintype (F i)] (a : ∀ i, F i)
    (f : ∀ i, F i → ℝ)
    (h : Tendsto (fun i => ∑ x, unitLaw (a i) x * f i x) atTop (𝓝 0)) :
    Tendsto (fun i => f i (a i)) atTop (𝓝 0) := by
  exact h.congr' (Eventually.of_forall fun i => by simp [unitLaw,ite_mul])

namespace Network
attribute [local instance high] pointDecEq
variable {r k p L : ℕ} [Fact p.Prime] {O : Type} {P : ℕ → Plan r k O}
    {D : Plan.Presentation P L} {l : Filter ℕ} {R : Plan.Presentation.MatrixData P p}
    {S : ∀ i, (P i).Points p} {d : ℕ → ℝ}
    {Γ I C J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {T : Tower a h (fun i => Pt (S i).dim) l} {δ η : ℕ → ℝ}
    {U : ∀ i, C → Perm (Pt (S i).dim)}
    (N : Network T U δ) (hG : Regulated N.G η) (z : ∀ i, J → Perm (Pt (S i).dim))
    {u : ℕ → ℕ} {ε : ℕ → ℝ} (R' : N.Sheet hG z u ε)


theorem sign_readout (hs : D.Readout R l S d) (he : ∀ i, 0 < ε i)
    (ht : Tendsto ε atTop (𝓝 0)) (hr : Tendsto u atTop l) (w : Gamma → W C)
    (hy : ∀ g ∈ Set.range Draw.choose, Tendsto (fun i => Hamming.d
      (execute U (w g) i) ((S i).external (reduction (P i).m g))) l (𝓝 0))
    (s : ∀ i, unitaryGroup (N.Extended hG z R' i) ℂ)
    (hm : ∀ i, (s i).val ∈ N.algebraAt hG z R' i)
    (hh : ∀ i, (s i).val.IsHermitian)
    (g : ∀ i, GroupAt (P (u i)).m) :
    ∃ M : ∀ i, Matrix (N.Extended hG z R' i) (N.Extended hG z R' i) ℂ,
      (∀ i, M i ∈ N.algebraAt hG z R' i) ∧
      Tendsto (fun i => Internal.delta
        (pointUnitary (Store.move _ (R' i) ((S (u i)).external (g i))) * s i *
         (pointUnitary (Store.move _ (R' i) ((S (u i)).external (g i))))⁻¹).val
        (M i)^2) atTop (𝓝 0) := by
  have hp := N.corrected_readout hG z R' hs he ht hr w hy (fun i => unitLaw (g i))
    (fun _ => unitLaw_nonneg _) (fun _ => unitLaw_sum _)
  obtain ⟨M,hM,ht⟩ := hp.1 s hm hh
  exact ⟨fun i => M i (g i),fun i => hM i _,unitLaw_limit g _ ht⟩

theorem comm_readout (hs : D.Readout R l S d) (he : ∀ i, 0 < ε i)
    (ht : Tendsto ε atTop (𝓝 0)) (hr : Tendsto u atTop l) (w : Gamma → W C)
    (hy : ∀ g ∈ Set.range Draw.choose, Tendsto (fun i => Hamming.d
      (execute U (w g) i) ((S i).external (reduction (P i).m g))) l (𝓝 0))
    (K : ∀ i, unitaryGroup (N.Extended hG z R' i) ℂ)
    (hc : ∀ g ∈ Set.range Draw.choose, Tendsto (fun i => HS.dist₂
          (N.matrixWord hG z R' (w g) i * K i)
          (K i * N.matrixWord hG z R' (w g) i)) atTop (𝓝 0))
    (g : ∀ i, GroupAt (P (u i)).m) :
    Tendsto (fun i => HS.dist₂
      (pointUnitary (Store.move _ (R' i) ((S (u i)).external (g i))) * K i)
      (K i * pointUnitary (Store.move _ (R' i) ((S (u i)).external (g i))))^2)
      atTop (𝓝 0) := by
  have hp := N.corrected_readout hG z R' hs he ht hr w hy (fun i => unitLaw (g i))
    (fun _ => unitLaw_nonneg _) (fun _ => unitLaw_sum _)
  exact unitLaw_limit g _ (hp.2 K hc)

end Network
end LinearTest.Path
