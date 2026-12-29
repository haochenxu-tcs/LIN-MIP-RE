import Advance.AcrossShift
import Advance.PathRound

/-! # The selected center isomorphism intertwines the repaired free actions

The two label groups are allowed to vary with the index. All permutations
of the old space, and all their label comparisons, refer to the very same
subsequence. The maps on the center are induced by the canonical best
transport, without a new correspondence chosen after restriction. -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass ChartsRecovery PanelRepair Expand
open scoped Classical Topology
set_option maxHeartbeats 470000

variable {X Y Z T : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]
    {e : ∀ i, X i ↪ Z i} {f : ∀ i, Y i ↪ Z i} {U : ∀ i, Perm (Z i)}
    {L : ∀ i, Slot (X i)} {F : ∀ i, Slot (Y i)}
    {J K I I' : Type} [Fintype I] [Fintype I']
    {d c : ℕ → ℝ} {σ : ∀ i, I → Perm (X i)} {τ : ∀ i, I' → Perm (Y i)}
    (M : ∀ i, Marks J I (X i) (σ i) (d i))
    (N : ∀ i, Marks K I' (Y i) (τ i) (c i))
    (u : ∀ n, (M n).A ≃* twoCenter (L n).H)
    (v : ∀ n, (N n).A ≃* twoCenter (F n).H)
    (hu : ∀ n x, (M n).V x = (L n).u (u n x).val)
    (hv : ∀ n y, (N n).V y = (F n).u (v n y).val)

abbrev Morph (k : ℕ) := ∀ n, (M (n+k)).A ≃* (N (n+k)).A

def Induces (θ : Family L F) {k : ℕ} (φ : Morph M N k) :=
  ∀ n x, (v (n+k) (φ n x)).val = θ (n+k) (u (n+k) x).val

theorem Matched.on_center (hm : Matched e f U L F) (b : ℕ) :
    ∃ k ≥ b, ∃ φ : Morph M N k, Induces M N u v (transport e f U L F) φ := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp hm.iso
  let k := max b r
  have he (n : ℕ) : IsIso (transport e f U L F (n+k)) :=
    hr _ ((le_max_right b r).trans (Nat.le_add_left _ _))
  choose φ hφ using fun n => (he n).restrict
  refine ⟨k,le_max_left _ _,fun n =>
    ((u (n+k)).trans (φ n)).trans (v (n+k)).symm,?_⟩
  intro n x
  change (v (n+k) ((v (n+k)).symm (φ n (u (n+k) x)))).val = _
  rw [MulEquiv.apply_symm_apply]
  exact hφ _ _

variable {k : ℕ} {φ : Morph M N k} {h b : ℝ}

include hu hv in
theorem Carries.induced {θ : Family L F} (hm : Carries e f U L F θ)
    (hφ : Induces M N u v θ φ) (a : ∀ i, (M (i+k)).A) :
    Square (fun i => e (i+k)) (fun i => f (i+k)) (fun i => U (i+k))
      (fun i => (M (i+k)).V (a i)) (fun i => (N (i+k)).V (φ i (a i))) := by
  obtain ⟨x,hx⟩ := extend_dep (A:=fun i => (M i).A) (s:=fun n => n+k)
    (fun _ _ he => Nat.add_right_cancel he) a
  have hs := (hm (fun i => (u i (x i)).val)).reindex (tendsto_add_atTop_nat k)
  refine hs.congr (Close.eventual (Eventually.of_forall ?_))
    (Close.eventual (Eventually.of_forall ?_))
  · intro n
    change (L (n+k)).u (u (n+k) (x (n+k))).val = _
    rw [hx,hu]
  · intro n
    change (F (n+k)).u (θ (n+k) (u (n+k) (x (n+k))).val) = _
    rw [hx,hv,hφ]

variable (R : Ready M h k) (S : Ready N b k)
    (D : Padding (fun i => e (i+k)) (fun i => f (i+k)) R.e S.e T)
    {U' : ∀ i, Perm (T i)} (hU : ∀ i z, U' i (D.old i z) = D.old i (U (i+k) z))

include hu hv hU in
theorem Carries.repaired {θ : Family L F} (hm : Carries e f U L F θ)
    (hφ : Induces M N u v θ φ) (a : ∀ i, (M (i+k)).A) :
    Square (D.left R.z) (D.right S.z) U'
      (fun i => (R.act i).perm (a i)) (fun i => (S.act i).perm (φ i (a i))) :=
  (hm.induced M N u v hu hv hφ a).ready_marks R S D hU a (fun i => φ i (a i))

include hu hv hU in
theorem Carries.repaired_uniform {θ : Family L F} (hm : Carries e f U L F θ)
    (hφ : Induces M N u v θ φ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ a, metric (D.left R.z i) (D.right S.z i) (U' i)
      ((R.act i).perm a) ((S.act i).perm (φ i a)) < ε := by
  apply diagonal
  intro a
  exact (hm.repaired M N u v hu hv R S D hU hφ a).comm.eventually_lt_const he

end LinearTest.Path
