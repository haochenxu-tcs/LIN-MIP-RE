import Advance.AcrossPad

/-! # Specialization to repaired free cores

For every matched permutation, the same embeddings transport all labels
and all marked generator arrows. Both components may be enlarged and
restricted independently. -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass ChartsRecovery PanelRepair Pruning Expand
open scoped Classical Topology
set_option maxHeartbeats 450000

section Sequence
variable {X Y Z : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {e : ∀ i, X i ↪ Z i} {f : ∀ i, Y i ↪ Z i}
    {U : ∀ i, Perm (Z i)} {p : ∀ i, Perm (X i)} {q : ∀ i, Perm (Y i)}

theorem Link.reindex (h : Link e f U) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    Link (fun i => e (s i)) (fun i => f (s i)) (fun i => U (s i)) :=
  ⟨h.forward.comp hs,h.reverse.comp hs⟩

theorem Square.reindex (h : Square e f U p q) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    Square (fun i => e (s i)) (fun i => f (s i)) (fun i => U (s i))
      (fun i => p (s i)) (fun i => q (s i)) := ⟨h.link.reindex hs,h.comm.comp hs⟩

end Sequence

section Ready
variable {J K I L : Type} [Fintype I] [Fintype L]
    {X Y Z T : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)] {d c : ℕ → ℝ}
    {σ : ∀ i, I → Perm (X i)} {τ : ∀ i, L → Perm (Y i)}
    {M : ∀ i, Marks J I (X i) (σ i) (d i)}
    {N : ∀ i, Marks K L (Y i) (τ i) (c i)}
    {h b : ℝ} {k r : ℕ}
    (R : Ready M h k) (S : Ready N b r)

theorem Link.core : Link R.e R.z (fun _ => 1) := by
  haveI : ∀ n, Nonempty (R.Z n) := fun n => ⟨(R.ne n).choose⟩
  haveI : ∀ n, Nonempty ↥(R.Y n) := fun n => (R.ne n).to_subtype
  exact Link.of_full R.fullRange R.subRange

theorem Square.core {p : ∀ i, Perm (X (i+k))} {p' : ∀ i, Perm ↥(R.Y i)}
    (hp : PanelEdits.Close R.e (fun i => Perm.ofSubtype (p' i)) p) :
    Square R.e R.z (fun _ => 1) p p' := by
  haveI : ∀ n, Nonempty (R.Z n) := fun n => ⟨(R.ne n).choose⟩
  haveI : ∀ n, Nonempty ↥(R.Y n) := fun n => (R.ne n).to_subtype
  exact Square.of_close R.fullRange R.subRange hp

theorem Square.marks (a : ∀ n, (M (n+k)).A) :
    Square R.e R.z (fun _ => 1) (fun i => (M (i+k)).V (a i))
      (fun i => (R.act i).perm (a i)) :=
  Square.core R (R.closeMark a)

theorem Square.arrows (j : I) :
    Square R.e R.z (fun _ => 1) (fun i => σ (i+k) j) (fun i => R.τ i j) :=
  Square.core R (R.close j)

variable {e : ∀ i, X (i+k) ↪ Z i} {f : ∀ i, Y (i+r) ↪ Z i}
    {U : ∀ i, Perm (Z i)} {U' : ∀ i, Perm (T i)}
    (D : Padding e f R.e S.e T)
    (hU : ∀ i z, U' i (D.old i z) = D.old i (U i z))
include hU

theorem Link.ready (hu : Link e f U) :
    Link (D.left R.z) (D.right S.z) U' := by
  haveI : ∀ n, Nonempty ↥(R.Y n) := fun n => (R.ne n).to_subtype
  haveI : ∀ n, Nonempty ↥(S.Y n) := fun n => (S.ne n).to_subtype
  exact hu.resize D hU (Link.core R) (Link.core S)

theorem Square.ready {p : ∀ i, Perm (X (i+k))} {p' : ∀ i, Perm ↥(R.Y i)}
    {q : ∀ i, Perm (Y (i+r))} {q' : ∀ i, Perm ↥(S.Y i)}
    (hu : Square e f U p q)
    (hp : PanelEdits.Close R.e (fun i => Perm.ofSubtype (p' i)) p)
    (hq : PanelEdits.Close S.e (fun i => Perm.ofSubtype (q' i)) q) :
    Square (D.left R.z) (D.right S.z) U' p' q' := by
  haveI : ∀ n, Nonempty ↥(R.Y n) := fun n => (R.ne n).to_subtype
  haveI : ∀ n, Nonempty ↥(S.Y n) := fun n => (S.ne n).to_subtype
  exact hu.resize D hU (Square.core R hp) (Square.core S hq)

theorem Square.ready_marks (a : ∀ i, (M (i+k)).A) (v : ∀ i, (N (i+r)).A)
    (hu : Square e f U (fun i => (M (i+k)).V (a i)) (fun i => (N (i+r)).V (v i))) :
    Square (D.left R.z) (D.right S.z) U'
      (fun i => (R.act i).perm (a i)) (fun i => (S.act i).perm (v i)) :=
  hu.ready R S D hU (R.closeMark a) (S.closeMark v)

theorem Square.ready_arrows (j : I) (l : L)
    (hu : Square e f U (fun i => σ (i+k) j) (fun i => τ (i+r) l)) :
    Square (D.left R.z) (D.right S.z) U' (fun i => R.τ i j) (fun i => S.τ i l) :=
  hu.ready R S D hU (R.close j) (S.close l)

end Ready
end LinearTest.Path
