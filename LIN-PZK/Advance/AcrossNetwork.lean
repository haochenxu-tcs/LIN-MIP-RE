import Advance.AcrossResult
import Advance.PathCentral
import Advance.PathNetwork

/-! # Extension of an actual chain of cells to free cores.
The homomorphism used on the centers is the restriction of the ambient
network's canonical minimizer. Both endpoint actions use one atlas. -/
noncomputable section
namespace LinearTest.Path.Network
open Equiv Filter ExpanderMass ChartsRecovery PanelRepair Expand Hon.FiniteImage Test Atom
open scoped Classical Topology
set_option maxHeartbeats 220000

variable {Γ I D J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ η : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ) (hG : Regulated N.G η) (z : ∀ i, J → Perm (X i))
    {r : ℕ → ℕ} {A B : ∀ n, (T.S (r n)).Cell} {w : W D}

abbrev modelMarks (A : ∀ n, (T.S (r n)).Cell) (n : ℕ) :
    Marks J I (Cell T r A n) (onCell T r A n ∘ a) (η (r n)) :=
  N.G.marks hG z (r n) (A n)

abbrev modelCenter (A : ∀ n, (T.S (r n)).Cell) (n : ℕ) :
    (N.modelMarks hG z A n).A ≃* twoCenter (N.fiber r A n).H :=
  N.G.center hG z (r n) (A n)

theorem free_cores (hh : 0 < h) (hr : Tendsto r atTop l)
    (hp : ∀ᶠ n in atTop, (T.S (r n)).Chain (U (r n)) (δ (r n)) w (A n) (B n)) :
    let M := N.modelMarks hG z A
    let P := N.modelMarks hG z B
    let e := incl T r A
    let f := incl T r B
    let V := along (execute U w) r
    ∃ (k : ℕ) (R : Ready M h k) (S : Ready P h k) (φ : Morph M P k),
      Induces M P (N.modelCenter hG z A) (N.modelCenter hG z B) (N.move r w A B) φ ∧
      ∀ {Y : ℕ → Type} (D : Padding (fun i => e (i+k)) (fun i => f (i+k)) R.e S.e Y)
        (U' : ∀ i, Perm (Y i)), (∀ i x, U' i (D.old i x) = D.old i (V (i+k) x)) →
        Link (D.left R.z) (D.right S.z) U' ∧
        (∀ a : ∀ i, (M (i+k)).A, Square (D.left R.z) (D.right S.z) U'
          (fun i => (R.act i).perm (a i)) (fun i => (S.act i).perm (φ i (a i)))) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ a,
          metric (D.left R.z i) (D.right S.z i) (U' i)
            ((R.act i).perm a) ((S.act i).perm (φ i a)) < ε := by
  exact (N.transported hr hp).free_cores (N.modelMarks hG z A) (N.modelMarks hG z B)
    (N.modelCenter hG z A) (N.modelCenter hG z B)
    (fun n => N.G.center_apply hG z (r n) (A n)) (fun n => N.G.center_apply hG z (r n) (B n))
    hh hh (fun n => (T.S (r n)).expands (A n)) (fun n => (T.S (r n)).expands (B n))
    (hG.tends.comp hr) (hG.tends.comp hr)
end LinearTest.Path.Network
