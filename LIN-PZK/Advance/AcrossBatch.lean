import Advance.AcrossStore
import Advance.AcrossNetwork

/-! # Simultaneous globally negligible repair for every cell.
One offset, one rate, and one family of repairs work for all words. -/
noncomputable section
namespace LinearTest.Path.Network
open Equiv Filter ExpanderMass PanelRepair Expand Hon.FiniteImage Test Atom
open scoped Classical Topology
set_option maxHeartbeats 250000

variable {Γ I D J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ η : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ) (hG : Regulated N.G η) (z : ∀ i, J → Perm (X i))

abbrev Sheet (r : ℕ → ℕ) (ε : ℕ → ℝ) :=
  ∀ i A, Tile (N.G.marks hG z (r i) A) h (ε i)

variable {r : ℕ → ℕ} {ε : ℕ → ℝ}

theorem batch (hh : 0 < h) (hr : Tendsto r atTop l) :
    ∃ (k : ℕ) (ε : ℕ → ℝ), (∀ i, 0 < ε i) ∧ Tendsto ε atTop (𝓝 0) ∧
      Nonempty (N.Sheet hG z (fun i => r (i+k)) ε) := by
  obtain ⟨d,hd,ht,he⟩ := simultaneous_tiles (l:=atTop) le_rfl
    (C:=fun i => (T.S (r i)).Cell) (X:=fun i => (T.S (r i)).Space)
    (fun i A => N.G.marks hG z (r i) A) hh (fun i A => (T.S (r i)).expands A)
    (hG.tends.comp hr)
  obtain ⟨k,hk⟩ := eventually_atTop.mp he
  exact ⟨k,fun i => d (i+k),fun _ => hd _,ht.comp (tendsto_add_atTop_nat k),
    ⟨fun i A => Classical.choice (hk (i+k) (Nat.le_add_left _ _) A)⟩⟩

variable (R : N.Sheet hG z r ε)

def trail (A : ∀ n, (T.S (r n)).Cell) (ht : Tendsto ε atTop (𝓝 0)) :
    Ready (N.modelMarks hG z A) h 0 :=
  Tile.trail _ (fun i => R i (A i)) ht

def layout (A B : ∀ n, (T.S (r n)).Cell) :
    Padding (incl T r A) (incl T r B) (fun i => (R i (A i)).e) (fun i => (R i (B i)).e)
      (fun i => Store.Space (T.S (r i)) (R i)) where
  old i := Store.old _ (R i)
  src i := Store.put _ (R i) (A i)
  dst i := Store.put _ (R i) (B i)
  src_eq i := Store.old_eq _ (R i) (A i)
  dst_eq i := Store.old_eq _ (R i) (B i)

end LinearTest.Path.Network
