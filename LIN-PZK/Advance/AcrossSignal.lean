import Advance.AcrossGlobal
import Advance.PathTransfer

/-! # Literal bit permutations on the same free cores as the path transport -/
noncomputable section
namespace LinearTest.Path.Network
open Equiv Filter ExpanderMass PanelRepair Expand Hon.FiniteImage Test Atom
open scoped Classical Topology
set_option maxHeartbeats 145000

variable {Γ I D J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ η : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ) (hG : Regulated N.G η) (z : ∀ i, J → Perm (X i))
    {r : ℕ → ℕ} {ε : ℕ → ℝ} (R : N.Sheet hG z r ε)

def agrees (j : J) (i : ℕ) (A : (T.S (r i)).Cell) (y : ↥(R i A).Y) :=
  Store.move (T.S (r i)) (R i) (z (r i) j) (N.embed hG z R i A y) =
    N.embed hG z R i A ((R i A).act.perm (N.G.mark z (r i) A j) y)

theorem repaired_bits (ht : Tendsto ε atTop (𝓝 0)) (hr : Tendsto r atTop l)
    (hg : Represents N.G z) (j : J) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ i in atTop, ∀ A, density {y | ¬N.agrees hG z R j i A y} < b := by
  suffices H : ∀ᶠ i in atTop, ∀ A, True → density {y | ¬N.agrees hG z R j i A y} < b from
    H.mono fun _ hi A => hi A trivial
  apply all_of_sequences
  intro f hf A _
  let s := r ∘ f
  let R' : N.Sheet hG z s (ε ∘ f) := fun i => R (f i)
  let L := N.trail hG z R' A (ht.comp hf)
  let a' := fun i => N.G.mark z (s i) (A i) j
  have hg' := hg s (hr.comp hf) A j
  have hs := Square.marks L a'
  haveI : ∀ i, Nonempty ↥(L.Y i) := fun i => (L.ne i).to_subtype
  have hu := (Link.core L).symm.pull (hg'.conj hs.good)
  have hm : Typical (fun i => N.agrees hG z R' j i (A i)) := by
    refine hu.mono ?_
    rintro i y ⟨x,hx,hz,y',he,hp⟩
    have heq : y' = y := (L.z i).injective (he.symm.trans hx.symm)
    subst y'
    let S := T.S (s i)
    let g := Store.put S (R' i) (A i)
    have hm' : g y.val = Store.old S (R' i) x.val :=
      (congrArg g hx).trans (Store.old_eq S (R' i) (A i) x).symm
    refine (congrArg (Store.move S (R' i) (z (s i) j)) hm').trans ?_
    refine (Store.move_old S (R' i) _ x.val).trans ?_
    refine (congrArg (Store.old S (R' i)) hz).trans ?_
    exact (Store.old_eq S (R' i) (A i) _).trans (congrArg g hp)
  exact Tendsto.eventually_lt_const hb hm

end LinearTest.Path.Network
