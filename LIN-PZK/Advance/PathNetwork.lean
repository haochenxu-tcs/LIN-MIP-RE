import Advance.PathChain
import Advance.PathCross
import Advance.PathRound

/-! # Canonical label transport along any fixed control path

The same groups and minimizers are used for all words.  Equalities of
ambient permutations need hold only asymptotically in Hamming distance. -/
noncomputable section
set_option maxHeartbeats 180000
namespace LinearTest.Path
open Filter Equiv Hamming Finset Expand Decomp ExpanderMass Hon.FiniteImage Test Atom
open Words (word)
open scoped Classical Topology

variable {Γ I D : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}

structure Network (T : Tower a h X l) (U : ∀ i, D → Perm (X i)) (δ : ℕ → ℝ) where
  G : Atlas T
  generates : Subgroup.closure (Set.range a) = ⊤
  matching : T.Matching U δ
  control : Controlled T (execute U)

namespace Network

variable (N : Network T U δ) {r : ℕ → ℕ}
    {A B C : ∀ n, (T.S (r n)).Cell} {v w : W D}

abbrev fiber (r : ℕ → ℕ) (A : ∀ i, (T.S (r i)).Cell) := fun i => N.G.L (r i) (A i)

abbrev move (r : ℕ → ℕ) (w : W D) (A B : ∀ i, (T.S (r i)).Cell) :=
  transport (incl T r A) (incl T r B) (along (execute U w) r) (N.fiber r A) (N.fiber r B)

def arrow (i : ℕ) (w : W D) (A B : (T.S i).Cell) : (N.G.L i A).H → (N.G.L i B).H :=
  best (Function.Embedding.subtype _) (Function.Embedding.subtype _) (execute U w i)
    (N.G.L i A) (N.G.L i B)

include N

theorem link (hr : Tendsto r atTop l)
    (hp : ∀ᶠ n in atTop, (T.S (r n)).Chain (U (r n)) (δ (r n)) w (A n) (B n)) :
    Link (incl T r A) (incl T r B) (along (execute U w) r) :=
  link_chain (S:=fun n => T.S (r n)) (U:=fun n => U (r n)) (δ:=fun n => δ (r n))
    (A:=A) (B:=B) (w:=w) (N.matching.vanishes.comp hr) hp

theorem transported (hr : Tendsto r atTop l)
    (hp : ∀ᶠ n in atTop, (T.S (r n)).Chain (U (r n)) (δ (r n)) w (A n) (B n)) :
    Matched (incl T r A) (incl T r B) (along (execute U w) r) (N.fiber r A) (N.fiber r B) := by
  have hu := N.link hr hp
  exact matched (a:=a) (σ:=onCell T r A) (τ:=onCell T r B) N.generates
    (onCell_acts T r A hr) (onCell_acts T r B hr) (N.G.sound r hr A) (N.G.sound r hr B) hu
    (cross (N.control.words w).1 hr hu) (cross (N.control.words w).2 hr hu.symm)
end Network
end LinearTest.Path
