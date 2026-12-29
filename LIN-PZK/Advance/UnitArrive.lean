import Advance.PathCharacteristic

/-! Selecting one target on every matched source of a fixed word.
The target is eventually the unique one on all such cells at once. -/
noncomputable section
namespace LinearTest.Path.Network
open Equiv Filter Finset ExpanderMass Expand Hon.FiniteImage Test Atom ChartsRecovery
open scoped Classical Topology
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {Γ I D J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ η : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    (N : Network T U δ) (hG : Regulated N.G η) (z : ∀ i, J → Perm (X i))

def sources (i : ℕ) (w : W D) : Finset (T.S i).Cell :=
  univ.filter fun A => ∃ B, (T.S i).Chain (U i) (δ i) w A B

def arrive (i : ℕ) (w : W D) (A : (T.S i).Cell) : (T.S i).Cell :=
  if h : ∃ B, (T.S i).Chain (U i) (δ i) w A B then h.choose else A

theorem arrives (i : ℕ) (w : W D) (A : (T.S i).Cell) (ha : A ∈ sources (T:=T) (U:=U) (δ:=δ) i w) :
    (T.S i).Chain (U i) (δ i) w A (arrive (T:=T) (U:=U) (δ:=δ) i w A) := by
  have hh := (mem_filter.mp ha).2
  rw [arrive,dif_pos hh]
  exact hh.choose_spec

include N in
theorem arrive_unique [l.IsCountablyGenerated] (w : W D) :
    ∀ᶠ i in l, ∀ A B, (T.S i).Chain (U i) (δ i) w A B →
      A ∈ sources (T:=T) (U:=U) (δ:=δ) i w ∧ arrive (T:=T) (U:=U) (δ:=δ) i w A = B := by
  have hh : Tower.EqualAtLimit l U w w :=
    fixed_close (l:=l) (fun i => Words.word (orient (U i)) w)
  filter_upwards [N.all_endpoints hh] with i hi
  intro A B hb
  have hA : A ∈ sources (T:=T) (U:=U) (δ:=δ) i w := mem_filter.mpr ⟨mem_univ _,B,hb⟩
  exact ⟨hA,hi _ _ _ ⟨arrives i w A hA,hb⟩⟩

end LinearTest.Path.Network
