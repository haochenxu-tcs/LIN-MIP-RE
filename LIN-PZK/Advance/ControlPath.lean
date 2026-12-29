import Advance.ExpandNormal
import LinearTest.Test

/-! Paths of the two-sided matching. Words act on the rightmost
letter first. In a point path every intermediate vertex is required to
belong to the cell assigned at that point, including the empty path. -/
noncomputable section
namespace LinearTest.Expand.Stage
open Test Atom Equiv
open Words (word)
open scoped Classical

variable {Γ I D Y : Type} [Fintype I] [Fintype Y] {a : I → Γ} {h : ℝ}
    (s : Stage a h Y) (U : D → Perm Y) (δ : ℝ)

def Chain : W D → s.Cell → s.Cell → Prop
  | [], A, B => A = B
  | z :: w, A, C => ∃ B, Chain w A B ∧ s.Pair (orient U z) δ B C

def Follows : W D → s.Cell → s.Cell → Y → Prop
  | [], A, B, x => A = B ∧ x ∈ A.val
  | z :: w, A, C, x => ∃ B, Follows w A B x ∧ s.Pair (orient U z) δ B C ∧
      word (orient U) (z :: w) x ∈ C.val

variable {s U δ} {A B C A' B' : s.Cell} {v w : W D} {z : D × Bool} {x : Y}

@[simp] theorem chain_nil : s.Chain U δ [] A B ↔ A = B := Iff.rfl

theorem chain_cons : s.Chain U δ (z::w) A C ↔
    ∃ B, s.Chain U δ w A B ∧ s.Pair (orient U z) δ B C := Iff.rfl

@[simp] theorem chain_single : s.Chain U δ [z] A B ↔ s.Pair (orient U z) δ A B := by
  simp [Chain]

theorem Chain.right (hp : s.Chain U δ w A B) (hq : s.Chain U δ w A B') (hd : δ ≤ 1/2) :
    B = B' := by
  induction w generalizing B B' with
  | nil => exact (chain_nil.mp hp).symm.trans (chain_nil.mp hq)
  | cons z w ih =>
    obtain ⟨C,hC,hB⟩ := chain_cons.mp hp
    obtain ⟨D,hD,hB'⟩ := chain_cons.mp hq
    obtain rfl := ih hC hD
    exact hB.right hB' hd

theorem Chain.left (hp : s.Chain U δ w A B) (hq : s.Chain U δ w A' B) (hd : δ ≤ 1/2) :
    A = A' := by
  induction w generalizing B with
  | nil => exact (chain_nil.mp hp).trans (chain_nil.mp hq).symm
  | cons z w ih =>
    obtain ⟨C,hC,hB⟩ := chain_cons.mp hp
    obtain ⟨D,hD,hB'⟩ := chain_cons.mp hq
    obtain rfl := hB.left hB' hd
    exact ih hC hD

theorem chain_append : s.Chain U δ (v ++ w) A C ↔
    ∃ B, s.Chain U δ w A B ∧ s.Chain U δ v B C := by
  induction v generalizing C with
  | nil => simp
  | cons z v ih =>
    rw [List.cons_append,chain_cons]
    constructor
    · rintro ⟨D,hD,hC⟩
      obtain ⟨B,hB,hBD⟩ := ih.mp hD
      exact ⟨B,hB,chain_cons.mpr ⟨D,hBD,hC⟩⟩
    · rintro ⟨B,hB,hBC⟩
      obtain ⟨D,hD,hC⟩ := chain_cons.mp hBC
      exact ⟨D,ih.mpr ⟨B,hB,hD⟩,hC⟩

theorem Chain.append (hv : s.Chain U δ v B C) (hw : s.Chain U δ w A B) :
    s.Chain U δ (v ++ w) A C := chain_append.mpr ⟨B,hw,hv⟩

theorem Chain.symm (hp : s.Chain U δ w A B) : s.Chain U δ (Test.inv w) B A := by
  induction w generalizing B with
  | nil => exact chain_nil.mpr (chain_nil.mp hp).symm
  | cons z w ih =>
    obtain ⟨C,hC,hB⟩ := chain_cons.mp hp
    rw [show Test.inv (z::w) = Test.inv w ++ [(z.1,!z.2)] by simp [Test.inv]]
    apply (ih hC).append
    apply chain_single.mpr
    have e : orient U (z.1,!z.2) = (orient U z)⁻¹ := by
      cases z with | mk d b => cases b <;> simp [orient]
    rw [e]
    exact hB.symm

theorem Follows.chain (hp : s.Follows U δ w A B x) : s.Chain U δ w A B := by
  induction w generalizing B with
  | nil => exact chain_nil.mpr hp.1
  | cons z w ih =>
    rw [Follows] at hp
    obtain ⟨C,hC,hB,_⟩ := hp
    exact chain_cons.mpr ⟨C,ih hC,hB⟩

theorem Follows.source (hp : s.Follows U δ w A B x) : x ∈ A.val := by
  induction w generalizing B with
  | nil => exact hp.2
  | cons z w ih =>
    rw [Follows] at hp
    obtain ⟨C,hC,_⟩ := hp
    exact ih hC

theorem Follows.target (hp : s.Follows U δ w A B x) : word (orient U) w x ∈ B.val := by
  cases w with
  | nil =>
    obtain ⟨rfl,hx⟩ := (show A = B ∧ x ∈ A.val from hp)
    exact hx
  | cons z w =>
    rw [Follows] at hp
    exact hp.choose_spec.2.2

theorem Follows.append (hv : s.Follows U δ v B C (word (orient U) w x))
    (hw : s.Follows U δ w A B x) : s.Follows U δ (v ++ w) A C x := by
  induction v generalizing C with
  | nil =>
    obtain rfl := chain_nil.mp hv.chain
    exact hw
  | cons z v ih =>
    rw [Follows] at hv
    obtain ⟨D,hD,hC,hh⟩ := hv
    rw [List.cons_append,Follows]
    refine ⟨D,ih hD,hC,?_⟩
    rw [← List.cons_append,MarkerWord.append,Perm.mul_apply]
    exact hh

end LinearTest.Expand.Stage
