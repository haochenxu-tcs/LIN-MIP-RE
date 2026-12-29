import DummyFamily
import Recovery.HonMandatory

/-!
# Structural tests with a signal on the identity fibre

Keep the structural source unchanged except for external signal
invariance words. Replace exactly those words by the empty word.
The new guard branch checks all internal generators.
-/

noncomputable section
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000
set_option Elab.async false

namespace PZK.IndexedTape.Structural
open LinearTest LinearTest.Test LinearTest.Hon

variable {r : ℕ} {J H : Type}

def weaken (t : Test (Native r J H)) : Test (Native r J H) :=
  if ∃ a : Draw.AnchorSet, t = .raw (fixWord none (single (extName a))) then .raw [] else t

theorem weaken_bounded (t : Test (Native r J H)) {n L N : ℕ}
    (h : Test.Bounded n L t) (hn : n ≤ N) : Test.Bounded N L (weaken t) := by
  unfold weaken
  split
  · exact Nat.zero_le _
  cases t with
  | mask _ => exact ⟨h.1.trans hn,h.2⟩
  | _ => exact h

end PZK.IndexedTape.Structural

namespace PZK.Input.Index.Dummy
open LinearTest LinearTest.Parity LinearTest.ChartsRecovery LinearTest.Test
  PZK.IndexedTape.Structural
local instance : Fintype template.Token := template.finite_token

variable {H : Type} [Fintype H] (A : Hon.System 8 0 J H)

abbrev Choice := A.Index ⊕ Draw.Ground 8
def fixedTime := A.time + Fintype.card (Draw.Ground 8)
def size := 2*A.span 0+3

def fixedCase : Choice A → Test (Hon.Native 8 J H)
  | .inl (.inl j) => Time.Structural.source A (.inl j)
  | .inl (.inr (.inl x)) => Time.Structural.source A (.inr (.inl x))
  | .inl (.inr (.inr u)) => weaken (A.extra u)
  | .inr g => colorGuard (Hon.single (Hon.chartName g))

def fixedTape (z : Bits (fixedTime A)) : Test (Hon.Native 8 J H) :=
  fixedCase A (Draw.pick (.inl (.inl none)) z)

def tests (w : Instance) (z : Bits (fixedTime A)) :=
  Hon.send (incl w) (fixedTape A z)

theorem hit (x : Choice A) : ∃ z, fixedTape A z = fixedCase A x := by
  have h : Fintype.card (Choice A) ≤ 2^fixedTime A := by
    unfold Choice
    rw [Fintype.card_sum]
    exact (Nat.lt_two_pow_self (n:=fixedTime A)).le
  obtain ⟨z,hz⟩ := Draw.pick_onto (.inl (.inl none)) h x
  exact ⟨z,congrArg (fixedCase A) hz⟩

theorem bounded (w : Instance) (z : Bits (fixedTime A)) :
    Test.Bounded (width*101) (size A) (tests A w z) := by
  apply Hon.send_bounded
  unfold fixedTape
  cases Draw.pick (.inl (.inl none) : Choice A) z with
  | inl x =>
    have h := Time.Structural.source_width A (book fun _ => w) 0 x
    have m : Test.Bounded (width*101) (size A) (Time.Structural.source A x) := by
      revert h
      generalize Time.Structural.source A x = t
      cases t with
      | mask _ => exact fun h => ⟨h.1.trans (Nat.zero_le _),h.2⟩
      | _ => exact id
    rcases x with j|y|u
    · exact m
    · exact m
    · exact weaken_bounded (A.extra u) h (Nat.zero_le _)
  | inr g =>
    have hw : 4 ≤ width := le_max_right _ _
    exact ⟨by simp; omega,by simp [Hon.single,size]⟩

end PZK.Input.Index.Dummy
