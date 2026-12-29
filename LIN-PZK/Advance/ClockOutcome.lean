import Advance.ClockPipeline
import Advance.ClockScore

/-! Scores under the product of the actual independent coins.
This is equality of sets of attained scores and is stronger than a
comparison of entangled values alone. -/
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2000000
namespace LinearTest.Time.Clock
open Parity Names Encode Game Finset
open scoped Classical BigOperators

variable {m t k L b : ℕ} {I : Type} (p : ℕ) [Fact p.Prime]

abbrev Device (t k L b : ℕ) (I : Type) :=
  Program (Input t k (slots p) b) (OutCol p t k L b I)

abbrev Players (m t k L b : ℕ) (I : Type) :=
  Physical (NameCol t k (slots p)) (VarSym (I ⊕ Cell) (NameCol t k (slots p)) p k L) m b

def transcript (q : Device p t k L b I) (d : Digits m) (z : Random m t k (slots p) b) :=
  Program.contents (q.execute _ (start d z)).1

def outcome (q : Device p t k L b I) (hm : 0 < m) (d : Digits m)
    (S : Players p m t k L b I) : ℝ := 𝔼 z, round hm S (transcript p q d z)

theorem outcome_eq (q : Device p t k L b I) (hm : 0 < m) (d : Digits m)
    (S : Players p m t k L b I) :
    outcome p q hm d S =
      𝔼 x : Fields (span p (Runtime.width m t k)) b,
        𝔼 c : Digits 2, round hm S (transcript p q d (deal p m t k b (x,c))) := by
  unfold outcome
  symm
  refine Eq.trans ?_ (Fintype.expect_equiv (deal p m t k b)
    (fun z => round hm S (transcript p q d (deal p m t k b z)))
    _ (fun _ => rfl))
  symm
  rw [← univ_product_univ,expect_product]

variable {r : ℕ} {O : Type} (P : Draw.Plan r k O)
    (V : Bits (fullWidth P) → Test P.Alphabet) (y : P.Alphabet)

abbrev B (p k L : ℕ) := WordGame.bits (cap p k L)

def intended (L : ℕ)
    (x : Fields (span p (fullWidth P)) (B p k L)) (c : Digits 2) :=
  broadcast (injectLetter p P.pos (localAlphabet P)) (code p P)
    (reflection p V y) (phasePin p _ _ k L) x c

theorem exact_range (q : Device p P.t k L (B p k L) P.Native) (d : Digits P.m)
    (hq : ∀ x c, transcript p q d (deal p P.m P.t k _ (x,c)) = intended p P V y L x c) :
    Set.range (outcome p q P.pos d) = Set.range (Game.score (G:=Test.game p k L V y)) := by
  refine Eq.trans ?_ (equivalent (b:=B p k L) P.pos (injectLetter p P.pos (localAlphabet P))
    (code p P) (reflection p V y) (phasePin p _ _ k L))
  apply congrArg (fun f : Players p P.m P.t k L (B p k L) P.Native → ℝ => Set.range f)
  funext S
  rw [outcome_eq]
  apply expect_congr rfl
  intro x _
  apply expect_congr rfl
  intro c _
  rw [hq];rfl

end LinearTest.Time.Clock
