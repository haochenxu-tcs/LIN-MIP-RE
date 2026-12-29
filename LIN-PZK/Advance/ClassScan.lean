import Advance.ScannerEmit
import Advance.LineStream
import Advance.CanonGeneral

/-! Uniform finite-alphabet row sampling. The entire state and
transition tables of both machines are fixed before the input.
The only extra data in the specification (e,M) are uniquely determined
by the output words of the finite-state stream. -/
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 420000
set_option Elab.async false
namespace LinearTest.Language
open Time Time.Clock
open scoped Classical
abbrev Family := Word → Game.LCS
abbrev Binary := Word → Prop

def Wins (G : Family) (s : ℝ) (A : Binary) : Prop :=
  (∀ x, A x → Game.attained (G x)) ∧ (∀ x, ¬ A x → Game.value (G x) ≤ s)

def Recognizes (V : Family → Prop) (s : ℝ) : Set Binary :=
  { A | ∃ G, V G ∧ Wins G s A }

def RE : Set Binary := { A | REPred A }


structure Scans (G : Family) where
  p : ℕ
  hp : Fact p.Prime
  t : ℕ
  k : ℕ
  L : ℕ
  b : ℕ
  I : Type
  fi : Fintype I
  q : @Device p hp t k L b I
  T : Stream
  K : ℕ
  e : Word → ℕ
  M : Word → ℕ
  emit : ∀ x, T.eval (K+2+61*x.length) x = some (number (e x),number (M x))
  canonical : ∀ x, Canonical (e x) (number (e x))
  size : ∀ x, (e x).log2+1 ≤ K+60*x.length
  valid : letI := hp
          ∀ x, ValidScanner q (e x)
  models : letI := hp
           letI := fi
           ∀ x, Nonempty (Canon.Models (scanner q (e x) (valid x)) (G x))

variable {G : Family}
namespace Scans
variable (S : Scans G)
attribute [local instance] hp fi

def rows (x : Word) : Canon.Sampler := scanner S.q (S.e x) (S.valid x)

theorem correct (x : Word) : Nonempty (Canon.Models (S.rows x) (G x)) := S.models x

theorem polynomial (x : Word) (r : ℕ → Bool) :
    (runScanner S.q S.T S.K x r).1 = some ((S.rows x).record (fun j => r j.val)) ∧
    (runScanner S.q S.T S.K x r).2 ≤ scannerCoeff S.q S.K * (x.length+1)^sampleDegree S.q :=
  scanner_stream S.q S.valid S.emit S.size x r

theorem linearSize :
    ∃ c a : ℕ, ∀ x, (S.rows x).tape ≤ c*(x.length+1) ∧
      ∀ r, ((S.rows x).name r).length ≤ c*(x.length+1) ∧
        (∀ u ∈ (S.rows x).name r, u < a) ∧
        ∀ j, ((S.rows x).label r j).length ≤ c*(x.length+1) ∧
          ∀ u ∈ (S.rows x).label r j, u < a := by
  let d := Time.Clock.extra S.t S.k (Encode.slots S.p) S.b
  refine ⟨d+39*S.K+2340,scanAlphabet S.q,fun x => ?_⟩
  obtain ⟨ht,hu⟩ := scanner_size S.q (S.e x) (S.valid x)
  have h : d + ((S.e x).log2+1)*39 ≤ (d+39*S.K+2340)*(x.length+1) := by
    nlinarith [S.size x]
  have he : (S.e x).log2+1 ≤ (d+39*S.K+2340)*(x.length+1) := le_trans (by omega) h
  refine ⟨ht.trans_le h, fun r => ⟨(hu r).1.1.trans_le he,(hu r).1.2,fun j => ?_⟩⟩
  exact ⟨((hu r).2 j).1.trans_le he,((hu r).2 j).2⟩

theorem effective : Canon.Effective S.rows :=
  scanner_effective S.q S.e (emitted_index S.emit) S.valid

include S in
theorem accessible : Canon.Renumbered G :=
  S.effective.renumbered S.correct

end Scans

def Narrow (G : Family) : Prop := (∀ x, Game.ArityFour (G x)) ∧ Nonempty (Scans G)

theorem upper {V : Family → Prop} {s : ℝ} (hs : s < 1)
    (hV : ∀ G, V G → Canon.Renumbered G) : Recognizes V s ⊆ RE := by
  rintro A ⟨G,hg,hy,hn⟩
  exact (hV G hg).upper hs hy hn

end LinearTest.Language
