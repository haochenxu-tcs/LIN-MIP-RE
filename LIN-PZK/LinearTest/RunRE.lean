import LinearTest.RunPerfect

/-! # Perfect versus uniformly rejecting finite arithmetic tables
For each language the code and external period are chosen before any
internal period. The yes case passes for every sample with the same
tables. The no case gives a gap at every individual external base.
This is an arithmetic theorem, without a claim about the quantum-game
reduction or its running time.
-/
namespace LinearTest.Run
open Reduction

def Perfect {k : ℕ} (H : PolyGate.Poly k) (E L : ℕ) [NeZero L] : Prop :=
  ∀ N : ℕ, 0 < N → ∃ (M : ℕ) (_ : NeZero M), 1024 ∣ M ∧ N ∣ M ∧
    ∃ D : Tables H L M, ∀ z, accept D E z

def Rejects {k : ℕ} (H : PolyGate.Poly k) (E L : ℕ) [NeZero L] : Prop :=
  ∀ (M : ℕ) [NeZero M] (D : Tables H L M) (s : ZMod L),
    1/10^22 < rate (acceptAt D E s)

theorem dichotomy {k E L : ℕ} [NeZero L] (H : PolyGate.Poly k)
    (hL : 1 < L) (hE : E < L) :
    ((∃ y, PolyGate.eval H E 0 y = 0) ↔ Perfect H E L) ∧
    ((¬∃ y, PolyGate.eval H E 0 y = 0) ↔ Rejects H E L) := by
  constructor
  · refine ⟨fun h _ hN => complete hL hE h hN,fun h => ?_⟩
    obtain ⟨M,hM,_,_,D,hd⟩ := h 1 (by decide)
    exact (exact_iff H hL hE).mpr ⟨M,hM,D,hd⟩
  · constructor
    · intro hn M hM D s
      exact lt_of_not_ge fun he => hn (decodeAt D E s hL hE he)
    · intro hn he
      obtain ⟨M,hM,D,hd⟩ := (robust_iff H hL hE 0).mp he
      exact (not_le_of_gt (hn M D 0)) hd

theorem halting :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ E L : ℕ, ∀ [NeZero L], 1 < L → E < L →
      (((decodeProgram E).eval 0).Dom ↔ Perfect H E L) ∧
      ((¬((decodeProgram E).eval 0).Dom) ↔ Rejects H E L) := by
  obtain ⟨k,H,hH⟩ := DPRM.fixed_polynomial
  refine ⟨k,H,?_⟩
  intro E L _ hL hE
  have he := (endpoint_zero (decodeProgram E)).symm.trans (hH E 0)
  obtain ⟨hp,hn⟩ := dichotomy H hL hE
  exact ⟨he.trans hp,(not_congr he).trans hn⟩

theorem re_tables :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ A : List Bool → Prop, REPred A →
    ∃ (e B : List Bool → ℕ) (K : ℕ), Primrec e ∧ Primrec B ∧
      (∀ x, 0 < e x ∧ B x = 2 ^ ((e x).log2 + 1) ∧ 1 < B x ∧ e x < B x ∧
        (B x).log2 ≤ K + 60 * x.length) ∧
      ∀ (x : List Bool) [NeZero (B x)],
        (A x ↔ Perfect H (e x) (B x)) ∧ (¬A x ↔ Rejects H (e x) (B x)) := by
  obtain ⟨k,H,hH⟩ := halting
  refine ⟨k,H,fun A hA => ?_⟩
  obtain ⟨e,B,K,he,hB,hb,hA'⟩ := input_numbers hA
  have hb' (x : List Bool) := (hb x).2.2.2
  refine ⟨e,B,K,he,hB,fun x => ⟨(hb x).1,(hb x).2.1,(hb' x).1,(hb' x).2.1,
    (hb' x).2.2.2.2.1⟩,?_⟩
  intro x _
  have hcode : A x ↔ ((decodeProgram (e x)).eval 0).Dom :=
    (hA' x 0).symm.trans (endpoint_zero _)
  obtain ⟨hp,hn⟩ := hH (e x) (B x) (hb' x).1 (hb' x).2.1
  exact ⟨hcode.trans hp,(not_congr hcode).trans hn⟩

end LinearTest.Run
