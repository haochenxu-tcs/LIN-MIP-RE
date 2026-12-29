import Recovery.Integral
import Recovery.TimeHardwire

/-! Uniformity over machines and over r.e. predicates. A stream has finite
control, reads at most one symbol per transition, and can emit at most one
symbol onto each of its two output tapes per transition. -/
noncomputable section
namespace LinearTest.Recovery
open Finset Filter Draw Draw.Plan Draw.Plan.Presentation ChartsRecovery Table8 Reduction
open scoped BigOperators Classical Matrix Topology

/-- One concrete fixed polynomial chosen before the language or input. -/
structure Universal where
  k : ℕ
  H : PolyGate.Poly k
  yes : ∀ i, halts i → Yes H (instancePlan H i)
  no : ∀ i, ¬ halts i → No H (instancePlan H i)

theorem exists_universal : Nonempty Universal := by
  obtain ⟨k,H,h⟩ := halting_bits
  have he (i : ℕ) : (halts i ↔ Yes H (instancePlan H i)) ∧
      (¬ halts i ↔ No H (instancePlan H i)) := by
    have hi := h (i.log2+1) (Nat.succ_pos _) i
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (Nat.lt_log2_self (n := i))] at hi
    exact hi
  exact ⟨⟨k,H,fun i => (he i).1.mp, fun i => (he i).2.mp⟩⟩

def univPoly : Universal := Classical.choice exists_universal

/-- Linear-time preprocessing of the language input, including the
external modulus. This statement makes no time claim about the remaining
game calculation. -/
def Compiles (G : ℕ → Game.LCS) (s : ℝ) : Prop :=
  ∀ A : List Bool → Prop, REPred A →
    ∃ (e L : List Bool → ℕ) (T : Time.Stream) (K : ℕ), Primrec e ∧ Primrec L ∧
      ∀ x, T.eval (K + 2 + 61*x.length) x = some (Time.number (e x),Time.number (L x)) ∧
        Time.Canonical (e x) (Time.number (e x)) ∧ Time.Canonical (L x) (Time.number (L x)) ∧
        0 < e x ∧ L x = 2 ^ ((e x).log2 + 1) ∧ (L x).log2 ≤ K + 60*x.length ∧
        Game.ArityFour (G (e x)) ∧ (A x → Game.attained (G (e x))) ∧
        (¬ A x → Game.value (G (e x)) ≤ s)

theorem preprocess (G : ℕ → Game.LCS) (s : ℝ)
    (har : ∀ i, Game.ArityFour (G i))
    (hy : ∀ i, halts i → Game.attained (G i))
    (hn : ∀ i, ¬ halts i → Game.value (G i) ≤ s) : Compiles G s := by
  intro A hA
  obtain ⟨e,L,T,K,he,hL,hT,hc,hb,h⟩ := Time.input_numbers_linear hA
  refine ⟨e,L,T,K,he,hL,fun x => ?_⟩
  obtain ⟨hp,hm,_,_,_,_,_,hl,_⟩ := hb x
  have hh : A x ↔ halts (e x) := (h x 0).symm.trans (endpoint_zero _)
  exact ⟨hT x,(hc x).1,(hc x).2,hp,hm,hl,har _,fun hx => hy _ (hh.mp hx),
    fun hx => hn _ (hh.not.mp hx)⟩

variable (W : Universal) {L p : ℕ} [Fact p.Prime] (t : ℕ → ℕ)
    (U : Type) [Fintype U] (D : Presentation (machineFamily W.H t U) L)

/-- This is a sufficient analytic criterion. The existence of a
presentation satisfying all three obligations is not asserted here. -/
theorem soundness [Fintype D.K]
    (ht : RelativeT.Property Gamma ⊤) (h2 : (2 : ZMod p) ≠ 0)
    (hL : Draw.width (univ.image Table8.move) ≤ L)
    {E : Internal.Equations D.K} (he : covered D E)
    (hg : RelativeT.Property (Internal.Presented E) ⊤)
    (ha : Approximate D p) (hl : Local D layout p) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      ∀ i, ¬ halts i → Game.value (D.verifier p i) ≤ s := by
  apply (uniform_gap_iff (D.verifier p) halts).mpr
  rintro ⟨e,B,hn,hs⟩
  have hF := fun i => sampler_steps W.H i (t i) U
  obtain ⟨F,_,M,hM,f,hf⟩ := recover D ht h2 hF hL he hg ha layout hl e B hs
  obtain ⟨i,hi⟩ := (hf.eventually_lt_const (by norm_num : (0:ℝ) < 1/10^22)).exists
  exact (not_lt_of_ge hi.le)
    (padded_no (t (e i)) U _ (W.no _ (hn i)) (M i) (f i))

end LinearTest.Recovery
