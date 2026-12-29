import LinearTest

/-! # The same parity verifier on every machine, with explicit remaining obligations

No uniform soundness, existence of perfect strategies or halting
implication is an input. The auxiliary word assignment, internality
and point geometry obligations are quantified explicitly. -/
noncomputable section
namespace LinearTest
open Draw Draw.Plan Draw.Plan.Presentation Filter Finset ChartsRecovery Reduction
open scoped BigOperators Matrix Classical Topology

namespace Draw.Plan.Presentation

variable {r k L : ℕ} {O : Type} {P : ℕ → Draw.Plan r k O}

/-- Preserve all of the coverage constants and rewriting words. No injectivity,
cofinality, or convergence of the selected indices is needed. -/
def along (D : Presentation P L) (e : ℕ → ℕ) : Presentation (P ∘ e) L where
  D := D.D
  K := D.K
  name i := D.name (e i)
  inner j i := D.inner j (e i)
  g j i := D.g j (e i)
  mark := D.mark
  u i := D.u (e i)
  v i := D.v (e i)
  internal i := D.internal (e i)
  bounded i := D.bounded (e i)
  names i := D.names (e i)
  central j := by
    obtain ⟨C,h⟩ := D.central j
    exact ⟨C,fun i => h (e i)⟩
  moves a j s := by
    obtain ⟨w,C,h⟩ := D.moves a j s
    exact ⟨w,C,fun i => h (e i)⟩
  anchor a ha j s := by
    obtain ⟨w,C,h⟩ := D.anchor a ha j s
    exact ⟨w,C,fun i => h (e i)⟩

theorem verifier_along (D : Presentation P L) (e : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (i : ℕ) :
    (D.along e).verifier p i = D.verifier p (e i) := rfl

end Draw.Plan.Presentation

namespace Table8

def halts (i : ℕ) := ((Reduction.decodeProgram i).eval 0).Dom

abbrev machineFamily {k : ℕ} (H : PolyGate.Poly k) (t : ℕ → ℕ) (U : Type) [Fintype U] :=
  fun E => sampler H E (t E) U

/-- All machine numbers, including zero, use one fixed template. -/
theorem universal_machines :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ (t : ℕ → ℕ) (U : Type) [Fintype U], ∀ i,
      (halts i → Yes H (machineFamily H t U i)) ∧
      (¬ halts i → No H (machineFamily H t U i)) := by
  obtain ⟨k,H,h⟩ := halting_bits
  refine ⟨k,H,fun t U _ i => ?_⟩
  have hi := h (i.log2 + 1) (Nat.succ_pos _) i
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (Nat.lt_log2_self (n := i))] at hi
  exact ⟨fun hy => padded_yes _ _ _ (hi.1.mp hy),fun hn => padded_no _ _ _ (hi.2.mp hn)⟩

/-- Once one family has been handled, neither the game gap nor the game
constructor is chosen afresh for a language. -/
theorem all_languages (G : ℕ → Game.LCS) (s : ℝ)
    (har : ∀ i, Game.ArityFour (G i))
    (hyes : ∀ i, halts i → Game.attained (G i))
    (hno : ∀ i, ¬ halts i → Game.value (G i) ≤ s) :
    ∀ A : List Bool → Prop, REPred A →
      ∃ (e : List Bool → ℕ) (K : ℕ), Primrec e ∧
        ∀ x, 0 < e x ∧ (e x).log2 + 1 ≤ K + 60*x.length ∧
        Game.ArityFour (G (e x)) ∧
        (A x → Game.attained (G (e x))) ∧ (¬ A x → Game.value (G (e x)) ≤ s) := by
  intro A hA
  obtain ⟨e,B,K,he,_,hb,h⟩ := input_numbers hA
  refine ⟨e,K,he,fun x => ?_⟩
  obtain ⟨hp,hm,_,_,_,_,_,hlen,_⟩ := hb x
  rw [hm, Nat.log2_two_pow] at hlen
  have hh : A x ↔ halts (e x) := (h x 0).symm.trans (endpoint_zero _)
  exact ⟨hp,hlen,har _,fun ha => hyes _ (hh.mp ha),fun ha => hno _ (hh.not.mp ha)⟩


/-- Sufficient conditions on the structural words and on the readout
of their approximate solutions. The instances are indexed by the actual
machine number, not by a sequence chosen after seeing the games.
The two filters may differ. Both have to be proper. -/
theorem fixed_verifiers :
    ∃ k, ∃ H : PolyGate.Poly k, ∀ (t : ℕ → ℕ) (U : Type) [Fintype U],
    let P := machineFamily H t U
    ∀ (L p : ℕ) [Fact p.Prime] (D : Presentation P L),
      RelativeT.Property Gamma ⊤ → (2 : ZMod p) ≠ 0 →
      Draw.width (univ.image move) ≤ L →
      (∀ i, D.y i = .inl none) →
      (∀ i, ∃ N : ℕ, 0 < N ∧
        ∀ (M : ℕ) [NeZero M], 1024 ∣ M → N ∣ M →
        ∀ f : (P i).HonestTable layout M, (P i).Exact layout M f →
          ∃ aux : (P i).Auxiliary M p,
            (∀ z, (P i).passes layout M p f aux (D.v i z)) ∧
            (P i).Anchored layout M p f aux (D.name i)) →
      (∀ (e : ℕ → ℕ) (R : MatrixData (P ∘ e) p), (D.along e).small R →
        letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
        letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
        ∃ l : Filter ℕ, NeBot l ∧ l ≤ atTop ∧
          ∃ Z : ∀ i, Subalgebra ℂ (Matrix (R i).n (R i).n ℂ),
            (∀ i M, M ∈ Z i → Mᴴ ∈ Z i) ∧
            Frame.Represents l Z ((D.along e).unitary R)) →
      (∀ (e : ℕ → ℕ) (R : MatrixData (P ∘ e) p), (D.along e).small R →
        ∀ (l : Filter ℕ), NeBot l → l ≤ atTop →
        ∀ (S : ∀ i, (P (e i)).Points p) (d : ℕ → ℝ), (D.along e).Readout R l S d →
          ∃ l' : Filter ℕ, NeBot l' ∧ l' ≤ l ∧
            ∃ (G : ∀ i, Geometry (S i)) (δ C : ℝ),
              0 < δ ∧ δ ≤ 1 ∧ 0 ≤ C ∧ Fits (P ∘ e) layout S G δ C l') →
      ∃ s : ℝ, 0 < s ∧ s < 1 ∧
        (∀ i, Game.ArityFour (D.verifier p i)) ∧
        (∀ i, halts i → Game.attained (D.verifier p i)) ∧
        (∀ i, ¬ halts i → Game.value (D.verifier p i) ≤ s) ∧
        ∀ A : List Bool → Prop, REPred A →
          ∃ (e : List Bool → ℕ) (K : ℕ), Primrec e ∧
            ∀ x, 0 < e x ∧ (e x).log2 + 1 ≤ K + 60*x.length ∧
            Game.ArityFour (D.verifier p (e x)) ∧
            (A x → Game.attained (D.verifier p (e x))) ∧
            (¬ A x → Game.value (D.verifier p (e x)) ≤ s) := by
  obtain ⟨k,H,hu⟩ := universal_machines
  refine ⟨k,H,?_⟩
  intro t U _ P L p _ D ht h2 hL hmark haux hint hgeom
  have hF : ∀ i, (P i).Fixed (univ.image move) :=
    fun i => sampler_steps H i (t i) U
  have hy (i : ℕ) (hi : halts i) : Game.attained (D.verifier p i) := by
    obtain ⟨N,hN,hs⟩ := haux i
    obtain ⟨M,hM,ha,hb,f,hf,hw⟩ :=
      yes_strategy D i h2 (hF i) hL (hmark i) ((hu t U i).1 hi) N hN
    obtain ⟨aux,hv,hc⟩ := hs M ha hb f hf
    exact hw aux hv hc
  have hgap : ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      ∀ i, ¬ halts i → Game.value (D.verifier p i) ≤ s := by
    apply (uniform_gap_iff (D.verifier p) halts).mpr
    rintro ⟨e,B,hn,hs⟩
    have hF' : ∀ i, ((P ∘ e) i).Fixed (univ.image move) := fun i => hF (e i)
    obtain ⟨R,hr,hr'⟩ := (D.along e).strategy_points (p := p) ht hF' hL B hs
    letI : ∀ i, Fintype (R i).n := fun i => (R i).finite
    letI : ∀ i, DecidableEq (R i).n := fun i => (R i).decEq
    obtain ⟨l,hl,hlt,Z,hZ,hrep⟩ := hint e R hr
    obtain ⟨S,d,hS⟩ := hr' l hlt Z hZ hrep
    obtain ⟨l',hl',hle,G,δ,C,hd,hd',hc,hg⟩ := hgeom e R hr l hl hlt S d hS
    obtain ⟨M,hM,f,hf⟩ := point_tables (P ∘ e) layout S G ht (hle.trans hlt) h2
      hd hd' hc hF' (D.along e).v (D.along e).u (hS.loss.mono_left hle) hg
    obtain ⟨i,hi⟩ := (hf.eventually_lt_const (by norm_num : (0:ℝ) < 1/10^22)).exists
    exact (not_lt_of_ge hi.le) ((hu t U (e i)).2 (hn i) (M i) (f i))
  obtain ⟨s,h0,h1,hn⟩ := hgap
  exact ⟨s,h0,h1,D.arity,hy,hn,all_languages (D.verifier p) s D.arity hy hn⟩

end Table8
end LinearTest
