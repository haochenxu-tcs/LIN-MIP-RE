import ScanProgram
import Reference
import Reduction

/-!
# An unconditional class equality with linear communication

This file applies the transformation to the entire lower inclusion of
the uploaded perfect-completeness project. It uses no arithmetic
hypothesis. The cost is linear, so this file does not prove (198).
-/
noncomputable section
namespace PZK.Stream
open LinearTest Game Blocks Simulation Language
open scoped BigOperators
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 16384
set_option Elab.async false

variable {G : PZK.Family} (S : Scans G)

def row (x : PZK.Word) := aliceName (source (S.rows x)) (four _)
def col (x : PZK.Word) := bobName (source (S.rows x)) (four _)

/-- The distribution of the actual program and the distribution of public
questions in the finite game agree, including the two incidence coins. -/
theorem sampler (x : PZK.Word) :
    ∃ coins : Sampling.Tape (outputs S x).tape ≃ Fin (2^((S.rows x).tape + 8)),
      ∀ t, (execute S x (coins t).val).1 = some (row S x ((outputs S x).draw t)) ∧
      ∀ f : Record × ℕ → ℝ, (𝔼 b, f (ask (row S x ((outputs S x).draw t)) b)) =
        𝔼 i, f (row S x ((outputs S x).draw t),col S x ((outputs S x).port ((outputs S x).draw t) i)) := by
  obtain ⟨e,he⟩ := sampling (S.rows x)
  refine ⟨e,fun t => ⟨?_,incidence _ _ _⟩⟩
  exact (congrArg Prod.fst (exec_eq S x _ (e t).isLt)).trans (congrArg some (he t))

/-- One verifier and one deterministic rule with three fair coins,
fixed on the entire language. -/
structure Implements (s : ℝ) (A : PZK.Language) : Prop where
  effective : Canon.Renumbered (outputs S)
  arity : OneFour (outputs S)
  full : Full (outputs S)
  names : ∀ x, Function.Injective (row S x) ∧ Function.Injective (col S x)
  limits : ∃ B C D : ℕ, ∀ x : PZK.Word,
    (outputs S x).tape + 2 ≤ B * (x.length+1) ∧
    (∀ r u, communication (row S x r) (col S x u) ≤ B * (x.length+1)) ∧
    (∀ j, j < 2^((S.rows x).tape + 8) → (execute S x j).2 ≤ C * (x.length+1)^D)
  grader : ∀ x r i (a : Answer (outputs S x) r) b,
    grade (row S x r) i.val (List.ofFn a) b = accepts (G := outputs S x) r i a b
  yes : ∀ x, A x → ∃ T : Strategy (outputs S x), score T = 1 ∧
    ∀ r u a b, born T.state (T.alice r) (T.bob u) a b =
      𝔼 c : Coins, if simulate (row S x r) (col S x u) c = (List.ofFn a,b)
        then (1:ℝ) else 0
  no : ∀ x, ¬ A x → value (outputs S x) ≤ s

private theorem limits :
    ∃ B C D : ℕ, ∀ x : PZK.Word,
    (outputs S x).tape + 2 ≤ B * (x.length+1) ∧
    (∀ r u, communication (row S x r) (col S x u) ≤ B * (x.length+1)) ∧
    (∀ j, j < 2^((S.rows x).tape + 8) → (execute S x j).2 ≤ C * (x.length+1)^D) := by
  obtain ⟨B,C,D,hb⟩ := program_bounds S
  refine ⟨B,C,D,fun x => ⟨(hb x).1,?_,fun j hj => ((hb x).2 j hj).2.1⟩⟩
  have all (r : Fin (outputs S x).rows) (i) :
      communication (row S x r) ((row S x r).label i) ≤ B * (x.length+1) := by
    obtain ⟨e,he⟩ := sampling (S.rows x)
    obtain ⟨t,rfl⟩ := game_surj (source (S.rows x)) (four _) r
    have h := ((hb x).2 (e t).val (e t).isLt).2.2 i
    rw [he] at h
    exact h
  intro r u
  obtain ⟨q,i,rfl⟩ := game_covered (source (S.rows x)) (four _) u
  apply max_le (le_trans (le_max_left _ _) (all r 0))
  have h := le_trans (le_max_right _ _) (all q ⟨i.val%4,Nat.mod_lt _ (by decide)⟩)
  unfold row at h
  rw [label_eq] at h
  exact h

theorem promote {s : ℝ} {A : PZK.Language} (win : Wins G s A) :
    Implements S (1 - (1-s)/(256*Branches.C₀)) A := by
  refine ⟨effective S,fun x => game_arity _ _,fun x => ⟨game_surj _ _,game_covered _ _⟩,
    fun x => ⟨alice_inj _ _,bob_inj _ _⟩,limits S,fun x => graded _ _,?_,?_⟩
  · intro x hx
    obtain ⟨m⟩ := S.correct x
    exact simulation _ _ ((same (S.rows x) m).1.mpr (win.1 x hx))
  · intro x hx
    obtain ⟨m⟩ := S.correct x
    have hn : value (source (S.rows x)) ≤ s := (same _ m).2.trans_le (win.2 x hx)
    exact transformed_sound recovery_constant (output_loss _ _) hn
where
  output_loss (H : LCS) (h : ArityFour H) :
      1 - value H ≤ 256*Branches.C₀ * (1 - value (game H h)) :=
    value_recovery H h (recover_strategy H h)

def LinearPZK (s : ℝ) : Set PZK.Language :=
  { A | ∃ (G : PZK.Family) (S : Scans G), Implements S s A }

theorem upper {s : ℝ} (hs : s < 1) : LinearPZK s ⊆ PZK.RE := by
  rintro A ⟨G,S,h⟩
  refine h.effective.upper hs (fun x hx => ?_) h.no
  obtain ⟨T,ht,_⟩ := h.yes x hx
  exact ⟨T,ht⟩

theorem linear_equality :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ LinearPZK s = PZK.RE := by
  obtain ⟨s,hp,ht,hl,_⟩ := LinearTest.Language.all_verifiers
  obtain ⟨hp',ht'⟩ := threshold hp ht recovery_constant
  refine ⟨_,hp',ht',Set.Subset.antisymm (upper ht') ?_⟩
  intro A hA
  obtain ⟨G,⟨_,⟨S⟩⟩,hw⟩ := hl (a := A) hA
  exact ⟨G,S,promote S hw⟩

end PZK.Stream
