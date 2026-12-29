import InputAddress
import InputCarry
import MixedTape

/-!
# One fixed-width lottery for all sixteen branch slots

Circuit, increment, uniform addition and the nine symbol additions take
twelve slots. Repeating four symbol additions makes the selection exactly
four fair bits. A further nine radix digits supply an independent position
and digit. The uniform second summand uses the low digit of the position.
Although this random space has size 16 L⁹, at most 16 L⁸ different ordered
query tuples with predicates are ever produced.
-/

noncomputable section
namespace PZK.Input.CarryQueries
open LinearTest LinearTest.Table8 MixedTape Finset
open scoped Classical

variable {J Ω : Type} {L : ℕ} [NeZero L] [Fintype Ω]
  (ty : J → Style) (digit : ZMod L → J) (U B : J) (c : Ω → ZMod L)

theorem add_support : support (add ty digit B c) ≤ L^2 := by
  have h : univ.image (signature (add ty digit B c)) ⊆
      univ.image (signature (add ty digit B (id : ZMod L → ZMod L))) := by
    intro x hx
    obtain ⟨⟨u,a⟩,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(c u,a),mem_univ _,rfl⟩
  apply (card_le_card h).trans
  apply card_image_le.trans
  change (univ : Finset (ZMod L × ZMod L)).card ≤ _
  rw [card_univ,Fintype.card_prod,ZMod.card,sq]

theorem inc_support : support (inc ty digit U B) ≤ L := by
  apply (support_bound _).trans
  change Fintype.card (ZMod L) ≤ L
  exact (ZMod.card _).le

end PZK.Input.CarryQueries

namespace PZK.Input.Index
open LinearTest LinearTest.ChartsRecovery LinearTest.Table8 Finset
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192

abbrev Kind16 := Option (Option (Option (Fin 13)))
abbrev width := max template.queryCount 4

theorem card16 : Fintype.card Kind16 = 16 := by simp [Kind16]

def out (b : Fin 13) : Fin 9 := ⟨b.val % 9,Nat.mod_lt _ (by decide)⟩

variable (w : Instance)

def branch : Kind16 → MixedTape.Test
  | none => template.queries (ty w) (address w)
  | some none => CarryQueries.inc (ty w) (dig w) (constant w 0) (constant w 2)
  | some (some none) =>
      CarryQueries.add (ty w) (dig w) (constant w 2) (id : Digit w → Digit w)
  | some (some (some b)) =>
      CarryQueries.add (ty w) (dig w) (constant w 2) (fun j : Pos w => letter w.E j (out b))

def branchName : ∀ i, (branch w i).J → Name w
  | none => id
  | some none => id
  | some (some none) => id
  | some (some (some _)) => id

theorem branch_style (i : Kind16) (j : (branch w i).J) :
    ty w (branchName w i j) = (branch w i).ty j := by
  rcases i with _|(_|(_|_)) <;> rfl

def parameter : ∀ i, (Pos w × Digit w) → (branch w i).Ω
  | none => Prod.fst
  | some none => Prod.snd
  | some (some none) => fun p => (AddressDigits.digit p.1 0,p.2)
  | some (some (some _)) => id

theorem parameter_law (i : Kind16) (g : (branch w i).Ω → ℝ) :
    (𝔼 p, g (parameter w i p)) = 𝔼 j, g j := by
  rcases i with _|(_|(_|_))
  · change (𝔼 p : Pos w × Digit w, g p.1) = _
    rw [Run.mean_pair]
    simp only [Fintype.expect_const]
    rfl
  · change (𝔼 p : Pos w × Digit w, g p.2) = _
    rw [Run.mean_pair]
    simp only [Fintype.expect_const]
    rfl
  · change (𝔼 p : Pos w × Digit w, g (AddressDigits.digit p.1 0,p.2)) =
      𝔼 p : Digit w × Digit w, g p
    rw [Run.mean_pair,Run.mean_pair]
    exact AddressDigits.uniform 0 (fun a => 𝔼 b, g (a,b))
  · rfl

def mixture := MixedTape.tape (ty w) (branch w) (branchName w) (parameter w)

theorem branch_limited (i : Kind16) : Limited (branch w i) width (univ.image move) := by
  rcases i with _|(_|(_|b))
  · intro j
    exact ⟨le_max_left _ _,(template.queries_limited (ty w) (address w) j).2⟩
  · intro j
    exact ⟨le_max_right _ _,(CarryQueries.inc_limited (ty w) (dig w) (constant w 0)
      (constant w 2) j).2⟩
  · intro j
    exact ⟨le_max_right _ _,(CarryQueries.add_limited (ty w) (dig w) (constant w 2)
      (id : Digit w → Digit w) j).2⟩
  · intro j
    exact ⟨le_max_right _ _,(CarryQueries.add_limited (ty w) (dig w) (constant w 2)
      (fun j : Pos w => letter w.E j (out b)) j).2⟩

theorem mixture_limited : Limited (mixture w) width (univ.image move) :=
  MixedTape.limited _ _ _ _ (branch_limited w)

theorem mixture_card : Fintype.card (mixture w).Ω = 2^(4+9*Address.level w.m) := by
  change Fintype.card (Kind16 × Fin (w.L^8) × ZMod w.L) = _
  rw [Fintype.card_prod,card16,Fintype.card_prod,Fintype.card_fin,ZMod.card,
    ← w.count_eq,show 9*Address.level w.m = 8*Address.level w.m + Address.level w.m by omega,
    pow_add,pow_add]
  rfl

theorem branch_support (i : Kind16) : MixedTape.support (branch w i) ≤ w.L^8 := by
  have h : 0 < w.L := NeZero.pos _
  have h2 : w.L^2 ≤ w.L^8 := Nat.pow_le_pow_right h (by decide)
  rcases i with _|(_|(_|b))
  · apply (MixedTape.support_bound _).trans
    exact (Fintype.card_fin _).le
  · exact (CarryQueries.inc_support (ty w) (dig w) (constant w 0) (constant w 2)).trans
      (Nat.le_self_pow (by decide) _)
  · exact (CarryQueries.add_support (ty w) (dig w) (constant w 2)
      (id : Digit w → Digit w)).trans h2
  · exact (CarryQueries.add_support (ty w) (dig w) (constant w 2)
      (fun j : Pos w => letter w.E j (out b))).trans h2

theorem mixture_support : MixedTape.support (mixture w) ≤ 16 * w.L^8 := by
  apply (MixedTape.support_le _ _ _ _).trans
  exact (sum_le_sum (s := univ) (fun i _ => branch_support w i)).trans_eq (by
    rw [sum_const,card_univ,card16,smul_eq_mul])

variable {M : ℕ} [NeZero M] (f : Book w M)

/-- Rejection of the corresponding finite-alphabet experiment. -/
def loss (a : Experiment w M) : Kind16 → ℝ
  | none => Run.rate a.localTest
  | some none => Run.rate a.increment
  | some (some none) => Run.rate a.add
  | some (some (some b)) => Run.rate (a.outputAdd (out b))

theorem branch_law (i : Kind16) :
    joint layout (branch w i) M
      (MixedTape.pull (ty w) (branch w) (branchName w) (branch_style w) f i) =
    loss w (read w f) i := by
  rcases i with _|(_|(_|b))
  · refine (template.query_law (ty w) (address w) (consistent w) f).trans ?_
    change _ = Run.rate (read w f).localTest
    rw [Run.rate,Run.mean_pair]
    rfl
  · exact CarryQueries.inc_law (ty w) (dig w) (constant w 0) (constant w 2)
      (fun _ => rfl) rfl rfl f
  · exact CarryQueries.add_law (ty w) (dig w) (constant w 2) (id : Digit w → Digit w)
      (fun _ => rfl) rfl f
  · exact CarryQueries.add_law (ty w) (dig w) (constant w 2)
      (fun j : Pos w => letter w.E j (out b)) (fun _ => rfl) rfl f

theorem mixture_law : joint layout (mixture w) M f = 𝔼 i, loss w (read w f) i := by
  refine (MixedTape.law (ty w) (branch w) (branchName w) (parameter w)
    (branch_style w) (parameter_law w) f).trans ?_
  exact expect_congr rfl (fun i _ => branch_law w f i)

theorem mixture_perfect (h : (read w f).Perfect) : joint layout (mixture w) M f = 0 := by
  have he (i : Kind16) : loss w (read w f) i = 0 := by
    rcases i with _|(_|(_|b))
    · exact Run.zero_rate h.circuit
    · exact Run.zero_rate h.step
    · exact Run.zero_rate h.addition
    · exact Run.zero_rate (h.symbols _)
  rw [mixture_law]
  simp only [he,expect_const_zero]

theorem mixture_small : (read w f).Small (16 * joint layout (mixture w) M f) := by
  have he (i : Kind16) : loss w (read w f) i ≤ 16 * joint layout (mixture w) M f := by
    have h := MixedTape.branch_le (ty w) (branch w) (branchName w) (parameter w)
      (branch_style w) f i (parameter_law w)
    rw [card16,Nat.cast_ofNat] at h
    exact (branch_law w f i).symm.trans_le h
  refine ⟨shared w f,he none,he (some (some none)),?_,he (some none)⟩
  intro i
  let b : Fin 13 := ⟨i.val,by omega⟩
  have hout : out b = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [← hout]
  exact he (some (some (some b)))

end PZK.Input.Index
