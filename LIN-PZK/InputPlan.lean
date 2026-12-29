import ExplicitCoins
import InputWrite
import IndexedSupport

/-!
## Fixed-width binary indexed tests for all recursively enumerable languages

The tape has arity uniformly bounded independently of the program and
the period. The estimate for support counts the full predicate and all
query names and offsets. It does not count multiplicities of parameters.
-/
noncomputable section
namespace PZK.Input.Index
open LinearTest ChartsRecovery Table8 Parity Finset
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option Elab.async false

variable (w : Instance)

def plan : IndexedTape.Plan Key (Group w) width where
  source := mixture w
  pop := inferInstanceAs (Nonempty (Kind16 × Pos w × Digit w))
  key := Prod.fst
  addr := Prod.snd
  ty := Sum.elim (fun _ => Carry.probeStyle) template.style
  style _ := rfl
  bounded := mixture_limited w

def random := 4 + 9 * Address.level w.m

def coins : Bits (random w) ≃ (plan w).source.Ω :=
  coinTape w

def masks (H : Type) (p : ℕ) := (plan w).fair (coins w) H p

theorem mask_support (H : Type) (p : ℕ) :
    (univ.image (masks w H p)).card ≤ (16 * 2^(width*101)) * Address.count w.m := by
  refine ((plan w).fair_support (coins w) H p).trans ?_
  rw [w.count_eq,mul_right_comm 16]
  exact Nat.mul_le_mul_right _ (mixture_support w)

theorem mask_width (H : Type) (p : ℕ) (z) :
    Test.Bounded (width*101) (BitGame.width p (Draw.width IndexedTape.shifts+1))
      (masks w H p z) :=
  (plan w).fair_bounded (coins w) H p z

theorem bit_support : MixedTape.support (plan w).bit ≤ 16 * Address.count w.m := by
  rw [w.count_eq]
  exact (MixedTape.binary_support_le _).trans (mixture_support w)

variable {M : ℕ}

def encode (f : Book w M) : Tape.Tables layout (plan w).target M :=
  fun j x => Table8.enc (f (j.1.1,j.2) x) j.1.2

theorem decode_encode (f : Book w M) : (plan w).decode (encode w f) = f := by
  change unpack layout (mixture w) dec (pack layout (mixture w) dec enc f) = f
  exact ChartsRecovery.unpack_pack layout (mixture w) dec enc enc_dec f

variable [NeZero M]

/-- Any table family witnessing good performance on the binary target
decodes to a candidate with the same period, without any hypothesis on
the distribution of the symbol digits. -/
theorem decode (f : Tape.Tables layout (plan w).target M) :
    (read w ((plan w).decode f)).Small (16 * joint layout (plan w).target M f) := by
  rw [(plan w).decode_law]
  exact mixture_small w _

theorem perfect (hw : Halt w.E) (N : ℕ) (hN : 0 < N) :
    ∃ (M : ℕ) (_ : NeZero M) (f : Tape.Tables layout (plan w).target M),
      1024 ∣ M ∧ N ∣ M ∧ joint layout (plan w).target M f = 0 := by
  obtain ⟨M,i,a,hm,hn,ha⟩ := Experiment.perfect w hw hN
  refine ⟨M,i,encode w (write a),hm,hn,?_⟩
  rw [(plan w).decode_law,decode_encode]
  exact mixture_perfect w (write a) (by rw [roundtrip a ha.shared]; exact ha)

def gap : ℝ := threshold 1 1 / 16

theorem gap_pos : 0 < gap :=
  div_pos (thresholds 1 1).2.2.2.1 (by norm_num)

theorem recover (f : Tape.Tables layout (plan w).target M)
    (h : joint layout (plan w).target M f ≤ gap) : Halt w.E := by
  apply Experiment.sound _ (decode w f)
  exact (le_div_iff₀' (by norm_num : (0:ℝ) < 16)).mp h

theorem sound (hw : ¬Halt w.E) (f : Tape.Tables layout (plan w).target M) :
    gap < joint layout (plan w).target M f :=
  lt_of_not_ge (mt (recover w f) hw)

/-- All constants, including the arity and loss gap, precede A. -/
theorem binary_arithmetic :
    ∃ (δ : ℝ) (k : ℕ), 0 < δ ∧ ∀ A : Word → Prop, REPred A →
    ∃ (u : Word → Instance) (C : ℝ), 0 < C ∧ Transducer.LinearInput u ∧
      (∀ x, Limited (plan (u x)).target k IndexedTape.shifts) ∧
      (∀ x, 2 ≤ x.length →
        (MixedTape.support (plan (u x)).bit : ℝ) ≤ C * scale x.length) ∧
      (∀ x, A x → ∀ N, 0 < N →
        ∃ (M : ℕ) (_ : NeZero M) (f : Tape.Tables layout (plan (u x)).target M),
          1024 ∣ M ∧ N ∣ M ∧ joint layout (plan (u x)).target M f = 0) ∧
      (∀ x, ¬ A x → ∀ (M : ℕ) [NeZero M] (f : Tape.Tables layout (plan (u x)).target M),
        δ < joint layout (plan (u x)).target M f) := by
  refine ⟨gap,width*101,gap_pos,fun A h => ?_⟩
  obtain ⟨u,hu,_,_,_,hh,C,hC,hc⟩ := Transducer.language_linear h
  refine ⟨u,16*C,by positivity,hu,fun _ => IndexedTape.Plan.target_limited _,?_,
    fun x hx => perfect _ ((hh x).mp hx),fun x hx _ _ => sound _ (mt (hh x).mpr hx)⟩
  intro x hx
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (bit_support (u x))
  rw [Nat.cast_mul,Nat.cast_ofNat] at h₁
  rw [mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left (hc x hx) (by norm_num))

end PZK.Input.Index
