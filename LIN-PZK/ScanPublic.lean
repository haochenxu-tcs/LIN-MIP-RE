import ScanGame
import ScanDigits
import FiniteGame
import Advance.CanonAlias
import Advance.Alias

/-! ## Public questions using a single execution of a row sampler

Alice's record contains a distinct name, the four (possibly padded)
variable fields, arity flag and parity bit. Bob's question is a single
number. This implementation avoids searching for the first occurrence of
a name. The cost is that the uncompressed names may take linear space.
-/
namespace PZK.Stream
open LinearTest Game Canon Blocks Simulation
open scoped BigOperators

def ar (r : Record) : ℕ := if r.single then 1 else 4

def ask (r : Record) (b : Fin 4) : Record × ℕ :=
  (r,r.label (if r.single then 0 else b))

def grade (r : Record) (i : ℕ) (a : List Bool) (b : Bool) : Bool :=
  (decide ((a.map Bool.toNat).sum % 2 = 1) == r.rhs) && ((a[i]?.getD false) == b)

def index (n : ℕ) : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩

def simulate (r : Record) (u : ℕ) (c : Coins) : List Bool × Bool :=
  let y := Simulation.simulate 0 u
    (fun i : Fin (ar r) => r.label (index i.val)) r.rhs c
  (List.ofFn y.1,y.2)

noncomputable section
variable (G : LCS) (h : ArityFour G)

def aliceName (r : Fin (game G h).rows) := descriptor G ((rowCode G).symm r)
def bobName (u : Fin (game G h).vars) := Names.variableCode G (decode G u)

theorem alice_inj : Function.Injective (aliceName G h) := by
  intro r s he
  exact (rowCode G).symm.injective (Names.row_inj G (congrArg Record.name he))

theorem bob_inj : Function.Injective (bobName G h) :=
  (Names.variableCode_inj G).comp (decode_inj G)

theorem bob_pin : bobName G h (pin G) = 0 := by
  rw [bobName,decode_pin]
  rfl

theorem width_eq (r : Fin (game G h).rows) : ar (aliceName G h r) = (game G h).arity r := by
  change (if decide (width G ((rowCode G).symm r) = 1) then 1 else 4) =
    width G ((rowCode G).symm r)
  cases (rowCode G).symm r <;> simp [width]

theorem label_eq (r : Fin (game G h).rows) (i : Fin ((game G h).arity r)) :
    (aliceName G h r).label ⟨i.val%4,Nat.mod_lt _ (by decide)⟩ =
      bobName G h ((game G h).port r i) := by
  have hi := i.isLt.trans_le ((game G h).width r)
  have hi' : i.val < 4 := hi
  have hw : i.val < width G ((rowCode G).symm r) := i.isLt
  simp only [aliceName,descriptor,Nat.mod_eq_of_lt hi',dif_pos hw]
  rfl

theorem graded (r : Fin (game G h).rows) (i : Fin ((game G h).arity r))
    (a : Answer (game G h) r) (b : Bool) :
    grade (aliceName G h r) i.val (List.ofFn a) b = accepts (G := game G h) r i a b := by
  have he : (aliceName G h r).rhs = (game G h).rhs r := rfl
  simp [grade,he,List.map_ofFn,List.sum_ofFn,accepts,Game.parity,i.isLt,Function.comp_def]

private theorem ask_eq (r : Record) (f : Record × ℕ → ℝ) :
    (𝔼 b, f (ask r b)) =
    𝔼 i : Fin (ar r), f (r,r.label ⟨i.val%4,Nat.mod_lt _ (by decide)⟩) := by
  by_cases h : r.single = true
  · rw [show ar r = 1 by simp [ar,h]]
    simp only [ask,if_pos h,Fintype.expect_const]
    have he (i : Fin 1) : (⟨i.val%4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = 0 := by
      ext; simp
    simp only [he,Fintype.expect_const]
  · rw [show ar r = 4 by simp [ar,h]]
    simp only [ask,if_neg h]
    exact Finset.expect_congr rfl fun i _ => by simp [Nat.mod_eq_of_lt i.isLt]

theorem incidence (r : Fin (game G h).rows) (f : Record × ℕ → ℝ) :
    (𝔼 b, f (ask (aliceName G h r) b)) =
    𝔼 i, f (aliceName G h r,bobName G h ((game G h).port r i)) := by
  rw [ask_eq,width_eq]
  exact Finset.expect_congr rfl fun i _ => by rw [label_eq]

theorem pointwise (r : Fin (game G h).rows) (u : Fin (game G h).vars) (c : Coins) :
    let y := rule (game G h) (pin G) r u c
    simulate (aliceName G h r) (bobName G h u) c = (List.ofFn y.1,y.2) := by
  have rhs' : (aliceName G h r).rhs = (game G h).rhs r := rfl
  unfold simulate
  rw [width_eq, rhs']
  simp only [index,label_eq,rule,Simulation.simulate,← bob_pin G h,
    (bob_inj G h).eq_iff]

theorem simulation (hp : attained G) :
    ∃ T : Strategy (game G h), score T = 1 ∧
      ∀ r u a b, born T.state (T.alice r) (T.bob u) a b =
        𝔼 c : Coins, if simulate (aliceName G h r) (bobName G h u) c =
          (List.ofFn a,b) then (1:ℝ) else 0 := by
  obtain ⟨T,hT,ht⟩ := lemma_10_5 G h hp
  refine ⟨T,hT,fun r u a b => ?_⟩
  rw [ht]
  exact Finset.expect_congr rfl fun c _ => by
    simp only [pointwise,Prod.mk.injEq,List.ofFn_injective.eq_iff,Prod.ext_iff]

variable (S : Sampler)

def source := ScanGame.game S ScanDigits.encode (ScanGame.faithful _ _ ScanDigits.encode_injective)
theorem four : ArityFour (source S) := ScanGame.four _ _ _
def output := game (source S) (four S)

theorem same {F : LCS} (m : Models S F) :
    (attained (source S) ↔ attained F) ∧ value (source S) = value F := by
  let d := ScanGame.sameDraw S ScanDigits.encode (ScanGame.faithful _ _ ScanDigits.encode_injective)
  exact ⟨d.attained.trans m.sameDraw.attained,d.value.trans m.sameDraw.value⟩

def run (j : ℕ) := ScanGame.sample S ScanDigits.encode plans j

theorem sampling : ∃ coins : Sampling.Tape (output S).tape ≃ Fin (2^(S.tape+8)),
    ∀ t, run S (coins t).val =
      aliceName (source S) (four S) ((output S).draw t) := by
  obtain ⟨coins,eq⟩ := chosen_couple (source S) (four S)
  refine ⟨coins,fun t => ?_⟩
  change ScanGame.sample S ScanDigits.encode plans (coins t).val =
    descriptor (source S) ((rowCode (source S)).symm
      (rowCode (source S) (draw (source S) (four S) t)))
  rw [Equiv.symm_apply_apply,eq,← readRow_eq (source S) (four S)]
  exact (ScanGame.readRow_eq _ _ _ _ _ (coins t).isLt).symm

end
end PZK.Stream
