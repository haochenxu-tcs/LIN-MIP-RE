import StrictLast
import StrictInput
import PhysicalInputs
import CountAccess

/-! The five stack output specifications. Invalid row and column names
    are handled by reduction modulo the respective nonzero cardinality.
    The sampler is correct on every natural-number input. -/
noncomputable section
namespace Strict
open Fast (Env Small SameArg)
open Bridge (W N inputs unary)
open LinearTest Game PZK
open LinearTest.PolyStack (lowBits budget)
open scoped Classical
set_option maxHeartbeats 900000
set_option Elab.async false

namespace Access

def low (n r : ℕ) : ℕ := (TestResample.index n (TapeRecord.coins n r)).val

theorem low_id {n r : ℕ} (h : r < 2^n) : low n r = r :=
  congrArg Fin.val ((TestResample.index n).apply_symm_apply ⟨r,h⟩)

theorem low_coins {m n : ℕ} (h : m ≤ n) (r : ℕ) :
    TapeRecord.coins m (low n r) = (fun i => Flat.bits r i.val) := by
  funext i
  exact congrFun ((TestResample.index n).symm_apply_apply (TapeRecord.coins n r))
    (Fin.castLE h i)

theorem bits_correct (v : ℕ) : stackNumber (v.bits.map Bool.toNat) = v :=
  (val_map _).symm.trans (PZK.Binary.val_bits _)

variable (C D : ℕ)
abbrev X := PolyStack.Input

theorem given : Gives (inputs C D) (inputs C D) id := by
  intro g hg
  apply W.arg hg
  refine ⟨C,D,fun x => ?_⟩
  rcases hg with h|h <;> simp only [eq_of_heq (h x),PolyStack.lowBits_length] <;> exact le_rfl

theorem first : PT (inputs C D) (fun x => low (budget C D x.1) x.2.1) :=
  fun _ _ _ i => (i (fun x => lowBits (budget C D x.1) x.2.1) (.inl SameArg.rfl)).binary

theorem second : PT (inputs C D) (fun x => low (budget C D x.1) x.2.2) :=
  fun _ _ _ i => (i (fun x => lowBits (budget C D x.1) x.2.2) (.inr SameArg.rfl)).binary

theorem realize {f : X → ℕ} (h : PT (inputs C D) f) : N (inputs C D) f :=
  h _ id (fun _ => rfl) (given C D)

theorem small_budget : Small (inputs C D) (fun x => budget C D x.1) :=
  ⟨C,D,fun _ => le_rfl⟩

def row (G : LCS) (w : Word) (r : ℕ) : Fin G.rows :=
  ⟨low (budget C D w) r % G.rows,Nat.mod_lt _ (Nat.zero_lt_of_lt
    (G.draw (fun _ => false)).isLt)⟩

def column (G : LCS) (w : Word) (r j : ℕ) : Fin (G.arity (row C D G w r)) :=
  ⟨low (budget C D w) j % _,Nat.mod_lt _ (G.positive _)⟩

variable {F : Family} (h : FieldsPT F)

include h in
theorem rowPT :
    PT (inputs C D) (fun x => (row C D (F x.1) x.1 x.2.1).val) :=
  (first C D).mod (h.rows _)

include h in
theorem arityPT :
    PT (inputs C D) (fun x => (F x.1).arity (row C D (F x.1) x.1 x.2.1)) :=
  h.arity (e:=inputs C D) (r:=fun x => row C D (F x.1) x.1 x.2.1) (rowPT C D h)

include h in
theorem columnPT :
    PT (inputs C D) (fun x => (column C D (F x.1) x.1 x.2.1 x.2.2).val) :=
  (second C D).mod (arityPT C D h)

theorem row_eq {G : LCS} {w : Word} (r : Fin G.rows) (b : G.rows ≤ 2^budget C D w) :
    row C D G w r.val = r := by
  apply Fin.ext
  exact (congrArg (· % G.rows) (low_id (r.isLt.trans_le b))).trans (Nat.mod_eq_of_lt r.isLt)

theorem port_eq {G : LCS} {w : Word} (r : Fin G.rows) (i : Fin (G.arity r))
    (b : G.rows ≤ 2^budget C D w) (c : G.arity r ≤ 2^budget C D w) :
    G.port (row C D G w r.val) (column C D G w r.val i.val) = G.port r i := by
  have hi := low_id (i.isLt.trans_le c)
  suffices ∀ s : Fin G.rows, s = r →
      G.port s ⟨low (budget C D w) i.val % G.arity s,Nat.mod_lt _ (G.positive s)⟩ = G.port r i from
    this _ (row_eq C D r b)
  rintro _ rfl
  exact congrArg _ (Fin.ext (by simp only [hi,Nat.mod_eq_of_lt i.isLt]))

end Access
end Strict
