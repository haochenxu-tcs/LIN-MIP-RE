import ExprCost
import Uniform

/-!
# Bit lengths and evaluation costs for a compiled block record

The finite lookup selects the tuple of five fixed trees by width, parity
and the low eight bits of the tape. All remaining numerical expressions
are evaluated with the binary routines from `BitCost`. We keep the cost
of evaluating these trees separate from the source stack clocks.
-/

namespace PZK.Binary
open LinearTest LinearTest.Game Finset
open scoped BigOperators

abbrev Key := Fin 5 × Bool × Fin 256
abbrev Field := Option (Fin 4)

def field (p : Plan) : Field → Expr
  | none => p.name
  | some i => p.label i

def tableAt (T : Table) (k : Key) := T k.1 k.2.1 k.2.2

def budgetCoeff (T : Table) :=
  1 + ∑ k : Key, ∑ i : Field, coeff (field (tableAt T k) i)

def planSteps (p : Plan) (r : ℕ) (c : Fin 4 → ℕ) :=
  1 + ∑ i : Field, (calcBits r.bits (fun j => (c j).bits) (field p i)).ticks

theorem plan_cost (T : Table) (k : Key) (r : ℕ) (c : Fin 4 → ℕ) {n : ℕ}
    (hn : 1 ≤ n) (hr : r.size ≤ n) (hc : ∀ i, (c i).size ≤ n) :
    planSteps (tableAt T k) r c ≤ budgetCoeff T * n^2 ∧
    ∀ i, ((field (tableAt T k) i).eval r c).size ≤ budgetCoeff T * n := by
  let f (a : Key) (i : Field) := coeff (field (tableAt T a) i)
  have hle : ∑ i, f k i ≤ ∑ a, ∑ i, f a i :=
    single_le_sum (f := fun a => ∑ i, f a i) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have he (i) := eval_bounds r c (field (tableAt T k) i) hn hr hc
  constructor
  · unfold planSteps budgetCoeff
    rw [add_mul,one_mul]
    refine Nat.add_le_add (Nat.one_le_pow _ _ hn) (le_trans ?_ (Nat.mul_le_mul_right _ hle))
    rw [sum_mul]
    exact sum_le_sum fun i _ => (he i).2
  · intro i
    apply (he i).1.trans
    apply Nat.mul_le_mul_right
    exact (single_le_sum (f := f k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (hle.trans (Nat.le_add_left _ _))

def source (G : LCS) (j : ℕ) : Fin G.rows :=
  G.draw fun i => Flat.bits (j/256) i.val

def select (G : LCS) (h : ArityFour G) (j : ℕ) : Key :=
  (⟨_,Nat.lt_succ_of_le (h (source G j))⟩, G.rhs (source G j),
    ⟨j%256,Nat.mod_lt _ (by decide)⟩)

def steps (T : Table) (G : LCS) (h : ArityFour G) (j : ℕ) :=
  planSteps (tableAt T (select G h j)) (source G j).val (columns G (source G j))

/-- The low eight bits select a table entry and higher bits use the original
row tape, starting at index eight. -/
theorem high_bits (j i : ℕ) : Flat.bits (j/256) i = Flat.bits j (8+i) := by
  simp only [Flat.bits,Nat.testBit_to_div_mod,Nat.div_div_eq_div_mul,pow_add]
  rfl

theorem stack_len (w : List ℕ) : (stackNumber w).size ≤ w.length := by
  apply Nat.size_le.mpr
  induction w with
  | nil => decide
  | cons a t ih =>
    change a % 2 + 2 * stackNumber t < _
    rw [List.length_cons,pow_succ]
    omega

private theorem mono_clock {C D K L : ℕ} (h₁ : C ≤ K) (h₂ : D ≤ L) (x : Word) :
    PolyStack.budget C D x ≤ PolyStack.budget K L x :=
  Nat.mul_le_mul h₁ (Nat.pow_le_pow_right (Nat.succ_pos _) h₂)

variable {F : Family}

/-- Bounds on the operand lengths use the actual number of symbols
emitted by the source draw and port machines. -/
theorem operands (u : Uniform F) :
    ∃ C D : ℕ, ∀ x j,
      1 ≤ PolyStack.budget C D x ∧
      (source (F x) j).val.size ≤ PolyStack.budget C D x ∧
      ∀ i, (columns (F x) (source (F x) j) i).size ≤ PolyStack.budget C D x := by
  obtain ⟨f,⟨M,a,d,hM⟩,hf⟩ := u.draw
  obtain ⟨g,⟨N,b,e,hN⟩,hg⟩ := u.port
  refine ⟨a+b+1,d+e,fun x j => ⟨?_,?_,fun i => ?_⟩⟩
  · exact Nat.mul_pos (by omega) (Nat.pow_pos (Nat.succ_pos _))
  · unfold source
    rw [← hf,← hM]
    exact (stack_len _).trans ((M.run_length _ _ _ _ _).trans
      (mono_clock (by omega) (by omega) x))
  · unfold columns
    split
    · rw [← hg,← hN]
      exact (stack_len _).trans ((N.run_length _ _ _ _ _).trans
        (mono_clock (by omega) (by omega) x))
    · simp

theorem readRow_cost (u : Uniform F) (T : Table) (h : ∀ x, ArityFour (F x)) :
    ∃ C D : ℕ, ∀ x j,
      steps T (F x) (h x) j ≤ C*(x.length+1)^D ∧ ∀ a,
      ((readRow T (F x) (h x) j).label a).size ≤ C*(x.length+1)^D ∧
      (readRow T (F x) (h x) j).name.size ≤ C*(x.length+1)^D := by
  obtain ⟨A,d,ha⟩ := operands u
  refine ⟨budgetCoeff T * A^2,d*2,fun x j => ?_⟩
  obtain ⟨hn,hr,hc⟩ := ha x j
  have he := plan_cost T (select (F x) (h x) j) _ _ hn hr hc
  rw [mul_assoc (budgetCoeff T),pow_mul,← mul_pow]
  have hd : budgetCoeff T * PolyStack.budget A d x ≤
      budgetCoeff T * (A * (x.length+1)^d)^2 :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  exact ⟨he.1,fun i => ⟨(he.2 (some i)).trans hd,(he.2 none).trans hd⟩⟩

end PZK.Binary
