import LinearTest.Registers
import LinearTest.Reduction

/-!
# Compiling a polynomial to fixed integer gates, P A.1 and E 2.1

An expression over zero, one, addition, multiplication and negation denotes an
integer polynomial. The circuit depends only on the expression. Identical
subexpressions share a wire. The endpoint and all witnesses are constrained by
explicit four-square circuits. The code is a separate external input.

The input to the construction is a polynomial, with no assumption on what it
represents. The existence of a universal halting polynomial is a separate step.
-/
namespace LinearTest.PolyGate
open Registers

inductive Poly (k : ℕ) where
  | code
  | endpoint
  | var (i : Fin k)
  | zero
  | one
  | add (p q : Poly k)
  | mul (p q : Poly k)
  | neg (p : Poly k)
  deriving DecidableEq

variable {k : ℕ}

def eval (H : Poly k) (E m : ℕ) (y : Fin k → ℕ) : ℤ :=
  match H with
  | .code => E
  | .endpoint => m
  | .var i => y i
  | .zero => 0
  | .one => 1
  | .add p q => eval p E m y + eval q E m y
  | .mul p q => eval p E m y * eval q E m y
  | .neg p => -eval p E m y

def nodes : Poly k → Finset (Poly k)
  | .add p q => insert (.add p q) (nodes p ∪ nodes q)
  | .mul p q => insert (.mul p q) (nodes p ∪ nodes q)
  | .neg p => insert (.neg p) (nodes p)
  | p => {p}

private lemma self_node (p : Poly k) : p ∈ nodes p := by cases p <;> simp [nodes]

/-- The index none denotes the endpoint, and some i denotes witness i. -/
def input : Option (Fin k) → Poly k
  | none => .endpoint
  | some i => .var i

def support (H : Poly k) : Finset (Poly k) :=
  insert .code (insert .zero (Finset.univ.image input ∪ nodes H))

/-- Additional wires for four integer roots, their squares and two partial sums. -/
abbrev Wire (H : Poly k) := {p // p ∈ support H} ⊕ (Option (Fin k) × Fin 10)

def code (H : Poly k) : Wire H := .inl ⟨.code, by simp [support]⟩

/-- Total lookup. Only members of the support are used by the compiler. -/
def loc (H p : Poly k) : Wire H :=
  if h : p ∈ support H then .inl ⟨p, h⟩ else code H

def endpoint (H : Poly k) : Wire H := loc H .endpoint

private lemma input_mem (H : Poly k) (i : Option (Fin k)) : input i ∈ support H := by
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))

private lemma loc_code (H : Poly k) : loc H .code = code H := by
  simp [loc, support, code]

section Emit
variable {α : Type}

def emit (w : Poly k → α) : Poly k → List (Gate α)
  | .add p q => .add (w p) (w q) (w (.add p q)) :: (emit w p ++ emit w q)
  | .mul p q => .mul (w p) (w q) (w (.mul p q)) :: (emit w p ++ emit w q)
  | .neg p => .add (w p) (w (.neg p)) (w .zero) :: emit w p
  | .one => [.one (w .one)]
  | _ => []

private lemma solves_cons (g : Gate α) (L : List (Gate α)) (x : α → ℚ) :
    Solves (g :: L) x ↔ Holds x g ∧ Solves L x := by
  simp [Solves]

private lemma solves_append (L R : List (Gate α)) (x : α → ℚ) :
    Solves (L ++ R) x ↔ Solves L x ∧ Solves R x := by
  simp [Solves, or_imp, forall_and]

private lemma emit_complete (w : Poly k → α) (x : α → ℚ)
    (E m : ℕ) (y : Fin k → ℕ) (hz : x (w .zero) = 0) (p : Poly k)
    (hx : ∀ q ∈ nodes p, x (w q) = (eval q E m y : ℚ)) :
    Solves (emit w p) x := by
  induction p with
  | add p q ih jh | mul p q ih jh =>
    have hp (s) (hs : s ∈ nodes p) := hx s (by simp [nodes, hs])
    have hq (s) (hs : s ∈ nodes q) := hx s (by simp [nodes, hs])
    rw [emit, solves_cons, solves_append]
    refine ⟨?_, ih hp, jh hq⟩
    simp only [Holds, hp _ (self_node p), hq _ (self_node q), hx _ (self_node _),
      eval, Int.cast_add, Int.cast_mul]
  | neg p ih =>
    have hp (s) (hs : s ∈ nodes p) := hx s (by simp [nodes, hs])
    rw [emit, solves_cons]
    refine ⟨?_, ih hp⟩
    simp [Holds, hp _ (self_node p), hx _ (self_node _), hz, eval]
  | one => simp [emit, Solves, Holds, hx _ (self_node .one), eval]
  | _ => simp [emit, Solves]

private lemma emit_sound (w : Poly k → α) (x : α → ℚ)
    (E m : ℕ) (y : Fin k → ℕ) (hz : x (w .zero) = 0)
    (hE : x (w .code) = E) (hm : x (w .endpoint) = m)
    (hy : ∀ i, x (w (.var i)) = y i) (p : Poly k) (hx : Solves (emit w p) x) :
    x (w p) = (eval p E m y : ℚ) := by
  induction p with
  | add p q ih jh | mul p q ih jh =>
    rw [emit, solves_cons, solves_append] at hx
    obtain ⟨he, hp, hq⟩ := hx
    simp only [Holds, ih hp, jh hq] at he
    simpa only [eval, Int.cast_add, Int.cast_mul] using he.symm
  | neg p ih =>
    rw [emit, solves_cons] at hx
    obtain ⟨he,hp⟩ := hx
    simp only [Holds, ih hp, hz] at he
    rw [eval, Int.cast_neg]
    exact eq_neg_of_add_eq_zero_right he
  | one => simpa [emit, Solves, Holds, eval] using hx
  | _ => simp [eval, hE, hm, hy, hz]

end Emit

section Squares

def squareGates {α : Type} (w : α) (u : Fin 10 → α) : List (Gate α) :=
  [.mul (u 0) (u 0) (u 4), .mul (u 1) (u 1) (u 5),
   .mul (u 2) (u 2) (u 6), .mul (u 3) (u 3) (u 7),
   .add (u 4) (u 5) (u 8), .add (u 6) (u 7) (u 9),
   .add (u 8) (u 9) w]

private def squareEqs (z : ℚ) (v : Fin 10 → ℚ) : Prop :=
  v 0 * v 0 = v 4 ∧ v 1 * v 1 = v 5 ∧ v 2 * v 2 = v 6 ∧ v 3 * v 3 = v 7 ∧
  v 4 + v 5 = v 8 ∧ v 6 + v 7 = v 9 ∧ v 8 + v 9 = z

private lemma squareGates_iff {α : Type} (x : α → ℚ) (w : α) (u : Fin 10 → α) :
    Solves (squareGates w u) x ↔ squareEqs (x w) (fun i => x (u i)) := by
  simp [squareGates, solves_cons, Holds, squareEqs, show Solves [] x by simp [Solves]]

private lemma squareEqs_int (z : ℤ) :
    (∃ v : Fin 10 → ℤ, squareEqs (z : ℚ) (fun i => (v i : ℚ))) ↔ 0 ≤ z := by
  rw [Reduction.four_squares]
  constructor
  · rintro ⟨v, ha, hb, hc, hd, he, hf, hg⟩
    refine ⟨v 0, v 1, v 2, v 3, ?_⟩
    have h : (v 0 : ℚ)^2 + (v 1 : ℚ)^2 + (v 2 : ℚ)^2 + (v 3 : ℚ)^2 = (z : ℚ) := by
      rw [sq, sq, sq, sq, ha, hb, hc, hd, he, add_assoc, hf, hg]
    exact_mod_cast h
  · rintro ⟨a,b,c,d,rfl⟩
    refine ⟨![a,b,c,d,a*a,b*b,c*c,d*d,a*a+b*b,c*c+d*d], ?_⟩
    simp [squareEqs, sq, add_assoc]

end Squares

def indices (k : ℕ) : List (Option (Fin k)) := none :: (List.finRange k).map some

private lemma mem_indices (i : Option (Fin k)) : i ∈ indices k := by
  cases i <;> simp [indices, List.mem_finRange]

def squares (H : Poly k) (i : Option (Fin k)) : List (Gate (Wire H)) :=
  squareGates (loc H (input i)) (fun a => .inr (i,a))

def gates (H : Poly k) : List (Gate (Wire H)) :=
  .zero (loc H .zero) :: .zero (loc H H) ::
    (emit (loc H) H ++ (indices k).flatMap (squares H))

def zeroGates (H : Poly k) : List (Gate (Wire H)) :=
  .zero (endpoint H) :: gates H

private lemma solves_gates (H : Poly k) (x : Wire H → ℚ) :
    Solves (gates H) x ↔ x (loc H .zero) = 0 ∧ x (loc H H) = 0 ∧
      Solves (emit (loc H) H) x ∧ ∀ i, squareEqs (x (loc H (input i)))
        (fun a => x (.inr (i,a))) := by
  simp only [gates, solves_cons, Holds, solves_append]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h i
    rw [← squareGates_iff]
    exact fun g hg => h g (List.mem_flatMap.mpr ⟨i, mem_indices i, hg⟩)
  · intro h g hg
    obtain ⟨i, _, hgi⟩ := List.mem_flatMap.mp hg
    exact (squareGates_iff x _ _).mpr (h i) g hgi

/-- Even when no external endpoint is specified, the solution enforces a natural
endpoint and natural witnesses. -/
theorem inputs_nat {H : Poly k} {x : Wire H → ℚ} (hx : Solves (gates H) x)
    (hi : ∀ j, ∃ z : ℤ, x j = ↑z) (i : Option (Fin k)) :
    ∃ a : ℕ, x (loc H (input i)) = ↑a := by
  choose z hz using hi
  have he := (solves_gates H x).mp hx |>.2.2.2 i
  simp only [hz] at he
  let w := loc H (input i)
  have hp : 0 ≤ z w := (squareEqs_int _).mp ⟨fun j => z (.inr (i,j)), he⟩
  refine ⟨(z w).toNat, ?_⟩
  rw [hz]
  exact_mod_cast (Int.toNat_of_nonneg hp).symm

/-- The circuit is fixed before either external input is supplied. Every register,
including each of the four-square auxiliaries, is integral on the right-hand side. -/
theorem gates_iff (H : Poly k) (E m : ℕ) :
    (∃ y, eval H E m y = 0) ↔
    ∃ x : Wire H → ℚ, Solves (gates H) x ∧ x (code H) = ↑E ∧
      x (endpoint H) = ↑m ∧ ∀ j, ∃ z : ℤ, x j = ↑z := by
  constructor
  · rintro ⟨y, hy⟩
    have hp (i : Option (Fin k)) : 0 ≤ eval (input i) E m y := by
      cases i <;> simp [input, eval]
    choose v hv using fun i => (squareEqs_int _).mpr (hp i)
    let z : Wire H → ℤ := Sum.elim (fun q => eval q.val E m y) (fun a => v a.1 a.2)
    let x : Wire H → ℚ := fun j => (z j : ℚ)
    have hloc (q : Poly k) (hq : q ∈ support H) :
        x (loc H q) = (eval q E m y : ℚ) := by
      rw [loc, dif_pos hq]
      rfl
    have hnode (q : Poly k) (hq : q ∈ nodes H) :
        x (loc H q) = (eval q E m y : ℚ) :=
      hloc q (by simp [support, hq])
    have hz : x (loc H .zero) = 0 := by
      rw [hloc .zero (by simp [support]), eval, Int.cast_zero]
    refine ⟨x, ?_, ?_, ?_, fun j => ⟨z j, rfl⟩⟩
    · apply (solves_gates H x).mpr
      refine ⟨hz, ?_, emit_complete _ _ E m y hz H hnode, ?_⟩
      · rw [hnode _ (self_node H), hy, Int.cast_zero]
      · intro i
        rw [hloc _ (input_mem H i)]
        exact hv i
    · rw [← loc_code H, hloc .code (by simp [support]), eval, Int.cast_natCast]
    · rw [endpoint, hloc .endpoint (input_mem H none), eval, Int.cast_natCast]
  · rintro ⟨x, hx, hE, hm, hi⟩
    choose y hy using fun i => inputs_nat hx hi (some i)
    refine ⟨y, ?_⟩
    obtain ⟨hz, hH, he, _⟩ := (solves_gates H x).mp hx
    have h := emit_sound (loc H) x E m y hz (by rwa [loc_code]) hm hy H he
    rw [hH] at h
    exact_mod_cast h.symm

/-- Specialization used in the primary reduction. The endpoint wire is constrained
by an actual zero gate, so only the code needs an external equality. -/
theorem zeroGates_iff (H : Poly k) (E : ℕ) :
    (∃ y, eval H E 0 y = 0) ↔
    ∃ x : Wire H → ℚ, Solves (zeroGates H) x ∧ x (code H) = ↑E ∧
      ∀ j, ∃ z : ℤ, x j = ↑z := by
  rw [gates_iff]
  simp only [zeroGates, solves_cons, Holds, Nat.cast_zero]
  constructor
  · rintro ⟨x, hx, hE, hm, hi⟩
    exact ⟨x, ⟨hm, hx⟩, hE, hi⟩
  · rintro ⟨x, ⟨hm, hx⟩, hE, hi⟩
    exact ⟨x, hx, hE, hm, hi⟩

end LinearTest.PolyGate
