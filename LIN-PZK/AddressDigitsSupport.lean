import AddressDigits
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
## Address marginals and support sizes in Lemma 3.2

The symbol digits may have any joint law arising from an input-dependent word.
There are eight position digits. The number of symbol digits is a parameter so
that the statements also apply when a larger field supplies the symbols.

Each query law is expressed by a length-N list with repetitions. The support
bound counts full query lists together with predicates. The two calculations
have different domains because marginal uniformity does not imply independence.
-/
namespace PZK.AddressDigits
open Finset
open scoped BigOperators

abbrev Position (L : ℕ) := Fin (L^8)
abbrev Symbols (L d : ℕ) := Position L → Fin d → ZMod L

variable {L d : ℕ} [NeZero L]

/-- A digit's least nonnegative representative is an external address. -/
def address (a : ZMod L) : Position L :=
  ⟨a.val, a.val_lt.trans_le (by
    simpa only [pow_one] using Nat.pow_le_pow_right (NeZero.pos L) (show 1 ≤ 8 by decide))⟩

/-- The same list supplies the integrals of all real-valued test functions. -/
def HasList {Ω : Type} [Fintype Ω] (q : Ω → Position L) : Prop :=
  ∃ entries : Position L → Position L, ∀ f : Position L → ℝ,
    (𝔼 w, f (q w)) = 𝔼 j, f (entries j)

omit [NeZero L] in
theorem HasList.actual {Ω : Type} [Fintype Ω] {q : Ω → Position L} (h : HasList q) :
    ∃ entries : List (Position L), entries.length = L^8 ∧
      ∀ f : Position L → ℝ, (𝔼 w, f (q w)) = 𝔼 j, f (entries.get j) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨List.ofFn a,List.length_ofFn,fun f => ?_⟩
  rw [ha]
  exact Fintype.expect_equiv (Fin.castOrderIso List.length_ofFn).toEquiv.symm _ _
    (fun j => by rw [List.get_ofFn]; rfl)

omit [NeZero L] in
/-- Every local circuit query, including the global address, the position
and either kind of digit, is just a function of the uniform position. -/
theorem local_marginal (q : Position L → Position L) : HasList q := ⟨q,fun _ => rfl⟩

/-- The uniform second input is indexed by `none`. The other choices correspond
to symbol digits, each sampled with its own multiplicities. -/
def second (s : Symbols L d) : Option (Fin d) → Position L → ZMod L
  | none, j => digit j 0
  | some i, j => s j i

theorem second_uniform (s : Symbols L d) (f : ZMod L → ℝ) :
    (𝔼 j, f (second s none j)) = 𝔼 c, f c := uniform 0 f

theorem translated (c : ZMod L) (f : ZMod L → ℝ) :
    (𝔼 a, f (a+c)) = 𝔼 a, f a :=
  Fintype.expect_equiv (Equiv.addRight c) _ _ (fun _ => rfl)

/-- Even a constant or concentrated symbol digit gives a uniform sum address. -/
theorem sum_uniform (c : Position L → ZMod L) (f : ZMod L → ℝ) :
    (𝔼 j, 𝔼 a, f (a + c j)) = 𝔼 a, f a := by
  simp only [translated, Fintype.expect_const]

inductive AddQuery
  | first
  | second
  | total
  | fixed

def addAddress (c : Position L → ZMod L) (q : AddQuery) (w : Position L × ZMod L) :
    Position L :=
  match q with
  | .first => address w.2
  | .second => address (c w.1)
  | .total => address (w.2 + c w.1)
  | .fixed => 0

/-- The four query roles of (25). The D probe is present even without a carry. -/
theorem addition_marginal (c : Position L → ZMod L) (q : AddQuery) :
    HasList (addAddress c q) := by
  cases q with
  | first =>
    refine ⟨fun j => address (digit j 0),fun f => ?_⟩
    rw [← univ_product_univ, expect_product]
    simp only [addAddress, Fintype.expect_const]
    exact (uniform 0 (fun a => f (address a))).symm
  | second =>
    refine ⟨fun j => address (c j),fun f => ?_⟩
    rw [← univ_product_univ, expect_product]
    simp only [addAddress, Fintype.expect_const]
  | total =>
    refine ⟨fun j => address (digit j 0),fun f => ?_⟩
    rw [← univ_product_univ, expect_product]
    exact (sum_uniform c (fun a => f (address a))).trans (uniform 0 _).symm
  | fixed =>
    exact ⟨fun _ => 0,fun f => by simp only [addAddress,Fintype.expect_const]⟩

/-- Covers both endpoints of (26) and its two unindexed queries. -/
theorem increment_marginal (q : ZMod L → Position L) : HasList q :=
  ⟨fun j => q (digit j 0),fun f => (uniform 0 (f ∘ q)).symm⟩

/-- The query list and predicate of an addition subtest may use the two
operands, the reduced sum and the carry. They do not see the seed position. -/
abbrev AddData (L : ℕ) := ZMod L × ZMod L × ZMod L × ℕ
abbrev StepData (L : ℕ) := ZMod L × ZMod L × ℕ
abbrev LocalData (L d : ℕ) := Position L × (Fin 8 → ZMod L) × (Fin d → ZMod L)

def addData (a c : ZMod L) : AddData L := (a,c,a+c,(a.val+c.val)/L)
def stepData (a : ZMod L) : StepData L := (a,a+1,(a.val+1)/L)
def localData (s : Symbols L d) (j : Position L) : LocalData L d := (j,digit j,s j)

variable {T Y : Type}

/-- The three kinds of raw samples. In the middle summand, both the position
supplying the second input and the independent first input are retained. -/
abbrev Sample (T : Type) (L d : ℕ) :=
  (T × Position L) ⊕ (Option (Fin d) × Position L × ZMod L) ⊕ ZMod L

abbrev Compressed (T : Type) (L d : ℕ) :=
  (T × Position L) ⊕ (Option (Fin d) × ZMod L × ZMod L) ⊕ ZMod L

def compress (s : Symbols L d) : Sample T L d → Compressed T L d
  | .inl p => .inl p
  | .inr (.inl (k,j,a)) => .inr (.inl (k,a,second s k j))
  | .inr (.inr a) => .inr (.inr a)

/-- The codomain can be an entire tuple of queries together with its predicate. -/
def emit (s : Symbols L d) (cert : T → LocalData L d → Y)
    (add : Option (Fin d) → AddData L → Y) (inc : StepData L → Y) :
    Compressed T L d → Y
  | .inl (t,j) => cert t (localData s j)
  | .inr (.inl (k,a,c)) => add k (addData a c)
  | .inr (.inr a) => inc (stepData a)

private theorem factor_bound {A B : Type} [Fintype B] (f : A → B) (g : B → Y) :
    (Set.range (g ∘ f)).ncard ≤ Fintype.card B := by
  refine (Set.ncard_le_ncard (Set.range_comp_subset_range f g)).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (f := g) (s := Set.univ)).trans_eq
    ((Set.ncard_univ B).trans Nat.card_eq_fintype_card)

theorem addition_support (c : Position L → ZMod L) (g : AddData L → Y) :
    (Set.range (fun w : Position L × ZMod L => g (addData w.2 (c w.1)))).ncard ≤ L^2 := by
  have h := factor_bound (fun w : Position L × ZMod L => (w.2,c w.1))
    (fun ac => g (addData ac.1 ac.2))
  rwa [Fintype.card_prod,ZMod.card,← sq] at h

theorem increment_support (g : StepData L → Y) :
    (Set.range (fun a => g (stepData a))).ncard ≤ L := by
  have h := factor_bound (id : ZMod L → ZMod L) (fun a => g (stepData a))
  rwa [ZMod.card] at h

theorem local_support (s : Symbols L d) (g : LocalData L d → Y) :
    (Set.range (fun j => g (localData s j))).ncard ≤ L^8 := by
  have h := factor_bound (id : Position L → Position L) (fun j => g (localData s j))
  rwa [Fintype.card_fin] at h

theorem support [Fintype T] (s : Symbols L d) (cert : T → LocalData L d → Y)
    (add : Option (Fin d) → AddData L → Y) (inc : StepData L → Y) :
    (Set.range (emit s cert add inc ∘ compress s)).ncard ≤
      Fintype.card T * L^8 + ((d+1)*L^2 + L) := by
  have h := factor_bound (compress s) (emit s cert add inc)
  simpa only [Compressed,Position,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_option,ZMod.card,sq] using h

theorem linear_support [Fintype T] (s : Symbols L d) (cert : T → LocalData L d → Y)
    (add : Option (Fin d) → AddData L → Y) (inc : StepData L → Y) :
    (Set.range (emit s cert add inc ∘ compress s)).ncard ≤
      (Fintype.card T + d + 2) * L^8 := by
  have h2 : L^2 ≤ L^8 := Nat.pow_le_pow_right (NeZero.pos _) (by decide)
  have h1 : L ≤ L^8 := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (NeZero.pos L) (show 1 ≤ 8 by decide)
  have h := add_le_add (Nat.mul_le_mul_left (d+1) h2) h1
  apply (support s cert add inc).trans
  exact (Nat.add_le_add_left h _).trans_eq (by ring)

end PZK.AddressDigits
