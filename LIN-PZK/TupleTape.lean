import TupleViews

/-!
# Indexed binary tapes for local tuple tests

The address law can identify any same-style tokens, within or across
different positions. The query arity, shape dictionary and finite set
of translations depend only on the fixed circuit template. The loss
identity uses the joint law on positions and all eight cyclic roots.
-/

noncomputable section
namespace PZK.Tuple.Template
open LinearTest LinearTest.ChartsRecovery LinearTest.Chart LinearTest.Table8 Finset
open scoped BigOperators Classical

variable {n : ℕ} {R : (Fin n → ℕ) → Prop} (A : Template R)

local instance : Fintype A.Token := A.finite_token

def queryCount := Fintype.card (A.Token × Move)
def queryIndex : A.Token × Move ≃ Fin A.queryCount := Fintype.equivFin _

variable {J Ω : Type} [Fintype Ω] (ty : J → Style) (address : Ω → A.Token → J)

def queries : Tape 8 Style Bin where
  J := J
  Ω := Ω
  ty := ty
  ar _ := A.queryCount
  name i a := address i (A.queryIndex.symm a).1
  off _ a := move (A.queryIndex.symm a).2
  accept _ y := A.judge (fun j t => y (A.queryIndex (j,t))) = true

def bitQueries := binary (A.queries ty address) dec

theorem queries_limited :
    Limited (A.queries ty address) A.queryCount (univ.image move) :=
  fun _ => ⟨le_rfl,fun _ => mem_image_of_mem _ (mem_univ _)⟩

theorem bits_limited :
    Limited (A.bitQueries ty address) (A.queryCount * 101) (univ.image move) :=
  bounded_bits _ _ (A.queries_limited ty address)

variable {M : ℕ}

abbrev Section (M : ℕ) (b : Style) := (Fin (layout b).width → ZMod M) → Bin

def entry {a b : Style} (h : a = b) (u : Section M a) : Section M b :=
  h ▸ u

theorem entry_read {a b : Style} (h : a = b) (u : Section M a) (z : Fin 8 → ZMod M) :
    entry h u (reduced M (layout b).v z) = u (reduced M (layout a).v z) := by
  subst b
  rfl

variable (h : ∀ i j, ty (address i j) = A.style j)

def localBook (f : ∀ j, Section M (ty j)) (i : Ω) : A.Book M :=
  fun j => entry (h i j) (f (address i j))

omit [Fintype Ω] in
theorem observed (f : ∀ j, Section M (ty j)) (i : Ω) (z : Fin 8 → ZMod M) :
    A.visible (A.localBook ty address h f i) z =
    fun j t => f (address i j) (reduced M (layout (ty (address i j))).v (z + red M (move t))) := by
  funext j t
  exact entry_read (h i j) _ _

variable [NeZero M]

theorem query_law (f : Tape.Tables layout (A.queries ty address) M) :
    joint layout (A.queries ty address) M f =
      𝔼 i, Run.rate (A.load (A.localBook ty address h f i)).accept := by
  unfold joint torusLoss
  apply expect_congr rfl
  intro i _
  rw [← A.judge_rate,rate_expect,Run.rate]
  apply expect_congr rfl
  intro z _
  apply congrArg Probe.bad
  dsimp only [queries]
  rw [observed]
  apply congrArg (fun y => A.judge y = true)
  funext j t
  dsimp only
  rw [Equiv.symm_apply_apply]

theorem bit_query_law (f : Tape.Tables layout (A.bitQueries ty address) M) :
    joint layout (A.bitQueries ty address) M f =
      𝔼 i, Run.rate (A.load (A.localBook ty address h
        (ChartsRecovery.unpack layout (A.queries ty address) dec f) i)).accept :=
  (binary_law ..).trans (A.query_law ty address h _)

theorem pack_query_law (f : Tape.Tables layout (A.queries ty address) M) :
    joint layout (A.bitQueries ty address) M
        (ChartsRecovery.pack layout (A.queries ty address) dec enc f) =
      𝔼 i, Run.rate (A.load (A.localBook ty address h f i)).accept :=
  (pack_law _ _ _ _ enc_dec f).trans (A.query_law ty address h f)

end PZK.Tuple.Template
