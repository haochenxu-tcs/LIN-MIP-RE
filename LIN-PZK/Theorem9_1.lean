import PZK

/-!
# Class equality and question length (Theorem 9.1)

The three classes use the same verifier representations and the original
finite-dimensional game semantics. Their definitions do not ask for a
simulator. Question bounds refer to transmitted names, including the
general branch with a polynomially long random tape.

`LIN91.theorem_9_1_of_10_1` uses the proposition in Statement.lean.
`LIN91.Mixed.theorem_9_1` uses the larger implementation model in
Theorem10_1.lean. The latter has a separate type of witnesses.
-/

noncomputable section
namespace LIN91
open LinearTest
open scoped BigOperators
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

abbrev Wins := LinearTest.Language.Wins

/-- Only rows with positive probability count toward the arity bound. -/
def WidthFour (F : PZK.Family) : Prop :=
  ∀ x t, (F x).arity ((F x).draw t) ≤ 4

theorem width_of_oneFour {F : PZK.Family} (h : PZK.OneFour F) : WidthFour F := by
  intro x t
  rcases h x ((F x).draw t) with he | he <;> omega

/-- A bounded fair tape must also implement the choice of port. For
power-of-two arities one can use fresh bits. Otherwise a stack program
selects a port on the same tape as the row. Equality of the joint law
is tested on the public row name and position, allowing repeated names. -/
def FairPorts (S : PZK.Word → Canon.General.Sampler) : Prop :=
  (∀ x r, r < 2^(S x).tape → ∃ k : ℕ, (S x).arity r = 2^k) ∨
  ∃ f, PolyStack.Computes f ∧ ∀ x,
    let U := S x
    let idx := fun j => (f x j 0).length
    (∀ r, r < 2^U.tape → idx r < U.arity r) ∧
    ∀ g : List ℕ → ℕ → ℝ,
      (𝔼 r : Fin (2^U.tape), g (U.name r.val) (idx r.val)) =
        𝔼 r : Fin (2^U.tape), 𝔼 i : Fin (U.arity r.val), g (U.name r.val) i.val

/-- A stack machine and a scanner both emit strings over a fixed finite
alphabet. ScanDigits.bits is the project's binary encoding of these
strings. Count legal labels only and take the bound over all tapes. -/
def StringLog (S : PZK.Word → Canon.General.Sampler) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ x : PZK.Word, 2 ≤ x.length →
    ∀ r, r < 2^(S x).tape →
      ((PZK.ScanDigits.bits ((S x).name r)).length : ℝ) ≤ K * PZK.bits (x.length + 2) ∧
      ∀ i, i < (S x).arity r →
        ((PZK.ScanDigits.bits ((S x).label r i)).length : ℝ) ≤ K * PZK.bits (x.length + 2)

theorem string_injective : Function.Injective PZK.ScanDigits.bits := by
  intro a b h
  apply PZK.ScanDigits.encode_injective
  rw [← PZK.ScanDigits.bits_val, ← PZK.ScanDigits.bits_val, h]

/-- Each constructor fixes the implementation before the input. The
numeric alternative includes both direct and indexed access. Scanners
always output singleton or four-port rows. -/
inductive Verifier where
  | numeric (F : PZK.Family) (V : PZK.Verifier F) (clock : PZK.Clocked V)
  | machine (F : PZK.Family) (S : PZK.Word → Canon.General.Sampler)
      (clock : LinearTest.Language.Machines S) (fair : FairPorts S)
      (models : ∀ x, Nonempty (Canon.General.Models (S x) (F x)))
  | scanner (F : PZK.Family) (S : LinearTest.Language.Scans F)

namespace Verifier

def game : Verifier → PZK.Family
  | .numeric F _ _ => F
  | .machine F _ _ _ _ => F
  | .scanner F _ => F

def Logarithmic : Verifier → Prop
  | .numeric _ V _ => ∃ K : ℝ, 0 < K ∧ ∀ x : PZK.Word, 2 ≤ x.length →
      (V.questions x : ℝ) ≤ K * PZK.bits (x.length + 2)
  | .machine _ S _ _ _ => StringLog S
  | .scanner _ S => StringLog (fun x => (S.rows x).expand)

theorem effective (V : Verifier) : Canon.Renumbered V.game := by
  cases V with
  | numeric _ P _ => exact P.renumbered
  | machine _ _ h _ hm => exact h.effective.renumbered hm
  | scanner _ S => exact S.accessible

end Verifier

/-- The arity and question restrictions are imposed on the very same
device as the yes/no guarantees. No logarithmic coin bound occurs in
the class definitions. -/
structure Model where
  Device : Type 1
  game : Device → PZK.Family
  logarithmic : Device → Prop

namespace Model
variable (M : Model)

def LIN (s : ℝ) : Set PZK.Language :=
  {L | ∃ V : M.Device, Wins (M.game V) s L}

def LIN4 (s : ℝ) : Set PZK.Language :=
  {L | ∃ V : M.Device, Wins (M.game V) s L ∧ WidthFour (M.game V)}

def LIN4Log (s : ℝ) : Set PZK.Language :=
  {L | ∃ V : M.Device, Wins (M.game V) s L ∧ WidthFour (M.game V) ∧ M.logarithmic V}

theorem log_subset (s : ℝ) : M.LIN4Log s ⊆ M.LIN4 s := by
  rintro L ⟨V,hw,h4,_⟩
  exact ⟨V,hw,h4⟩

theorem four_subset (s : ℝ) : M.LIN4 s ⊆ M.LIN s := by
  rintro L ⟨V,hw,_⟩
  exact ⟨V,hw⟩

theorem equalities {s : ℝ} (lower : PZK.RE ⊆ M.LIN4Log s) (upper : M.LIN s ⊆ PZK.RE) :
    M.LIN4Log s = PZK.RE ∧ M.LIN4 s = PZK.RE ∧ M.LIN s = PZK.RE := by
  have lo := lower.trans (M.log_subset s)
  have hi := (M.four_subset s).trans upper
  exact ⟨Set.Subset.antisymm ((M.log_subset s).trans hi) lower,
    Set.Subset.antisymm hi lo, Set.Subset.antisymm upper (lo.trans (M.four_subset s))⟩

end Model

def standard : Model := ⟨Verifier, Verifier.game, Verifier.Logarithmic⟩

abbrev LIN := standard.LIN
abbrev LIN4 := standard.LIN4
abbrev LIN4Log := standard.LIN4Log

/-- Forget the logarithmic and arity bounds for the upper inclusion.
This step uses only the effective game table up to renaming. -/
theorem upper {s : ℝ} (hs : s < 1) : LIN s ⊆ PZK.RE := by
  rintro L ⟨V,h⟩
  exact Canon.Renumbered.upper (Verifier.effective V) hs h.1 h.2

/-- The sharp witness uses numerical public identifiers. Two additional
coins choose the retained position in a four-port row. On a singleton
they can be ignored. Full support makes both cardinalities exact. -/
def Precise (s : ℝ) (L : PZK.Language) : Prop :=
  ∃ (F : PZK.Family) (V : PZK.Verifier F), PZK.Clocked V ∧
    PZK.OneFour F ∧ PZK.Full F ∧ Wins F s L ∧
    (∃ D : ℝ, ∀ x : PZK.Word, 2 ≤ x.length →
      (max (V.questions x) ((F x).tape + 2) : ℕ) ≤ PZK.sharp x.length + D) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ x : PZK.Word, 2 ≤ x.length →
      ((F x).rows : ℝ) ≤ K * PZK.scale x.length ∧
      ((F x).vars : ℝ) ≤ K * PZK.scale x.length)

def Theorem9_1 : Prop :=
  ∃ s : ℝ, 0 < s ∧ s < 1 ∧ LIN4Log s = PZK.RE ∧ LIN4 s = PZK.RE ∧
    LIN s = PZK.RE ∧ ∀ L ∈ PZK.RE, Precise s L

theorem forget_simulation {s : ℝ} {L : PZK.Language} (h : PZK.Precise s L) :
    Precise s L := by
  obtain ⟨F,V,_,_,h14,hfull,clock,⟨hy,hn⟩,lengths,sizes⟩ := h
  refine ⟨F,V,clock,h14,hfull,⟨?_,hn⟩,lengths,sizes⟩
  intro x hx
  obtain ⟨T,hT,_⟩ := hy x hx
  exact ⟨T,hT⟩

theorem precise_in_log {s : ℝ} {L : PZK.Language} (h : Precise s L) : L ∈ LIN4Log s := by
  obtain ⟨F,V,hc,h14,_,hw,⟨D,hD⟩,_⟩ := h
  refine ⟨Verifier.numeric F V hc,hw,width_of_oneFour h14,?_⟩
  change ∃ K : ℝ, 0 < K ∧ ∀ x : PZK.Word, 2 ≤ x.length →
    (V.questions x : ℝ) ≤ K * PZK.bits (x.length + 2)
  refine ⟨1 + |D|, by positivity, fun x hx => ?_⟩
  have hn := PZK.bits_one (n := x.length + 2) (by omega)
  have hl := Real.logb_nonneg (show (1:ℝ) < 2 by norm_num) (PZK.bits_one hx)
  have hb : PZK.bits x.length ≤ PZK.bits (x.length+2) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < x.length))
      (by exact_mod_cast (by omega : x.length ≤ x.length+2))
  refine (Nat.cast_le.mpr (le_max_left _ _)).trans ((hD x hx).trans ?_)
  rw [add_mul,one_mul]
  exact add_le_add ((sub_le_self _ hl).trans hb)
    ((le_abs_self D).trans (le_mul_of_one_le_right (abs_nonneg D) hn))

/-- A sharp lower inclusion alone suffices. Every equality uses its threshold. -/
theorem of_precise {s : ℝ} (hp : 0 < s) (hs : s < 1)
    (p : ∀ L ∈ PZK.RE, Precise s L) : Theorem9_1 := by
  obtain ⟨a,b,c⟩ := standard.equalities (s := s)
    (fun L hL => precise_in_log (p L hL)) (upper hs)
  exact ⟨s,hp,hs,a,b,c,p⟩

theorem theorem_9_1_of_10_1 (h : PZK.Theorem10_1) : Theorem9_1 := by
  obtain ⟨_,hp,hs,_,p⟩ := h
  exact of_precise hp hs (fun L hL => forget_simulation (p L hL))

theorem theorem_9_1_of_short_tape (h : PZK.ShortTapeLower) : Theorem9_1 :=
  theorem_9_1_of_10_1 (PZK.theorem_10_1_of_short_tape h)

namespace Mixed

/-- The additional implementation type is kept separate from the
standard model above. It carries a clock, protocol and public interface. -/
abbrev Program := {V : PZK.Compiled.Program // PZK.Compiled.Uniform V}

def model : Model where
  Device := Sum Verifier Program
  game := Sum.elim Verifier.game (fun V => V.val.game)
  logarithmic := Sum.elim Verifier.Logarithmic (fun V => PZK.Compiled.Logarithmic V.val)

abbrev LIN := model.LIN
abbrev LIN4 := model.LIN4
abbrev LIN4Log := model.LIN4Log

def Precise (s : ℝ) (L : PZK.Language) : Prop :=
  ∃ V : PZK.Compiled.Program, PZK.Compiled.Uniform V ∧ PZK.OneFour V.game ∧
    PZK.Full V.game ∧ Wins V.game s L ∧
    (∃ D : ℝ, ∀ x : PZK.Word, 2 ≤ x.length →
      (max (max (V.aliceBits x) (V.bobBits x)) (V.randomness x) : ℕ)
        ≤ PZK.sharp x.length + D) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ x : PZK.Word, 2 ≤ x.length →
      ((V.game x).rows : ℝ) ≤ K * PZK.scale x.length ∧
      ((V.game x).vars : ℝ) ≤ K * PZK.scale x.length)

def Theorem9_1 : Prop :=
  ∃ s : ℝ, 0 < s ∧ s < 1 ∧ LIN4Log s = PZK.RE ∧ LIN4 s = PZK.RE ∧
    LIN s = PZK.RE ∧ ∀ L ∈ PZK.RE, Precise s L

theorem upper {s : ℝ} (hs : s < 1) : LIN s ⊆ PZK.RE := by
  rintro L ⟨V,h⟩
  change Sum Verifier Program at V
  cases V with
  | inl V => exact Canon.Renumbered.upper (Verifier.effective V) hs h.1 h.2
  | inr V => exact V.val.source.upper hs h.1 h.2

theorem forget_simulation {s : ℝ} {L : PZK.Language} (h : PZK.Compiled.Precise s L) :
    Precise s L := by
  obtain ⟨V,hu,h14,hfull,⟨hy,hn⟩,lengths,sizes⟩ := h
  refine ⟨V,hu,h14,hfull,⟨?_,hn⟩,lengths,sizes⟩
  intro x hx
  obtain ⟨T,hT,_⟩ := hy x hx
  exact ⟨T,hT⟩

theorem precise_in_log {s : ℝ} {L : PZK.Language} (h : Precise s L) : L ∈ LIN4Log s := by
  obtain ⟨V,hu,h14,_,hw,_,_⟩ := h
  let w : Verifier ⊕ Program := .inr ⟨V,hu⟩
  exact ⟨w,hw,width_of_oneFour h14,V.log_questions⟩

/-- All three mixed-model equalities and the quantitative statement,
with one threshold, follow from the unconditional sharp construction. -/
theorem theorem_9_1 : Theorem9_1 := by
  obtain ⟨s,hp,hs,p⟩ := PZK.Compiled.sharp_lower
  have h : ∀ L ∈ PZK.RE, Precise s L := fun L hL => forget_simulation (p L hL)
  obtain ⟨a,b,c⟩ := model.equalities (s := s)
    (fun L hL => precise_in_log (h L hL)) (upper hs)
  exact ⟨s,hp,hs,a,b,c,h⟩

end Mixed
end LIN91
