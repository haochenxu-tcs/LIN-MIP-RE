import PTCore

/-!
# Resource semantics of bounded programs

The extra natural number m is a capacity for the input word, argument
registers and fixed literals, in binary cells. Charges are conservative
budgets and also reserve the result buffer. Finite tables and alphabets
are part of the program. Branches pay for the selected arm. Loops pay for
each body invocation including an allowance for the counter and history.
-/
noncomputable section
namespace Fast
open LinearTest
open scoped Classical BigOperators
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option Elab.async false

namespace Meter
inductive Rate : (ℕ → ℕ) → Prop where
  | num (k : ℕ) : Rate (fun _ => k)
  | input : Rate (fun m => m)
  | add {a b} (h : Rate a) (k : Rate b) : Rate (fun m => a m + b m)
  | mul {a b} (h : Rate a) (k : Rate b) : Rate (fun m => a m * b m)
  | pow {a} (h : Rate a) (d : ℕ) : Rate (fun m => a m ^ d)

namespace Rate
variable {a b : ℕ → ℕ}

theorem mono (h : Rate a) : Monotone a := by
  induction h with
  | num => exact monotone_const
  | input => exact monotone_id
  | add _ _ p q => exact fun _ _ h => Nat.add_le_add (p h) (q h)
  | mul _ _ p q => exact fun _ _ h => Nat.mul_le_mul (p h) (q h)
  | pow _ _ p => exact fun _ _ h => Nat.pow_le_pow_left (p h) _

theorem subst (h : Rate a) (k : Rate b) : Rate (fun m => a (b m)) := by
  induction h with
  | num => exact .num _
  | input => exact k
  | add _ _ p q => exact .add p q
  | mul _ _ p q => exact .mul p q
  | pow _ _ p => exact .pow p _

theorem small (h : Rate a) {e : Env} {u : e.X → ℕ} (k : Small e u) :
    Small e (fun x => a (u x)) := by
  induction h with
  | num => exact .const _
  | input => exact k
  | add _ _ p q => exact .add p q
  | mul _ _ p q => exact .mul p q
  | pow _ _ p => exact .pow p _

theorem sum {I : Type} [Fintype I] {g : I → ℕ → ℕ} (h : ∀ i, Rate (g i)) :
    Rate (fun m => ∑ i, g i m) := by
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Rate.num 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i) ih
end Rate

abbrev Cost (e : Env) := e.X → ℕ → ℕ

def Capped (e : Env) (t : Cost e) :=
  ∃ g : ℕ → ℕ, Rate g ∧ ∀ x m, (e.word x).length ≤ m → t x m ≤ g m

def bound (a b m : ℕ) := a * (m+1)^b

theorem rateBound (a b : ℕ) : Rate (bound a b) :=
  .mul (.num a) (.pow (.add .input (.num 1)) b)

def reserve {X : Type} (u : X → ℕ → ℕ) : X → ℕ → ℕ :=
  fun x m => (u x m + 2)^4

def combine {X : Type} (u v : X → ℕ → ℕ) : X → ℕ → ℕ :=
  reserve (fun x m => u x m + v x m)

def gather {I X : Type} [Finite I] (t : I → X → ℕ → ℕ) : X → ℕ → ℕ :=
  letI := Fintype.ofFinite I
  reserve (fun x m => ∑ i : I, (t i x m + 1))

def repeatCost {X : Type} (n : X → ℕ) (extra : ℕ → ℕ)
    (t : (Σ x, Fin (n x)) → ℕ → ℕ) : X → ℕ → ℕ :=
  fun x m => ∑ i : Fin (n x), (t ⟨x,i⟩ (m + n x + extra m) + 1)

def columnsCost {X A B : Type} (p : Time.Program A B) (t : X → ℕ → ℕ) :=
  combine t (fun x m => p.time (t x m))

/-- Use the original timed deduplication, integer ceiling and copying
routine, padding both row count and row width by the input allowance. -/
def resampleCost {X : Type} (t : X → ℕ → ℕ) :=
  combine t (fun x m => PZK.ResampleList.clock (t x m) (t x m))

theorem clockRate : Rate (fun m => PZK.ResampleList.clock m m) := by
  unfold PZK.ResampleList.clock PZK.ResampleList.budget PZK.ResampleList.prepareCost
    PZK.ResampleList.uniqueCost PZK.ResampleList.rowMax PZK.ResampleList.rowCost
    PZK.ResampleList.capacity PZK.ResampleList.scanCost
  repeat' first | exact Rate.input | exact Rate.num _ | apply Rate.add | apply Rate.mul

theorem time_mono {A B : Type} (p : Time.Program A B) : Monotone p.time := by
  intro m n h
  have pass : Time.Program.pass m ≤ Time.Program.pass n :=
    Nat.mul_le_mul_left 2 (Nat.succ_le_succ h)
  induction p with
  | table | scanL => exact pass
  | report | next => exact Nat.mul_le_mul_left _ pass
  | seq _ _ a b => exact Nat.add_le_add a b
  | both _ _ a b => exact Nat.add_le_add (Nat.add_le_add a b) (Nat.mul_le_mul_left _ pass)
  | loop _ a => exact Nat.add_le_add pass (Nat.mul_le_mul h (Nat.add_le_add a pass))

namespace Capped
variable {e : Env} {u v : Cost e}

theorem input : Capped e (fun _ m => m+1) :=
  ⟨_,.add .input (.num 1),fun _ _ _ => le_rfl⟩

theorem ofSmall {f : e.X → ℕ} (h : Small e f) : Capped e (fun x _ => f x) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨_,rateBound a b,fun x _ hx => (h x).trans ((rateBound a b).mono hx)⟩

theorem add (h : Capped e u) (k : Capped e v) : Capped e (fun x m => u x m + v x m) := by
  obtain ⟨_,p,h⟩ := h
  obtain ⟨_,q,k⟩ := k
  exact ⟨_,p.add q,fun x m hx => Nat.add_le_add (h x m hx) (k x m hx)⟩

theorem room (h : Capped e u) : Capped e (reserve u) := by
  obtain ⟨_,p,h⟩ := h
  exact ⟨_,(p.add (.num 2)).pow 4,
    fun x m hx => Nat.pow_le_pow_left (Nat.add_le_add_right (h x m hx) 2) 4⟩

theorem both (h : Capped e u) (k : Capped e v) : Capped e (combine u v) :=
  (h.add k).room

theorem resampling (h : Capped e u) : Capped e (resampleCost u) := by
  refine h.both ?_
  obtain ⟨_,r,h⟩ := h
  exact ⟨_,clockRate.subst r,fun x m hx => clockRate.mono (h x m hx)⟩

theorem columns {A B : Type} (p : Time.Program A B)
    (h : Capped e u) : Capped e (columnsCost p u) := by
  refine h.both ?_
  obtain ⟨_,r,h⟩ := h
  exact ⟨_,.mul (.num p.coeff) ((r.add (.num 1)).pow p.degree),fun x m hx =>
    (p.polynomial _).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.succ_le_succ (h x m hx)) _))⟩

theorem tuple {I : Type} [Finite I] {t : I → Cost e} (h : ∀ i, Capped e (t i)) :
    Capped e (gather t) := by
  letI := Fintype.ofFinite I
  unfold Capped at h
  choose g hg he using h
  apply room
  refine ⟨_,Rate.sum (g := fun i m => g i m + 1) (fun i => (hg i).add (.num 1)),?_⟩
  intro x m hx
  exact Finset.sum_le_sum fun i _ => Nat.succ_le_succ (he i x m hx)

theorem cut {p : e.X → Prop} [∀ x, Decidable (p x)]
    {t : Cost (e.restrict p)} {s : Cost (e.restrict (fun x => ¬p x))}
    (h : Capped (e.restrict p) t) (k : Capped (e.restrict (fun x => ¬p x)) s) :
    Capped e (fun x m => if hx : p x then t ⟨x,hx⟩ m else s ⟨x,hx⟩ m) := by
  obtain ⟨_,r,h⟩ := h
  obtain ⟨_,q,k⟩ := k
  refine ⟨_,r.add q, fun x m hx => ?_⟩
  dsimp only
  split
  · exact (h ⟨x,by assumption⟩ m hx).trans (Nat.le_add_right _ _)
  · exact (k ⟨x,by assumption⟩ m hx).trans (Nat.le_add_left _ _)

theorem key {I : Type} [Finite I] {k : e.X → I}
    {t : ∀ i, Cost (e.restrict (fun x => k x = i))}
    (h : ∀ i, Capped (e.restrict (fun x => k x = i)) (t i)) :
    Capped e (fun x m => t (k x) ⟨x,rfl⟩ m) := by
  letI := Fintype.ofFinite I
  unfold Capped at h
  choose g hg he using h
  refine ⟨_,Rate.sum hg,fun x m hx => ?_⟩
  exact (he (k x) ⟨x,rfl⟩ m hx).trans
    (Finset.single_le_sum (f := fun i => g i m) (fun i _ => Nat.zero_le _) (Finset.mem_univ _))

theorem iteration {n : e.X → ℕ} {extra : ℕ → ℕ} {t : Cost (e.idx n)}
    (hn : Small e n) (hr : Rate extra) (h : Capped (e.idx n) t) :
    Capped e (repeatCost n extra t) := by
  obtain ⟨g,r,h⟩ := h
  obtain ⟨a,b,hn⟩ := hn
  have p := rateBound a b
  refine ⟨_,p.mul ((r.subst ((Rate.input.add p).add hr)).add (.num 1)),?_⟩
  intro x m hx
  have hm := (hn x).trans (p.mono hx)
  unfold repeatCost
  refine (Finset.sum_le_card_nsmul _ _ (g (m+bound a b m+extra m)+1) ?_).trans ?_
  · intro i _
    exact Nat.succ_le_succ ((h ⟨x,i⟩ (m+n x+extra m)
      (le_trans hx ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))).trans
      (r.mono (Nat.add_le_add_right (Nat.add_le_add_left hm m) _)))
  · simp only [Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hm

theorem reindex {d : Env} {p : d.X → e.X} (h : Capped e u)
    (hw : ∀ y, e.word (p y) = d.word y) :
    Capped d (fun y => u (p y)) := by
  obtain ⟨_,a,h⟩ := h
  exact ⟨_,a,fun y m hm => h (p y) m (by rwa [hw])⟩

end Capped

def storeCost (a b k c d : ℕ) (m : ℕ) := (bound a b m+1) * (k+1) * bound c d m

/-- A program and its charge are tied together by the rules of the calculus.
The result in each rule is specified by its denotation. The time function
is determined by the instructions, counter values and the loop bounds. -/
inductive Billed : (e : Env) → {A : Type} → (e.X → A) → Cost e → Prop where
  | arg {e : Env} {A : Type} {f : e.X → A} (h : e.input f) : Billed e f (fun _ m => m+1)
  | const {e : Env} {A : Type} (a : A) : Billed e (fun _ => a) (fun _ m => m+1)
  | pull {e d : Env} {A : Type} {f : e.X → A} {U : Cost e} (h : Billed e f U) (p : d.X → e.X)
      (hw : ∀ y, e.word (p y) = d.word y)
      (hi : ∀ {B : Type} (g : e.X → B), e.input g → d.input (fun y => g (p y))) :
      Billed d (fun y => f (p y)) (fun y => U (p y))
  | stack {e : Env} {f : PZK.Word → ℕ → ℕ → List ℕ} (M : PolyStack.Machine) (C D : ℕ)
      (h : ∀ x r i, M.run C D x r i = f x r i) :
      Billed e (fun x => f (e.word x) 0 0) (reserve (fun x m => m + 1 + PolyStack.budget C D (e.word x)))
  | num {e : Env} {f : e.X → List ℕ} {U : Cost e} (h : Billed e f U) : Billed e (fun x => PZK.stackNumber (f x)) (reserve U)
  | len {e : Env} {A : Type} {f : e.X → List A} {U : Cost e} (h : Billed e f U) :
      Billed e (fun x => (f x).length) (reserve U)
  | table {e : Env} {A B : Type} [Finite A] {f : e.X → A} {U : Cost e} (h : Billed e f U) (F : A → B) :
      Billed e (fun x => F (f x)) (reserve U)
  | pair {e : Env} {A B : Type} {f : e.X → A} {g : e.X → B} {U : Cost e} (h : Billed e f U) {V : Cost e} (k : Billed e g V) :
      Billed e (fun x => (f x,g x)) (combine U V)
  | tuple {e : Env} {I A : Type} [Finite I] {f : e.X → I → A}
      {U : I → Cost e} (h : ∀ i, Billed e (fun x => f x i) (U i)) : Billed e f (gather U)
  | get {e : Env} {I A : Type} [Finite I] {f : e.X → I → A} {U : Cost e} (h : Billed e f U) (i : I) :
      Billed e (fun x => f x i) (reserve U)
  | select {e : Env} {A : Type} {c : e.X → Bool} {U : Cost e} (h : Billed e c U) {f g : e.X → A}
      {V : Cost e} (hf : Billed e f V) {W : Cost e} (hg : Billed e g W) : Billed e (fun x => if c x then f x else g x) (combine U (combine V W))
  | split {e : Env} {A : Type} {p : e.X → Prop} [∀ x, Decidable (p x)] {f : e.X → A}
      {U : Cost e} (h : Billed e (fun x => decide (p x)) U)
      {V : Cost (e.restrict p)} (ht : Billed (e.restrict p) (fun y => f y.1) V)
      {W : Cost (e.restrict (fun x => ¬p x))} (hf : Billed (e.restrict (fun x => ¬p x)) (fun y => f y.1) W) : Billed e f (combine U (fun x m => if hx : p x then V ⟨x,hx⟩ m else W ⟨x,hx⟩ m))
  | casesOnKey {e : Env} {A I : Type} [Finite I] {f : e.X → A} {k : e.X → I}
      {U : Cost e} (h : Billed e k U) {V : ∀ i, Cost (e.restrict (fun x => k x = i))} (hs : ∀ i, Billed (e.restrict (fun x => k x = i)) (fun y => f y.1) (V i)) : Billed e f (combine U (fun x m => V (k x) ⟨x,rfl⟩ m))
  | add {e : Env} {f g : e.X → ℕ} {U : Cost e} (h : Billed e f U) {V : Cost e} (k : Billed e g V) : Billed e (fun x => f x + g x) (combine U V)
  | mul {e : Env} {f g : e.X → ℕ} {U : Cost e} (h : Billed e f U) {V : Cost e} (k : Billed e g V) : Billed e (fun x => f x * g x) (combine U V)
  | mod {e : Env} {f g : e.X → ℕ} {U : Cost e} (h : Billed e f U) {V : Cost e} (k : Billed e g V) : Billed e (fun x => f x % g x) (combine U V)
  | div {e : Env} {f g : e.X → ℕ} {U : Cost e} (h : Billed e f U) {V : Cost e} (k : Billed e g V) : Billed e (fun x => f x / g x) (combine U V)
  | sub {e : Env} {f g : e.X → ℕ} {U : Cost e} (h : Billed e f U) {V : Cost e} (k : Billed e g V) : Billed e (fun x => f x - g x) (combine U V)
  | lt {e : Env} {f g : e.X → ℕ} {U : Cost e} (h : Billed e f U) {V : Cost e} (k : Billed e g V) : Billed e (fun x => decide (f x < g x)) (combine U V)
  | eq {e : Env} {f g : e.X → ℕ} {U : Cost e} (h : Billed e f U) {V : Cost e} (k : Billed e g V) : Billed e (fun x => decide (f x = g x)) (combine U V)
  | testBit {e : Env} {f g : e.X → ℕ} {U : Cost e} (h : Billed e f U) {V : Cost e} (k : Billed e g V) : Billed e (fun x => (f x).testBit (g x)) (combine U V)
  | pow {e : Env} {f g : e.X → ℕ} {U : Cost e} (h : Billed e f U) {V : Cost e} (k : Billed e g V) (hb : Small e g) : Billed e (fun x => f x ^ g x) (combine (combine U V) (fun x _ => g x))
  | tabulate {e : Env} {A : Type} (n : e.X → ℕ) {f : ∀ x, Fin (n x) → A}
      {U : Cost e} (hn : Billed e n U) (hb : Small e n)
      {V : Cost (e.idx n)} (h : Billed (e.idx n) (fun y => f y.1 y.2) V) : Billed e (fun x => List.ofFn (f x)) (combine U (repeatCost n (fun _ => 0) V))
  | atFin {e : Env} {A : Type} {v : e.X → List A} {U : Cost e} (h : Billed e v U) {j : e.X → ℕ}
      {V : Cost e} (k : Billed e j V) (l : ∀ x, j x < (v x).length) : Billed e (fun x => (v x)[j x]'(l x)) (combine U V)
  | sum {e : Env} {v : e.X → List ℕ} {U : Cost e} (h : Billed e v U) : Billed e (fun x => (v x).sum) (reserve U)
  | binary {e : Env} {v : e.X → List Bool} {U : Cost e} (h : Billed e v U) :
      Billed e (fun x => (BitVec.ofBoolListLE (v x)).toNat) (reserve U)
  | equal {e : Env} {A : Type} [Finite A] [DecidableEq A] {f g : e.X → List A}
      {U : Cost e} (h : Billed e f U) {V : Cost e} (k : Billed e g V) : Billed e (fun x => decide (f x = g x)) (combine U V)
  | bitsList {e : Env} {A : Type} [Finite A] [DecidableEq A] {f : e.X → List (List A)}
      {U : Cost e} (h : Billed e f U) : Billed e (fun x => PZK.ResampleList.bits (f x)) (resampleCost U)
  | resample {e : Env} {A : Type} [Finite A] [DecidableEq A] {f : e.X → List (List A)}
      {U : Cost e} (h : Billed e f U) {d : e.X → List A} {i : e.X → ℕ} {V : Cost e} (hd : Billed e d V) {W : Cost e} (hi : Billed e i W) :
      Billed e (fun x => PZK.ResampleList.lookup (f x) (d x) (i x)) (resampleCost (combine U (combine V W)))
  | columns {e : Env} {A B : Type} [Finite A] [Finite B] (p : Time.Program A B)
      {n : e.X → ℕ} {f : ∀ x, Fin (n x) → A}
      {U : Cost e} (h : Billed e (fun x => List.ofFn (f x)) U) :
      Billed e (fun x => List.ofFn (p.eval (n x) (f x))) (columnsCost p U)
  | prefix {e : Env} {I : Type} [Finite I] (n : e.X → ℕ) {v : ∀ x, Fin (n x) → I → ℕ}
      {U : Cost e} (hn : Billed e n U) {c d : ℕ} (hb : ∀ x, n x ≤ bound c d (e.word x).length)
      {a b : ℕ} (hw : ∀ x i j, (v x i j).size ≤ a * ((e.word x).length+1)^b)
      {Z : Cost (e.past n v)} (h : Billed (e.past n v) (fun y => v y.1 y.2) Z) :
      Billed e (fun x => List.ofFn (v x)) (combine U (repeatCost n (storeCost a b (Nat.card I) c d) Z))
  | greatest {e : Env} {n : e.X → ℕ} {p : e.X → ℕ → Prop} [∀ x, DecidablePred (p x)]
      {U : Cost e} (h : Billed e n U) (b : Small e n)
      {V : Cost (e.idx (fun x => n x+1))} (k : Billed (e.idx (fun x => n x+1)) (fun y => decide (p y.1 y.2.val)) V) :
      Billed e (fun x => Nat.findGreatest (p x) (n x)) (combine U (repeatCost (fun x => n x+1) (fun _ => 0) V))
  | sumRange {e : Env} {n : e.X → ℕ} {f : e.X → ℕ → ℕ}
      {U : Cost e} (h : Billed e n U) (b : Small e n) {V : Cost (e.idx n)} (k : Billed (e.idx n) (fun y => f y.1 y.2.val) V) :
      Billed e (fun x => ∑ i ∈ Finset.range (n x), f x i) (combine U (repeatCost n (fun _ => 0) V))
  | pairNat {e : Env} {f g : e.X → ℕ} {U : Cost e} (h : Billed e f U) {V : Cost e} (k : Billed e g V) :
      Billed e (fun x => Nat.pair (f x) (g x)) (combine U V)
  | unpairL {e : Env} {f : e.X → ℕ} {U : Cost e} (h : Billed e f U) : Billed e (fun x => (Nat.unpair (f x)).1) (reserve U)
  | unpairR {e : Env} {f : e.X → ℕ} {U : Cost e} (h : Billed e f U) : Billed e (fun x => (Nat.unpair (f x)).2) (reserve U)
  | countTrue {e : Env} {f : e.X → List Bool} {U : Cost e} (h : Billed e f U) : Billed e (fun x => (f x).count true) (reserve U)
  | findBool {e : Env} {f : e.X → List Bool} {U : Cost e} (h : Billed e f U) : Billed e (fun x => (f x).idxOf true) (reserve U)

theorem Billed.capped {e : Env} {A : Type} {f : e.X → A} {t : Cost e}
    (h : Billed e f t) : Capped e t := by
  induction h with
  | arg | const => exact Capped.input
  | pull _ _ hw _ ih => exact ih.reindex hw
  | stack _ C D _ =>
    exact (Capped.input.add (Capped.ofSmall ⟨C,D,fun _ => le_rfl⟩)).room
  | num _ a | len _ a | binary _ a | sum _ a | unpairL _ a | unpairR _ a
  | countTrue _ a | findBool _ a | table _ _ a | get _ _ a => exact a.room
  | pair _ _ a b | add _ _ a b | mul _ _ a b | mod _ _ a b | div _ _ a b
  | sub _ _ a b | eq _ _ a b | lt _ _ a b | testBit _ _ a b | equal _ _ a b
  | pairNat _ _ a b | atFin _ _ _ a b => exact a.both b
  | tuple _ a => exact Capped.tuple a
  | select _ _ _ a b c => exact a.both (b.both c)
  | split _ _ _ a b c => exact a.both (Capped.cut b c)
  | casesOnKey _ _ a b => exact a.both (Capped.key b)
  | pow _ _ h a b => exact (a.both b).both (Capped.ofSmall h)
  | bitsList _ a => exact a.resampling
  | resample _ _ _ a b c => exact (a.both (b.both c)).resampling
  | columns p _ a => exact Capped.columns p a
  | tabulate _ _ h _ a b | sumRange _ h _ a b =>
    exact a.both (Capped.iteration h (.num 0) b)
  | greatest _ h _ a b =>
    exact a.both (Capped.iteration (h.add (.const 1)) (.num 0) b)
  | @«prefix» e I _ n v _ _ c d hn a b _ _ _ g p =>
    have he : Rate (storeCost a b (Nat.card I) c d) :=
      (((rateBound a b).add (.num 1)).mul (.num _)).mul (rateBound c d)
    have hp : Capped (e.idx n) _ := p
    exact g.both (Capped.iteration (e := e) (n := n) ⟨c,d,hn⟩ he hp)

end Meter

open Meter

/-- Cost erasure is reversible. No cost or runtime witness is required from
the user of a bounded program. -/
theorem PT.billed {e : Env} {A : Type} {f : e.X → A} (h : PT e f) :
    ∃ t, Billed e f t := by
  induction h with
  | arg h => exact ⟨_,.arg h⟩
  | const a => exact ⟨_,.const a⟩
  | pull _ p hw hi a =>
    obtain ⟨_,a⟩ := a
    exact ⟨_,.pull a p hw hi⟩
  | stack h =>
    obtain ⟨M,C,D,h⟩ := h
    exact ⟨_,.stack M C D h⟩
  | tuple _ h =>
    choose t ht using h
    exact ⟨_,.tuple (U := t) ht⟩
  | casesOnKey _ _ a h =>
    obtain ⟨_,a⟩ := a
    choose t ht using h
    exact ⟨_,.casesOnKey a (V := t) ht⟩
  | «prefix» n _ hn hw _ a b =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    obtain ⟨c,d,hn⟩ := hn
    obtain ⟨i,j,hw⟩ := hw
    exact ⟨_,.prefix n a (c := c) (d := d) hn (a := i) (b := j) hw b⟩
  | num _ a =>
    obtain ⟨_,a⟩ := a
    exact ⟨_,.num a⟩
  | len _ a =>
    obtain ⟨_,a⟩ := a
    exact ⟨_,.len a⟩
  | sum _ a =>
    obtain ⟨_,a⟩ := a
    exact ⟨_,.sum a⟩
  | binary _ a =>
    obtain ⟨_,a⟩ := a
    exact ⟨_,.binary a⟩
  | bitsList _ a =>
    obtain ⟨_,a⟩ := a
    exact ⟨_,.bitsList a⟩
  | unpairL _ a =>
    obtain ⟨_,a⟩ := a
    exact ⟨_,.unpairL a⟩
  | unpairR _ a =>
    obtain ⟨_,a⟩ := a
    exact ⟨_,.unpairR a⟩
  | countTrue _ a =>
    obtain ⟨_,a⟩ := a
    exact ⟨_,.countTrue a⟩
  | findBool _ a =>
    obtain ⟨_,a⟩ := a
    exact ⟨_,.findBool a⟩
  | get _ F a =>
    obtain ⟨_,a⟩ := a
    exact ⟨_,.get a F⟩
  | table _ F a =>
    obtain ⟨_,a⟩ := a
    exact ⟨_,.table a F⟩
  | columns p _ a =>
    obtain ⟨_,a⟩ := a
    exact ⟨_,.columns p a⟩
  | select _ _ _ a b c =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    obtain ⟨_,c⟩ := c
    exact ⟨_,.select a b c⟩
  | split _ _ _ a b c =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    obtain ⟨_,c⟩ := c
    exact ⟨_,.split a b c⟩
  | resample _ _ _ a b c =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    obtain ⟨_,c⟩ := c
    exact ⟨_,.resample a b c⟩
  | atFin _ _ H a b =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact ⟨_,.atFin a b H⟩
  | pow _ _ H a b =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact ⟨_,.pow a b H⟩
  | greatest _ H _ a b =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact ⟨_,.greatest a H b⟩
  | sumRange _ H _ a b =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact ⟨_,.sumRange a H b⟩
  | tabulate n _ H _ a b =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact ⟨_,.tabulate n a H b⟩
  | pair _ _ a b =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact ⟨_,.pair a b⟩
  | add _ _ a b =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact ⟨_,.add a b⟩
  | mul _ _ a b =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact ⟨_,.mul a b⟩
  | mod _ _ a b =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact ⟨_,.mod a b⟩
  | div _ _ a b =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact ⟨_,.div a b⟩
  | sub _ _ a b =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact ⟨_,.sub a b⟩
  | lt _ _ a b =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact ⟨_,.lt a b⟩
  | eq _ _ a b =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact ⟨_,.eq a b⟩
  | testBit _ _ a b =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact ⟨_,.testBit a b⟩
  | equal _ _ a b =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact ⟨_,.equal a b⟩
  | pairNat _ _ a b =>
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact ⟨_,.pairNat a b⟩

/-- A fixed implementation has a single polynomial upper bound on the entire
domain. In particular, the bound cannot depend on a particular coin string.
The additive parameter covers the largest fixed literal of the program. -/
def Runs (e : Env) {A : Type} (f : e.X → A) (width : e.X → ℕ) : Prop :=
  ∃ t, Billed e f t ∧ ∀ k : ℕ,
    Small e (fun x => t x ((e.word x).length + width x + k))

theorem PT.runs {e : Env} {A : Type} {f : e.X → A} (h : PT e f)
    {width : e.X → ℕ} (hw : Small e width) : Runs e f width := by
  obtain ⟨t,ht⟩ := h.billed
  obtain ⟨g,r,b⟩ := ht.capped
  refine ⟨t,ht,fun k => ?_⟩
  have hl : Small e (fun x => (e.word x).length) :=
    ⟨1,1,fun x => by simp⟩
  refine (r.small ((hl.add hw).add (.const k))).below ?_
  intro x
  exact b x _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

end Fast

namespace Fast.Meter
open LinearTest
set_option maxHeartbeats 850000

/-- A metered execution has precisely the same denotation after erasing
the time indices. -/
theorem Billed.erase {e : Env} {A : Type} {f : e.X → A} {t : Cost e}
    (h : Billed e f t) : PT e f := by
  induction h with
  | arg h => exact .arg h
  | const a => exact .const a
  | pull _ p hw hi a => exact .pull a p hw hi
  | stack M C D h => exact .stack ⟨M,C,D,h⟩
  | tuple _ h => exact .tuple h
  | casesOnKey _ _ a h => exact .casesOnKey a h
  | @«prefix» e I _ n v _ _ c d hn a b hw _ _ g p =>
    exact .prefix n g ⟨c,d,hn⟩ ⟨a,b,hw⟩ p
  | num _ a => exact .num a
  | len _ a => exact .len a
  | sum _ a => exact .sum a
  | binary _ a => exact .binary a
  | bitsList _ a => exact .bitsList a
  | unpairL _ a => exact .unpairL a
  | unpairR _ a => exact .unpairR a
  | countTrue _ a => exact .countTrue a
  | findBool _ a => exact .findBool a
  | get _ F a => exact .get a F
  | table _ F a => exact .table a F
  | columns p _ a => exact .columns p a
  | select _ _ _ a b c => exact .select a b c
  | split _ _ _ a b c => exact .split a b c
  | resample _ _ _ a b c => exact .resample a b c
  | atFin _ _ H a b => exact .atFin a b H
  | pow _ _ H a b => exact .pow a b H
  | greatest _ H _ a b => exact .greatest a H b
  | sumRange _ H _ a b => exact .sumRange a H b
  | tabulate n _ H _ a b => exact .tabulate n a H b
  | pair _ _ a b => exact .pair a b
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b
  | mod _ _ a b => exact .mod a b
  | div _ _ a b => exact .div a b
  | sub _ _ a b => exact .sub a b
  | lt _ _ a b => exact .lt a b
  | eq _ _ a b => exact .eq a b
  | testBit _ _ a b => exact .testBit a b
  | equal _ _ a b => exact .equal a b
  | pairNat _ _ a b => exact .pairNat a b

end Fast.Meter
