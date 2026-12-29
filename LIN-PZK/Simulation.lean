import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
## Uniform masking for Section 10.2

Coordinates of a label are in `Bool`, with addition given by XOR. The hidden seed is
a single linear functional chosen uniformly from the whole dual. The simulator
uses three public, independent coin bits, regardless of the size of the dual.
-/
namespace PZK.Simulation

variable {H V : Type}

def zeroLabel : H → Bool := fun _ => false
def plus (x y : H → Bool) : H → Bool := fun i => x i ^^ y i

/-- The dual of the space of binary labels. -/
def Form (H : Type) :=
  { f : (H → Bool) → Bool // ∀ x y, f (plus x y) = (f x ^^ f y) }

namespace Form
instance : CoeFun (Form H) (fun _ => (H → Bool) → Bool) := ⟨fun f => f.val⟩

theorem map_plus (f : Form H) (x y) : f (plus x y) = (f x ^^ f y) := f.property x y

@[simp] theorem map_zero (f : Form H) : f zeroLabel = false := by
  have h := f.map_plus zeroLabel zeroLabel
  rw [show plus (zeroLabel : H → Bool) zeroLabel = zeroLabel from rfl, Bool.xor_self] at h
  exact h

def nil : Form H := ⟨fun _ => false, by intros; rfl⟩
instance : Inhabited (Form H) := ⟨nil⟩
def coord (i : H) : Form H := ⟨fun x => x i, by intros; rfl⟩

private theorem swap (a b c d : Bool) : (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def add (f g : Form H) : Form H :=
  ⟨fun x => f x ^^ g x, by
    intro x y
    dsimp only; rw [f.map_plus, g.map_plus]
    exact swap _ _ _ _⟩

def scale (f : Form H) (t : Bool) : Form H :=
  ⟨fun x => t && f x, by intro x y; dsimp only; rw [f.map_plus, Bool.and_xor_distrib_left]⟩

@[simp] theorem eval_coord (i : H) (x) : (coord i) x = x i := rfl
@[simp] theorem eval_add (f g : Form H) (x) : (add f g) x = (f x ^^ g x) := rfl
@[simp] theorem eval_scale (f : Form H) (t : Bool) (x) : (scale f t) x = (t && f x) := rfl

theorem add_twice (f g : Form H) : (f.add g).add g = f := by
  apply Subtype.ext
  funext x
  change ((f x ^^ g x) ^^ g x) = f x
  simp [Bool.xor_assoc]

private theorem diff {x y : H → Bool} (h : x ≠ y) : ∃ i, x i ≠ y i := by
  apply Classical.byContradiction
  intro hn
  exact h (funext (fun i => Classical.byContradiction (fun he => hn ⟨i, he⟩)))

private theorem xor_true {x y : Bool} (h : x ≠ y) : (x ^^ y) = true := by
  cases x <;> cases y <;> simp_all

theorem prescribe_one {x : H → Bool} (hx : x ≠ zeroLabel) (a : Bool) :
    ∃ f : Form H, f x = a := by
  obtain ⟨i,hi⟩ := diff hx
  have h : x i = true := by simpa [zeroLabel] using hi
  exact ⟨(coord i).scale a, by simp [h]⟩

/-- Two distinct nonzero labels have a dual pair. -/
theorem dual_pair {x y : H → Bool} (hx : x ≠ zeroLabel)
    (hy : y ≠ zeroLabel) (hyx : y ≠ x) :
    ∃ f g : Form H, f x = true ∧ f y = false ∧ g x = false ∧ g y = true := by
  obtain ⟨p,hp⟩ := prescribe_one hx true
  have hn : y ≠ fun i => x i && p y := by
    cases p y <;> simp [hyx, ← show (zeroLabel : H → Bool) = (fun _ => false) from rfl,hy]
  obtain ⟨i,hi⟩ := diff hn
  let g := (coord i).add (p.scale (x i))
  have gx : g x = false := by simp [g,hp]
  have gy : g y = true := xor_true hi
  exact ⟨p.add (g.scale (p y)), g, by simp [gx,hp], by simp [gy], gx, gy⟩

theorem prescribe_two {x y : H → Bool} (hx : x ≠ zeroLabel) (hy : y ≠ zeroLabel)
    (hyx : y ≠ x) (a b : Bool) : ∃ f : Form H, f x = a ∧ f y = b := by
  obtain ⟨f,g,fx,fy,gx,gy⟩ := dual_pair hx hy hyx
  exact ⟨(f.scale a).add (g.scale b), by simp [fx,gx], by simp [fy,gy]⟩

/-- An outside label admits an independent prescribed bit. -/
theorem prescribe_three {x y w : H → Bool} (hx : x ≠ zeroLabel)
    (hy : y ≠ zeroLabel) (hyx : y ≠ x) (hw : w ≠ zeroLabel)
    (hwx : w ≠ x) (hwy : w ≠ y) (hwxy : w ≠ plus x y) (a b c : Bool) :
    ∃ f : Form H, f x = a ∧ f y = b ∧ f w = c := by
  obtain ⟨f,g,fx,fy,gx,gy⟩ := dual_pair hx hy hyx
  have hn : w ≠ fun i => ((x i && f w) ^^ (y i && g w)) := by
    cases f w <;> cases g w <;> simp [hwx,hwy, ← show (zeroLabel : H → Bool) = (fun _ => false) from rfl,hw]
    exact hwxy
  obtain ⟨i,hi⟩ := diff hn
  let t := (coord i).add ((f.scale (x i)).add (g.scale (y i)))
  have tx : t x = false := by simp [t,fx,gx]
  have ty : t y = false := by simp [t,fy,gy]
  have tw : t w = true := xor_true hi
  obtain ⟨p,px,py⟩ := prescribe_two hx hy hyx a b
  refine ⟨p.add (t.scale (p w ^^ c)), by simp [tx,px], by simp [ty,py], ?_⟩
  simp [tw, ← Bool.xor_assoc]

end Form

open scoped BigOperators

noncomputable instance [Fintype H] : Fintype (Form H) := by
  classical
  unfold Form
  exact inferInstance

/-- A nonempty equation is either the zero pin or a triple plus its padding bit.
The last coordinate of a four-bit response is always the padding coordinate. -/
inductive Shape (ℓ : V → H → Bool) (z : V) : {n : ℕ} → (Fin n → V) → Bool → Prop where
  | pin (p : Fin 1 → V) (hz : p 0 = z) : Shape ℓ z p false
  | triple (p : Fin 4 → V) (t : Bool) (hinj : Function.Injective p) (hz : p 3 = z)
      (h : ∀ i, ℓ (p 2) i = (ℓ (p 0) i ^^ ℓ (p 1) i)) : Shape ℓ z p t

abbrev Coins := Bool × Bool × Bool

variable {n : ℕ}

def alice (t : Bool) (c : Coins) (i : Fin n) : Bool :=
  match i.val with
  | 0 => decide (n = 4) && c.1
  | 1 => c.2.1
  | 2 => c.1 ^^ c.2.1 ^^ t
  | _ => false

/-- On a legal row the existential test for a matching port checks at most four entries.
The third coin is used only on an outside question. -/
def simulate [DecidableEq V] (z u : V) (p : Fin n → V) (t : Bool) (c : Coins) :
    (Fin n → Bool) × Bool :=
  (alice t c,
   if u = z then false
   else if ∃ i, p i = u then decide (∃ i, p i = u ∧ alice t c i = true)
   else c.2.2)

def parity (a : Fin n → Bool) : Bool := decide ((∑ i, (a i).toNat) % 2 = 1)

/-- The support restrictions on the joint law for a fixed, possibly off-support,
question pair. Only the valid-row, padding and consistency requirements appear. -/
def Valid (z u : V) (p : Fin n → V) (t : Bool) (a : Fin n → Bool) (b : Bool) : Prop :=
  parity a = t ∧ (∀ i, p i = z → a i = false) ∧ (u = z → b = false) ∧
  (∀ i, p i = u → a i = b)

private theorem parity_four (a : Fin 4 → Bool) :
    parity a = (a 0 ^^ a 1 ^^ a 2 ^^ a 3) := by
  simp [parity, Fin.sum_univ_succ]
  cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> decide

variable {ℓ : V → H → Bool} {z u : V} {p : Fin n → V} {t : Bool}

theorem Shape.injective (h : Shape ℓ z p t) : Function.Injective p := by
  cases h with
  | pin => exact fun _ _ _ => Subsingleton.elim _ _
  | triple _ _ hinj _ _ => exact hinj

theorem alice_parity (h : Shape ℓ z p t) (c : Coins) : parity (n := n) (alice t c) = t := by
  cases h with
  | pin => rfl
  | triple _ t _ _ _ =>
    rw [parity_four]
    change (c.1 ^^ c.2.1 ^^ (c.1 ^^ c.2.1 ^^ t) ^^ false) = t

    cases c.1 <;> cases c.2.1 <;> cases t <;> rfl

theorem alice_pad (h : Shape ℓ z p t) (c : Coins) (i : Fin n) (hi : p i = z) :
    alice t c i = false := by
  cases h with
  | pin => fin_cases i; rfl
  | triple _ _ hinj hz _ =>
    rw [hinj (hi.trans hz.symm)]
    rfl

theorem copy [DecidableEq V] (h : Shape ℓ z p t) (c : Coins) (i : Fin n) :
    (simulate z (p i) p t c).2 = alice t c i := by
  by_cases e : p i = z
  · simp [simulate, e, alice_pad h c i e]
  · have hp : ∃ j, p j = p i := ⟨i,rfl⟩
    simp [simulate,e,hp,h.injective.eq_iff]

theorem simulated_valid [DecidableEq V] (h : Shape ℓ z p t) (u : V) (c : Coins) :
    Valid z u p t (simulate z u p t c).1 (simulate z u p t c).2 := by
  refine ⟨alice_parity h c,alice_pad h c,?_,?_⟩
  · intro hu
    simp [simulate, hu]
  · intro i hi
    subst u
    exact (copy h c i).symm


private def addCoins (c d : Coins) : Coins :=
  (c.1 ^^ d.1, c.2.1 ^^ d.2.1, c.2.2 ^^ d.2.2)

private def offset (a : Fin n → Bool) (b : Bool) : Coins :=
  (if h : 0 < n then a ⟨0,h⟩ else false,
   if h : 1 < n then a ⟨1,h⟩ else false, b)

/-- The translation action on this question pair can realize every change of the
simulator's free bits. The action need not be faithful on unused coin positions. -/
private theorem cover (inj : Function.Injective ℓ) (hz : ℓ z = zeroLabel)
    (h : Shape ℓ z p t) (u : V) (c : Coins) :
    ∃ g : Form H, (∀ i, g (ℓ (p i)) = alice false c i) ∧
      (u ≠ z → (¬ ∃ i, p i = u) → g (ℓ u) = c.2.2) := by
  have nz (v : V) (hv : v ≠ z) : ℓ v ≠ zeroLabel := fun e => hv (inj (e.trans hz.symm))
  cases h with
  | pin p hp =>
    by_cases hu : u = z
    · exact ⟨Form.nil,fun i => by fin_cases i; rfl, fun hne => (hne hu).elim⟩
    obtain ⟨g,hg⟩ := Form.prescribe_one (nz u hu) c.2.2
    refine ⟨g,?_,fun _ _ => hg⟩
    intro i
    have hi : p i = z := (congrArg p (Subsingleton.elim i 0)).trans hp
    rw [hi,hz,Form.map_zero]
    fin_cases i
    rfl
  | triple p _ hp h3 h2 =>
    have e2 : ℓ (p 2) = plus (ℓ (p 0)) (ℓ (p 1)) := funext h2
    have x0 := nz (p 0) (fun e => absurd (hp (e.trans h3.symm)) (by decide))
    have y0 := nz (p 1) (fun e => absurd (hp (e.trans h3.symm)) (by decide))
    have yx : ℓ (p 1) ≠ ℓ (p 0) := fun e => absurd (hp (inj e)) (by decide)
    have inside (g : Form H) (e0 : g (ℓ (p 0)) = c.1) (e1 : g (ℓ (p 1)) = c.2.1) :
        ∀ i, g (ℓ (p i)) = alice false c i := by
      intro i
      fin_cases i
      · exact e0
      · exact e1
      · change g (ℓ (p 2)) = (_ ^^ _ ^^ false)
        rw [e2, Form.map_plus, e0, e1, Bool.xor_false]
      · change g (ℓ (p 3)) = false
        rw [h3,hz,Form.map_zero]
    by_cases hu : ∃ i, p i = u
    · obtain ⟨g,e0,e1⟩ := Form.prescribe_two x0 y0 yx c.1 c.2.1
      exact ⟨g, inside g e0 e1, fun _ hn => (hn hu).elim⟩
    have ne (i) : ℓ u ≠ ℓ (p i) := fun e => hu ⟨i,(inj e).symm⟩
    obtain ⟨g,e0,e1,eu⟩ := Form.prescribe_three x0 y0 yx
      (nz u (fun e => hu ⟨3,h3.trans e.symm⟩)) (ne 0) (ne 1)
      (fun e => ne 2 (e.trans e2.symm)) c.1 c.2.1 c.2.2
    exact ⟨g, inside g e0 e1, fun _ _ => eu⟩

private theorem xor_solve (x y w : Bool) : (x ^^ y ^^ (x ^^ y ^^ w)) = w := by
  cases x <;> cases y <;> cases w <;> rfl

private theorem combine (x y a b c d t : Bool) :
    ((x ^^ y ^^ t) ^^ ((a ^^ b) ^^ (c ^^ d))) =
      ((x ^^ a ^^ c) ^^ (y ^^ b ^^ d) ^^ t) := by
  simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

private theorem alice_translate {a : Fin n → Bool} {b : Bool}
    (hz : ℓ z = zeroLabel) (h : Shape ℓ z p t) (v : Valid z u p t a b)
    (c : Coins) (f g : Form H) (hg : ∀ i, g (ℓ (p i)) = alice false c i) :
    (fun i => a i ^^ (f.add g) (ℓ (p i))) =
      alice (n := n) t (addCoins (offset (fun i => a i ^^ f (ℓ (p i))) (b ^^ f (ℓ u))) c) := by
  cases h with
  | pin p hp =>
    funext i
    have hi : p i = z := (congrArg p (Subsingleton.elim i 0)).trans hp
    rw [v.2.1 i hi,hi,hz,Form.map_zero]
    fin_cases i
    rfl
  | triple p t _ h3 h2 =>
    have a3 := v.2.1 3 h3
    have ha := v.1
    rw [parity_four, a3, Bool.xor_false] at ha
    have a2 : a 2 = (a 0 ^^ a 1 ^^ t) := by rw [← ha, xor_solve]
    have g0 : g (ℓ (p 0)) = c.1 := hg 0
    have g1 : g (ℓ (p 1)) = c.2.1 := hg 1
    have e2 : ℓ (p 2) = plus (ℓ (p 0)) (ℓ (p 1)) := funext h2
    funext i
    fin_cases i
    · change (a 0 ^^ (f (ℓ (p 0)) ^^ g (ℓ (p 0)))) = ((a 0 ^^ f (ℓ (p 0))) ^^ c.1)
      rw [g0,Bool.xor_assoc]
    · change (a 1 ^^ (f (ℓ (p 1)) ^^ g (ℓ (p 1)))) = ((a 1 ^^ f (ℓ (p 1))) ^^ c.2.1)
      rw [g1,Bool.xor_assoc]
    · change (a 2 ^^ (f (ℓ (p 2)) ^^ g (ℓ (p 2)))) =
        ((a 0 ^^ f (ℓ (p 0)) ^^ c.1) ^^ (a 1 ^^ f (ℓ (p 1)) ^^ c.2.1) ^^ t)
      rw [a2,e2,f.map_plus, g.map_plus,g0,g1]
      exact combine _ _ _ _ _ _ _
    · change (a 3 ^^ (f.add g) (ℓ (p 3))) = false
      rw [a3,h3,hz,Form.map_zero]
      rfl


private theorem translate [DecidableEq V] {a : Fin n → Bool} {b : Bool}
    (inj : Function.Injective ℓ) (hz : ℓ z = zeroLabel)
    (h : Shape ℓ z p t) (v : Valid z u p t a b) (c : Coins) :
    ∃ g : Form H, ∀ f : Form H,
      ((fun i => a i ^^ (f.add g) (ℓ (p i))), b ^^ (f.add g) (ℓ u)) =
      simulate z u p t (addCoins (offset (fun i => a i ^^ f (ℓ (p i))) (b ^^ f (ℓ u))) c) := by
  obtain ⟨g,ha,hb⟩ := cover inj hz h u c
  refine ⟨g, fun f => ?_⟩
  have A := alice_translate hz h v c f g ha
  refine Prod.ext A ?_
  by_cases hu : u = z
  · simp [simulate,hu,hz,v.2.2.1 hu]
  by_cases hi : ∃ i, p i = u
  · obtain ⟨i,hi⟩ := hi
    subst u
    rw [copy h]
    exact (congrArg (fun x => x ^^ (f.add g) (ℓ (p i))) (v.2.2.2 i rfl).symm).trans
      (congrFun A i)
  · simp only [simulate, if_neg hu, if_neg hi, Form.eval_add, hb hu hi, addCoins,
      offset, Bool.xor_assoc]

private def permForms (g : Form H) : Equiv.Perm (Form H) :=
  ⟨fun f => f.add g, fun f => f.add g, fun f => f.add_twice g, fun f => f.add_twice g⟩

private theorem addCoins_twice (d c : Coins) : addCoins d (addCoins d c) = c := by
  simp only [addCoins, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

private def permCoins (d : Coins) : Equiv.Perm Coins :=
  ⟨addCoins d,addCoins d, addCoins_twice d, addCoins_twice d⟩

section
variable [DecidableEq V] [Fintype H]

/-- Averaging over a common linear functional, conditional on *any* valid raw
outcome, agrees with the simulator against every real-valued test. -/
theorem exact_conditional {a : Fin n → Bool} {b : Bool} (inj : Function.Injective ℓ)
    (hz : ℓ z = zeroLabel) (h : Shape ℓ z p t) (v : Valid z u p t a b)
    (T : (Fin n → Bool) → Bool → ℝ) :
    (𝔼 f : Form H, T (fun i => a i ^^ f (ℓ (p i))) (b ^^ f (ℓ u))) =
      𝔼 c : Coins, T (simulate z u p t c).1 (simulate z u p t c).2 := by
  let F := fun f : Form H => T (fun i => a i ^^ f (ℓ (p i))) (b ^^ f (ℓ u))
  let S := fun c : Coins => T (simulate z u p t c).1 (simulate z u p t c).2
  let D := fun f : Form H => offset (fun i => a i ^^ f (ℓ (p i))) (b ^^ f (ℓ u))
  calc
    (𝔼 f, F f) = 𝔼 _c : Coins, 𝔼 f, F f := (Fintype.expect_const _).symm
    _ = 𝔼 c : Coins, 𝔼 f, S (addCoins (D f) c) := by
      apply Finset.expect_congr rfl
      intro c _
      obtain ⟨g,hg⟩ := translate inj hz h v c
      symm
      apply Fintype.expect_equiv (permForms g)
      intro f
      exact (congrArg (fun xy => T xy.1 xy.2) (hg f)).symm
    _ = 𝔼 f, 𝔼 c : Coins, S (addCoins (D f) c) := Finset.expect_comm _ _ _
    _ = 𝔼 _f : Form H, 𝔼 c, S c := by
      apply Finset.expect_congr rfl
      intro f _
      exact Fintype.expect_equiv (permCoins (D f)) _ _ (fun _ => rfl)
    _ = 𝔼 c, S c := Fintype.expect_const _

/-- Exact joint simulation, with no assumption that the raw law factors.
The same set of shared seeds `Form H` works for every question pair. -/
theorem exact_mixture (inj : Function.Injective ℓ) (hz : ℓ z = zeroLabel)
    (h : Shape ℓ z p t) (μ : (Fin n → Bool) → Bool → ℝ)
    (norm : ∑ a, ∑ b, μ a b = 1) (supp : ∀ a b, μ a b ≠ 0 → Valid z u p t a b)
    (T : (Fin n → Bool) → Bool → ℝ) :
    (𝔼 f : Form H, ∑ a, ∑ b, μ a b * T (fun i => a i ^^ f (ℓ (p i))) (b ^^ f (ℓ u))) =
      𝔼 c : Coins, T (simulate z u p t c).1 (simulate z u p t c).2 := by
  let E := 𝔼 c : Coins, T (simulate z u p t c).1 (simulate z u p t c).2
  calc
    _ = ∑ a, ∑ b, μ a b * E := by
      rw [Finset.expect_sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.expect_sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.mul_expect]
      by_cases e : μ a b = 0
      · rw [e, zero_mul, zero_mul]
      · rw [exact_conditional inj hz h (supp a b e)]
    _ = E := by simp only [← Finset.sum_mul,norm,one_mul]
end
end PZK.Simulation
