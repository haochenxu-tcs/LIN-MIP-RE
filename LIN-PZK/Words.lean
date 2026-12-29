import PTArith

noncomputable section
namespace Bridge
open Fast LinearTest
open scoped Classical
set_option maxHeartbeats 600000
set_option Elab.async false

abbrev Word := List Bool

def unary (n : ℕ) : Word := List.replicate n true

@[simp] theorem unary_length (n : ℕ) : (unary n).length = n := List.length_replicate

def zipScan {S : Type} (s : S) (step : S → Option Bool → Option Bool → S × Option Bool) :
    Word → Word → Word
  | [], [] => []
  | a :: l, [] =>
    let z := step s (some a) none
    z.2.toList ++ zipScan z.1 step l []
  | [], b :: r =>
    let z := step s none (some b)
    z.2.toList ++ zipScan z.1 step [] r
  | a :: l, b :: r =>
    let z := step s (some a) (some b)
    z.2.toList ++ zipScan z.1 step l r
termination_by l r => l.length + r.length
decreasing_by all_goals simp <;> omega

def cycle (e : Env) (n : e.X → ℕ) (v : e.X → ℕ → Word) : Env where
  X := Σ x, Fin (n x)
  word y := e.word y.1
  input := fun {A} g =>
    (∃ f : e.X → A, e.input f ∧ g = fun y => f y.1) ∨
    SameArg g (fun y : Σ x, Fin (n x) => unary y.2.val) ∨
    SameArg g (fun y : Σ x, Fin (n x) => v y.1 y.2.val)

def Space (e : Env) (n : e.X → ℕ) (v : e.X → ℕ → Word) : Prop :=
  ∃ a b : ℕ, ∀ x i, i ≤ n x → (v x i).length ≤ a * ((e.word x).length+1)^b

inductive W : (e : Env) → (e.X → Word) → Prop where
  | arg {e : Env} {f : e.X → Word} (h : e.input f)
      (b : Small e (fun x => (f x).length)) : W e f
  | const {e : Env} (a : Word) : W e (fun _ => a)
  | read (e : Env) : W e e.word
  | pull {e d : Env} {f : e.X → Word} (h : W e f) (p : d.X → e.X)
      (hw : ∀ y, e.word (p y) = d.word y)
      (hi : ∀ g : e.X → Word, e.input g → d.input (fun y => g (p y))) :
      W d (fun y => f (p y))
  | rev {e : Env} {f : e.X → Word} (h : W e f) : W e (fun x => (f x).reverse)
  | append {e : Env} {f g : e.X → Word} (h : W e f) (k : W e g) :
      W e (fun x => f x ++ g x)
  | scan {e : Env} {f g : e.X → Word} (h : W e f) (k : W e g)
      {S : Type} [Finite S] (s : S) (step : S → Option Bool → Option Bool → S × Option Bool) :
      W e (fun x => zipScan s step (f x) (g x))
  | split {e : Env} {p : e.X → Prop} [∀ x, Decidable (p x)] {f : e.X → Word}
      (h : W e (fun x => [decide (p x)]))
      (ht : W (e.restrict p) (fun y => f y.1))
      (hf : W (e.restrict (fun x => ¬ p x)) (fun y => f y.1)) : W e f
  | loop {e : Env} (n : e.X → ℕ) (v : e.X → ℕ → Word)
      (hn : W e (fun x => unary (n x))) (hz : W e (fun x => v x 0))
      (hb : Space e n v)
      (h : W (cycle e n v) (fun y => v y.1 (y.2.val + 1))) : W e (fun x => v x (n x))

abbrev U (e : Env) (f : e.X → ℕ) := W e (fun x => unary (f x))
abbrev N (e : Env) (f : e.X → ℕ) := W e (fun x => (f x).bits)
abbrev B (e : Env) (f : e.X → Bool) := W e (fun x => [f x])

theorem zipLen {S : Type} (s : S) (p : S → Option Bool → Option Bool → S × Option Bool)
    (a b : Word) : (zipScan s p a b).length ≤ a.length+b.length := by
  induction s, a, b using zipScan.induct p with
  | case1 => simp [zipScan]
  | _ =>
    simp only [zipScan, List.length_append, List.length_cons, List.length_nil] at *
    have h (o : Option Bool) : o.toList.length ≤ 1 := by cases o <;> simp
    rename_i ih
    exact (Nat.add_le_add (h _) ih).trans (by omega)

namespace W
variable {e : Env} {f g : e.X → Word}

theorem congr (h : W e f) (eq : ∀ x, f x = g x) : W e g := funext eq ▸ h

theorem up (h : W e f) (n : e.X → ℕ) (v : e.X → ℕ → Word) :
    W (cycle e n v) (fun y => f y.1) :=
  h.pull (d := cycle e n v) (fun y => y.1) (fun _ => rfl)
    (fun g hg => .inl ⟨g,hg,rfl⟩)

theorem cut (h : W e f) (p : e.X → Prop) :
    W (e.restrict p) (fun y => f y.1) :=
  h.pull (d := e.restrict p) (fun y => y.1) (fun _ => rfl) (fun g hg => ⟨g,hg,rfl⟩)

theorem acc (e : Env) (n : e.X → ℕ) (v : e.X → ℕ → Word) (hb : Space e n v) :
    W (cycle e n v) (fun y => v y.1 y.2.val) := by
  obtain ⟨a,b,h⟩ := hb
  exact .arg (.inr (.inr SameArg.rfl)) ⟨a,b,fun y => h _ _ y.2.isLt.le⟩

theorem index (e : Env) (n : e.X → ℕ) (v : e.X → ℕ → Word) (hb : Small e n) :
    U (cycle e n v) (fun y => y.2.val) := by
  obtain ⟨a,b,h⟩ := hb
  exact .arg (.inr (.inl SameArg.rfl))
    ⟨a,b,fun y => (unary_length _).le.trans (y.2.isLt.le.trans (h _))⟩

theorem small (h : W e f) : Small e (fun x => (f x).length) := by
  induction h with
  | arg _ b => exact b
  | const a => exact .const a.length
  | read => exact ⟨1,1,fun _ => by simp⟩
  | pull _ p hw _ ih =>
    obtain ⟨a,b,h⟩ := ih
    exact ⟨a,b,fun y => by rw [← hw]; exact h _⟩
  | rev _ ih => simpa only [List.length_reverse] using ih
  | append _ _ i j => simpa only [List.length_append] using i.add j
  | scan _ _ _ _ i j => exact (i.add j).below (fun _ => zipLen _ _ _ _)
  | @split e p _ f _ _ _ _ t s =>
    obtain ⟨a,b,h⟩ := t
    obtain ⟨c,d,k⟩ := s
    refine ⟨a+c,b+d,fun x => ?_⟩
    rw [Nat.add_mul]
    by_cases hx : p x
    · exact le_add_right ((h ⟨x,hx⟩).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _))))
    · exact le_add_left ((k ⟨x,hx⟩).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))
  | loop n v _ _ hb _ _ _ _ =>
    obtain ⟨a,b,h⟩ := hb
    exact ⟨a,b,fun x => h x _ le_rfl⟩

end W
end Bridge
