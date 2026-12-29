import LinearTest.ReflectSL
import LinearTest.TagPolynomial

/-!
# Compiling the word families (P (2.1), (2.2))

Signed masks use an ordered expansion, with a separate term for every
subset of the list of occurrences. No cancellation or commutation is
performed in the compiled word. The group semantics below are valid even
for a noncommuting, infinite group and an arbitrary phase element.
-/
noncomputable section
namespace LinearTest
open Words Parity

inductive Test (I : Type)
  | raw (w : List (I × Bool))
  | mask (l : List (List (I × Bool) × Bool))
  | second (a b : List (I × Bool))

namespace Test
variable {I G : Type} [Group G]

abbrev W (I : Type) := List (I × Bool)
abbrev Port (I : Type) := W I × Bool

def inv (w : W I) : W I := w.reverse.map fun z => (z.1,!z.2)

theorem inv_eval (g : I → G) (w : W I) :
    word (Atom.orient g) (inv w) = (word (Atom.orient g) w)⁻¹ := by
  induction w with
  | nil => simp [word,inv]
  | cons z w ih =>
    rw [show inv (z::w) = inv w ++ [(z.1,!z.2)] by simp [inv], MarkerWord.append, ih,
      word,word,mul_one,word,_root_.mul_inv_rev]
    rcases z with ⟨i,_|_⟩ <;> simp [Atom.orient]

theorem pow_eval (g : I → G) (y : I) (n : ℕ) :
    word (Atom.orient g) (List.replicate n (y,true)) = g y ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih => rw [List.replicate_succ, word, ih, pow_succ']; rfl

variable {p : ℕ}

def term (y : I) (a : W I × ZMod p) : W I :=
  a.1 ++ List.replicate a.2.val (y,true) ++ inv a.1

def poly (y : I) (l : List (W I × ZMod p)) : W I := l.flatMap (term y)

def terms (g : I → G) (l : List (W I × ZMod p)) : List (G × ZMod p) :=
  l.map fun a => (word (Atom.orient g) a.1, a.2)

theorem poly_eval (g : I → G) (y : I) (l : List (W I × ZMod p)) :
    word (Atom.orient g) (poly y l) = Tag.polynomial (MonoidHom.id G) (g y) (terms g l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change word _ (term y a ++ poly y l) = _
    rw [MarkerWord.append, ih, term, MarkerWord.append, MarkerWord.append, inv_eval, pow_eval]
    rfl

def shift (v : W I) (d : ZMod p) (l : List (W I × ZMod p)) : List (W I × ZMod p) :=
  l.map fun a => (v ++ a.1,d * a.2)

theorem terms_shift (g : I → G) (v : W I) (d : ZMod p) (l : List (W I × ZMod p)) :
    terms g (shift v d l) = Tag.scaleTerms (word (Atom.orient g) v) d (terms g l) := by
  simp [terms,shift,Tag.scaleTerms,Function.comp_def,MarkerWord.append]

variable (p : ℕ) [Fact p.Prime]

def subsets : List (Port I) → List (W I × ZMod p)
  | [] => [([],1)]
  | (v,b) :: l =>
    shift [] 2⁻¹ (subsets l) ++ shift v (2⁻¹ * Character.sign (ZMod p) b) (subsets l)

def ports (g : I → G) (l : List (Port I)) : List (G × Bool) :=
  l.map fun a => (word (Atom.orient g) a.1,a.2)

theorem terms_subsets (g : I → G) (l : List (Port I)) :
    terms g (subsets p l) = Tag.expand p (ports g l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨v,b⟩
    rw [subsets,show ports g ((v,b)::l) = (word (Atom.orient g) v,b)::ports g l by rfl,
      Tag.expand]
    have happ (s t : List (W I × ZMod p)) :
        terms g (s ++ t) = terms g s ++ terms g t := List.map_append
    rw [happ,terms_shift,terms_shift,ih,word]

def compile (y : I) : Test I → W I
  | .raw w => w
  | .mask l => poly y (subsets p l)
  | .second a b => poly y (p := p) [(a ++ b,1),(a,-1),(b,-1),([],1)]

def eval (g : I → G) (y : I) : Test I → G
  | .raw w => word (Atom.orient g) w
  | .mask l => Tag.polynomial (MonoidHom.id G) (g y) (Tag.expand p (ports g l))
  | .second a b => Tag.polynomial (MonoidHom.id G) (g y)
      (Tag.second p (word (Atom.orient g) a) (word (Atom.orient g) b))

theorem word_eval (g : I → G) (y : I) (t : Test I) :
    word (Atom.orient g) (compile p y t) = eval p g y t := by
  cases t with
  | raw => rfl
  | mask l => rw [compile, poly_eval, terms_subsets]; rfl
  | second a b =>
    rw [compile,poly_eval,eval,Tag.second,terms]
    simp only [List.map_cons,List.map_nil,MarkerWord.append,word]

def Bounded (n L : ℕ) : Test I → Prop
  | .raw w => w.length ≤ L
  | .mask l => l.length ≤ n ∧ ∀ a ∈ l, a.1.length ≤ L
  | .second a b => a.length ≤ L ∧ b.length ≤ L

def bound (p n L : ℕ) : ℕ := max L (max (2^n) 4 * (2 * (max n 2 * L) + p))

theorem subsets_length (l : List (Port I)) : (subsets p l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨v,b⟩
    simp [subsets,shift,ih,pow_succ,mul_two]

theorem subsets_width (l : List (Port I)) {L : ℕ} (h : ∀ a ∈ l, a.1.length ≤ L) :
    ∀ a ∈ subsets p l, a.1.length ≤ l.length * L := by
  induction l with
  | nil => simp [subsets]
  | cons a l ih =>
    rcases a with ⟨v,b⟩
    have hv : v.length ≤ L := h _ List.mem_cons_self
    specialize ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [subsets,List.length_cons,Nat.succ_mul]
    intro x hx
    rcases List.mem_append.mp hx with hx|hx <;>
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx <;>
      simp only [List.length_append,List.length_nil] <;> have := ih z hz <;> omega

theorem poly_length (y : I) (l : List (W I × ZMod p)) {K : ℕ}
    (h : ∀ a ∈ l, a.1.length ≤ K) : (poly y l).length ≤ l.length * (2 * K + p) := by
  induction l with
  | nil => simp [poly]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hc := ZMod.val_lt a.2
    specialize ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    change (term y a ++ poly y l).length ≤ _
    simp only [term,inv,List.length_append,List.length_map,List.length_reverse,
      List.length_replicate,List.length_cons]
    rw [Nat.succ_mul]
    omega

theorem compile_length (y : I) (t : Test I) {n L : ℕ} (h : Bounded n L t) :
    (compile p y t).length ≤ bound p n L := by
  unfold bound
  cases t with
  | raw w => exact le_trans (show w.length ≤ L from h) (le_max_left ..)
  | mask l =>
    obtain ⟨hn,hl⟩ := h
    apply le_trans _ (le_max_right ..)
    apply le_trans (poly_length p y _ (subsets_width p l hl))
    rw [subsets_length]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) hn).trans (le_max_left ..))
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (hn.trans (le_max_left ..)))) _)
  | second a b =>
    obtain ⟨ha,hb⟩ := h
    apply le_trans _ (le_max_right ..)
    apply le_trans (poly_length p y _ (K := 2 * L) ?_)
    · exact Nat.mul_le_mul (le_max_right ..)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (le_max_right ..))) _)
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro x (rfl|rfl|rfl|rfl) <;> simp only [List.length_append,List.length_nil] <;> omega

def game (n L : ℕ) [Fintype I] {t : ℕ} (w : Bits t → Test I) (y : I) :=
  ReflectSL.game p (bound p n L) (fun z => compile p y (w z)) y

theorem arity (n L : ℕ) [Fintype I] {t : ℕ} (w : Bits t → Test I) (y : I) :
    Game.ArityFour (game p n L w y) := ReflectSL.arity _ _ _ _

end Test
end LinearTest
