import Words

/-!
# Prefix-free codes for lists of binary words

A data bit is sent as a marker one and the bit. A zero in marker
position ends a word. Thus an empty list and a singleton empty word
have different codes. This convention can be nested.
-/
namespace Bridge.Lists

def body (w : Word) : Word := w.flatMap fun b => [true,b]
def item (w : Word) : Word := body w ++ [false]
def pack (xs : List Word) : Word := xs.flatMap item
def encode {A : Type} (E : A → Word) (xs : List A) : Word := pack (xs.map E)

@[simp] theorem body_nil : body [] = [] := rfl
@[simp] theorem body_cons (b : Bool) (w : Word) : body (b::w) = true :: b :: body w := rfl
@[simp] theorem item_nil : item [] = [false] := rfl
@[simp] theorem item_cons (b : Bool) (w : Word) : item (b::w) = true :: b :: item w := rfl
@[simp] theorem pack_nil : pack [] = [] := rfl
@[simp] theorem pack_cons (w : Word) (xs : List Word) :
    pack (w::xs) = item w ++ pack xs := rfl
@[simp] theorem body_append (u v : Word) : body (u++v) = body u ++ body v :=
  List.flatMap_append
@[simp] theorem pack_append (xs ys : List Word) : pack (xs++ys) = pack xs ++ pack ys :=
  List.flatMap_append
@[simp] theorem body_length (w : Word) : (body w).length = 2*w.length := by
  induction w with
  | nil => rfl
  | cons b w h => simp [h]; omega
@[simp] theorem item_length (w : Word) : (item w).length = 2*w.length+1 := by simp [item]

variable {A : Type} (E : A → Word)
@[simp] theorem encode_nil : encode E [] = [] := rfl
@[simp] theorem encode_cons (u : A) (xs : List A) :
    encode E (u::xs) = item (E u) ++ encode E xs := rfl
@[simp] theorem encode_append (xs ys : List A) :
    encode E (xs++ys) = encode E xs ++ encode E ys := by simp [encode]

theorem length_le (xs : List A) : xs.length ≤ (encode E xs).length := by
  induction xs with
  | nil => exact le_rfl
  | cons u xs h => simp; omega

theorem length_mem {xs : List A} {a : A} (h : a ∈ xs) :
    (E a).length ≤ (encode E xs).length := by
  induction xs with
  | nil => contradiction
  | cons u xs ih =>
    simp only [encode_cons,List.length_append,item_length]
    rcases List.mem_cons.mp h with rfl | ha
    · omega
    · exact (ih ha).trans (Nat.le_add_left _ _)


theorem length_cap (xs : List A) (k : ℕ) (h : ∀ a ∈ xs, (E a).length ≤ k) :
    (encode E xs).length ≤ xs.length*(2*k+1) := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    rw [encode_cons,List.length_append,item_length,List.length_cons,Nat.succ_mul xs.length,Nat.add_comm (2*(E u).length+1)]
    exact Nat.add_le_add (ih fun a ha => h a (List.mem_cons_of_mem u ha))
      (Nat.succ_le_succ (Nat.mul_le_mul_left _ (h u List.mem_cons_self)))

theorem length_sublist {xs ys : List A} (h : xs.Sublist ys) :
    (encode E xs).length ≤ (encode E ys).length := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    rw [encode_cons,List.length_append]
    exact ih.trans (Nat.le_add_left _ _)
  | cons₂ a _ ih =>
    rw [encode_cons,encode_cons,List.length_append,List.length_append]
    exact Nat.add_le_add_left ih _

theorem split_item {u v p q : Word} (h : item u ++ p = item v ++ q) :
    u = v ∧ p = q := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at h
    | cons a v =>
      simp only [item_cons,List.cons_append,List.cons.injEq,true_and] at h
      obtain ⟨rfl,he⟩ := h
      obtain ⟨rfl,rfl⟩ := ih he
      exact ⟨rfl,rfl⟩

theorem injective (he : Function.Injective E) : Function.Injective (encode E) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons u ys =>
      have hu := congrArg List.length h
      simp at hu
      omega
  | cons u xs ih =>
    cases ys with
    | nil =>
      have hu := congrArg List.length h
      simp at hu
    | cons v ys =>
      obtain ⟨h₁,h₂⟩ := split_item (u:=E u) (v:=E v) (p:=encode E xs)
        (q:=encode E ys) h
      exact congrArg₂ List.cons (he h₁) (ih h₂)

end Bridge.Lists


namespace Bridge.Lists

def selectStep (tail : Bool) : Option Bool → Option Bool → Option Bool → Option Bool × Option Bool
  | none, a, _ => (none,if tail then a else none)
  | some true, a, _ => (some false,if tail then none else a)
  | some false, some true, _ => (some true, none)
  | some false, _, _ => (none,none)

theorem select_end (tail : Bool) (w : Word) :
    zipScan none (selectStep tail) w [] = if tail then w else [] := by
  induction w with
  | nil => simp [zipScan]
  | cons b w ih => cases tail <;> simp [zipScan, selectStep, ih]

theorem select_item (tail : Bool) (w r : Word) :
    zipScan (some false) (selectStep tail) (item w ++ r) [] = if tail then r else w := by
  induction w with
  | nil => simp [zipScan,selectStep,select_end]
  | cons b w ih =>
    cases tail <;> simp [zipScan,selectStep,ih]

def sizeStep (skip : Bool) (b _ : Option Bool) : Bool × Option Bool :=
  if skip then (false,none) else if b = some true then (true,none) else (false,some true)

theorem size_item (w r : Word) :
    zipScan false sizeStep (item w ++ r) [] = true :: zipScan false sizeStep r [] := by
  induction w with
  | nil => simp [zipScan,sizeStep]
  | cons b w ih => simp [zipScan,sizeStep,ih]

theorem size_encode {A : Type} (E : A → Word) (xs : List A) :
    zipScan false sizeStep (encode E xs) [] = unary xs.length := by
  induction xs with
  | nil => simp [zipScan,unary]
  | cons u xs ih => rw [encode_cons,size_item,ih,List.length_cons]; exact List.replicate_succ.symm

def trimStep (_ : Unit) (a b : Option Bool) : Unit × Option Bool :=
  ((),if b.isSome then none else a)

theorem trim_zero (w : Word) : zipScan () trimStep w [] = w := by
  induction w with
  | nil => simp [zipScan]
  | cons b w h => simp [zipScan,trimStep,h]

theorem trim_unary (w : Word) (n : ℕ) (hn : n ≤ w.length) :
    zipScan () trimStep w (unary n) = w.drop n := by
  induction n generalizing w with
  | zero => simpa [unary] using trim_zero w
  | succ n ih =>
    cases w with
    | nil => simp at hn
    | cons b w =>
      have he : unary (n+1) = true :: unary n := List.replicate_succ
      simp only [he,zipScan,trimStep,Option.isSome_some, ↓reduceIte,Option.toList_none,
        List.nil_append,List.drop_succ_cons]
      exact ih w (by simpa using hn)

def frontStep (seen : Bool) (a _ : Option Bool) : Bool × Option Bool :=
  (true,if seen then none else a)

theorem front_ignore (w : Word) : zipScan true frontStep w [] = [] := by
  induction w with
  | nil => simp [zipScan]
  | cons b w h => simp [zipScan,frontStep,h]

theorem front_at (w : Word) (n : ℕ) (hn : n < w.length) :
    zipScan false frontStep (zipScan () trimStep w (unary n)) [] = [w[n]] := by
  rw [trim_unary w n hn.le, List.drop_eq_getElem_cons hn]
  rw [zipScan]
  simp [frontStep,front_ignore]

end Bridge.Lists
