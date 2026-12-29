import Recovery.TimeGadgets
import LinearTest.Test

/-! # Columnwise compilation of raw, signed-mask and second-difference tests -/
noncomputable section
namespace LinearTest.Time.Encode
open Test
variable {A I : Type} {n L p : ℕ}

/-- All lists inside these three cases have the exact shape bounds from
Test.Bounded. This is a fixed finite alphabet at each n and L. -/
abbrev Part (A : Type) (L : ℕ) := Short (A × Bool) L
abbrev Box (A : Type) (n L : ℕ) :=
  Part A L ⊕ Short (Part A L × Bool) n ⊕ (Part A L × Part A L)

theorem finite_box (A : Type) [Fintype A] (n L : ℕ) : Finite (Box A n L) := by
  letI : Finite (Part A L) := finite_short _ _
  letI : Fintype (Part A L) := Fintype.ofFinite _
  letI : Finite (Short (Part A L × Bool) n) := finite_short _ _
  exact inferInstanceAs (Finite (Part A L ⊕ Short (Part A L × Bool) n ⊕ (Part A L × Part A L)))

def enclose : ∀ t : Test I, Bounded n L t → Box I n L
  | .raw w,h => .inl ⟨w,h⟩
  | .mask l,h =>
    .inr (.inl ⟨l.attach.map (fun a => (⟨a.val.1,h.2 _ a.property⟩,a.val.2)),
      by rw [List.length_map,List.length_attach];exact h.1⟩)
  | .second a b,h => .inr (.inr (⟨a,h.1⟩,⟨b,h.2⟩))

def unbox : Box I n L → Test I
  | .inl w => .raw w.val
  | .inr (.inl l) => .mask (l.val.map fun a => (a.1.val,a.2))
  | .inr (.inr v) => .second v.1.val v.2.val

theorem unbox_enclose (t : Test I) (ht : Bounded n L t) : unbox (enclose t ht) = t := by
  cases t <;> simp [enclose,unbox,List.map_map,Function.comp_def]
  exact List.attach_map_subtype_val _

def entry (f : I → A) (z : I × Bool) := (f z.1,z.2)
def word (f : I → A) (v : W I) := v.map (entry f)
def annotate {B : Type} (f : I → A) (z : W I × B) := (word f z.1,z.2)
def translate (f : I → A) : Test I → Test A
  | .raw w => .raw (word f w)
  | .mask l => .mask (l.map (annotate f))
  | .second a b => .second (word f a) (word f b)

variable (f : I → A)

theorem translated_bound (t : Test I) (h : Bounded n L t) : Bounded n L (translate f t) := by
  cases t with
  | raw => simpa only [translate,Bounded,word,List.length_map] using h
  | second => simpa only [translate,Bounded,word,List.length_map] using h
  | mask l =>
    refine ⟨by simpa using h.1,?_⟩
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    simpa only [annotate,word,List.length_map] using h.2 b hb

theorem word_term (y : I) (a : W I × ZMod p) :
    word f (term y a) = term (f y) (annotate f a) := by
  simp [word,term,inv,annotate,entry,List.map_map,Function.comp_def]

theorem word_poly (y : I) (l : List (W I × ZMod p)) :
    word f (poly y l) = poly (f y) (l.map (annotate f)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change word f (term y a ++ poly y l) = term (f y) (annotate f a) ++ _
    have h (u v : W I) : word f (u ++ v) = word f u ++ word f v := List.map_append
    rw [h,word_term,ih]
    rfl

theorem word_shift (v : W I) (d : ZMod p) (l : List (W I × ZMod p)) :
    (Test.shift v d l).map (annotate f) =
      Test.shift (word f v) d (l.map (annotate f)) := by
  simp only [Test.shift,List.map_map,Function.comp_def,annotate,word,List.map_append]

variable (p : ℕ) [Fact p.Prime]

theorem word_subsets (l : List (Port I)) :
    (subsets p l).map (annotate f) = subsets p (l.map (annotate f)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨v,b⟩
    rw [subsets,List.map_append,word_shift,word_shift,ih,List.map_cons,annotate,subsets]
    rfl

theorem translated_compile (y : I) (t : Test I) :
    word f (Test.compile p y t) = Test.compile p (f y) (translate f t) := by
  cases t with
  | raw => rfl
  | mask => rw [Test.compile,word_poly,word_subsets,translate,Test.compile]
  | second =>
    rw [Test.compile,word_poly,translate,Test.compile]
    simp only [List.map_cons,List.map_nil,annotate,word,List.map_append]

end LinearTest.Time.Encode
