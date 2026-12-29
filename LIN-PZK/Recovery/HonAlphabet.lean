import Recovery.HonTransport
import Recovery.HonGroup
import LinearTest.DrawPresentation

/-! # A single finite structural alphabet for a family of arithmetic plans

The three copies of a tag label name the same element. The ground
letters, bit names, cyclic roots and reserved anchors specialize to
outer group elements. The phase-tag tuple consists of the mark and
the copy at index zero of each elementary tag generator.
-/
noncomputable section
namespace LinearTest.Hon
open Draw Test Words BitGame SemidirectProduct
open scoped Classical

abbrev Outer (r : ℕ) (J H : Type) := Ground r ⊕ J ⊕ (Three × H) ⊕ AnchorSet
abbrev Aux (r : ℕ) (J H : Type) := Reserve (H ⊕ Key (Outer r J H))
abbrev Native (r : ℕ) (J H : Type) := Name (Ground r) J (Aux r J H)
abbrev Mover (r : ℕ) (J H : Type) := Native r J H ⊕ AnchorSet

variable {r k : ℕ} {J J' H O : Type}

/-- The universal, integral assignment, before any table is chosen. -/
def value : Native r J H → Ambient (Outer r J H)
  | none => tag _ none
  | some (.inl m) => inr (FreeGroup.of (.inl m))
  | some (.inr (.inl j)) => inr (FreeGroup.of (.inr (.inl j)))
  | some (.inr (.inr (i,.inl (.inl h)))) => inr (FreeGroup.of (.inr (.inr (.inl (i,h)))))
  | some (.inr (.inr (_,.inl (.inr l)))) => tag _ (some l)
  | some (.inr (.inr (_,.inr a))) => inr (FreeGroup.of (.inr (.inr (.inr a))))

def keyName : Slot (Outer r J H) → Native r J H
  | none => none
  | some j => some (.inr (.inr (0,.inl (.inr j))))

theorem value_key (j : Slot (Outer r J H)) :
    value (keyName j) = tag _ j := by cases j <;> rfl

theorem value_mem (a : Native r J H) :
    value a ∈ Tag.jointEL (FreeGroup (Outer r J H)) Three := by
  rcases a with _|m|j|⟨i,(h|l)|u⟩
  · exact list_mem _ _
  · exact inr_mem _
  · exact inr_mem _
  · exact inr_mem _
  · exact list_mem _ _
  · exact inr_mem _

def move : Mover r J H → Native r J H :=
  Sum.elim id (fun a => some (.inr (.inr (0,.inr a))))

def rewrite (a : Mover r J H) (j : Slot (Outer r J H)) (s : Bool) : W (Slot (Outer r J H)) :=
  (tag_spell _ (value_mem (move a)) j s).choose

variable {F : Type} [Group F] (φ : Outer r J H → F)

theorem specialize_rewrite (a : Mover r J H) (j : Slot (Outer r J H)) (s : Bool) :
    let x := specialize φ (value (move a))
    (if s then x⁻¹ else x) * specialize φ (tag _ j) * (if s then x else x⁻¹) =
      word (Atom.orient (fun b => specialize φ (tag _ b))) (rewrite a j s) := by
  dsimp only
  rw [word_hom]
  have h := congrArg (specialize φ) (tag_spell _ (value_mem (move a)) j s).choose_spec
  cases s <;> simpa only [map_mul,map_inv,if_true,if_false,Bool.false_eq_true,rewrite] using h

/-- The bit type can depend on the instance, but is equipped with
a naming bijection from the fixed set of bit names. -/
def translate (e : J ≃ J') : Native r J H ≃ Name (Ground r) J' (Aux r J H) :=
  Equiv.optionCongr <| Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr e (Equiv.refl _))

variable {A B : Type}

theorem promote_send (m : ℕ) (e : A → B) (a : Test A) :
    promote m (send e a) = send (fun x => Sum.inl (e x)) a := by
  cases a <;> simp [send,promote,rename,List.map_map,Function.comp_def]

end LinearTest.Hon
