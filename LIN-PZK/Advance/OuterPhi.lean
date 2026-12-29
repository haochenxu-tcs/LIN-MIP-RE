import Recovery.BridgeCover
import Recovery.HonMandatory
import Recovery.TUpgrade

/-! The Kazhdan cover for the three cyclic root alphabets of the actual
outer coefficient ring. The chosen relations are converted into literal
words of the fixed sampler. The bits and chart conjugations remain in
`required`, independently of this choice of cover. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

namespace LinearTest.Hon.Generate
open Test Words BitGame Lift
open scoped Classical

namespace OuterKit
variable {I A B L : Type} [Group A] [Group B]

theorem generate_inside (A' : Subgroup A) (a : I → A')
    (ha : Subgroup.closure (Set.range (A'.subtype ∘ a)) = A') :
    Subgroup.closure (Set.range a) = ⊤ := by
  apply Subgroup.map_injective A'.subtype_injective
  rw [MonoidHom.map_closure,← Set.range_comp,ha,← MonoidHom.range_eq_map,Subgroup.range_subtype]

def syntaxOf (x : FreeGroup I) : W I := Classical.choose
  (show ∃ w : W I, FreeGroup.mk w = x by rcases x with ⟨u⟩; exact ⟨u,rfl⟩)

theorem syntax_spec (x : FreeGroup I) : FreeGroup.mk (syntaxOf x) = x :=
  Classical.choose_spec (show ∃ w : W I, FreeGroup.mk w = x by
    rcases x with ⟨u⟩; exact ⟨u,rfl⟩)

theorem syntax_eval (a : I → A) (x : FreeGroup I) :
    word (Atom.orient a) (syntaxOf x) = FreeGroup.lift a x := by
  rw [← Recovery.eval_word, syntax_spec]

theorem syntax_eval_map (a : I → A) (b : L → B) (φ : A →* B) (f : I → L)
    (hf : ∀ i, b (f i) = φ (a i)) (x : FreeGroup I) :
    word (Atom.orient b) (rename f (syntaxOf x)) = φ (FreeGroup.lift a x) := by
  rw [rename_eval]
  simp only [hf]
  rw [word_hom,syntax_eval]

def install (a : I → A) (b : L → B) (φ : A →* B) (f : I → L)
    (hf : ∀ i, b (f i) = φ (a i)) (R : Finset (FreeGroup I))
    (hr : ∀ x ∈ R, FreeGroup.lift a x = 1) :
    Finset {w : W L // word (Atom.orient b) w = 1} :=
  Finset.univ.image (fun x : ↥R => ⟨rename f (syntaxOf x.val), by
    rw [syntax_eval_map a b φ f hf,hr _ x.property,map_one]⟩)

theorem installed (a : I → A) (b : L → B) (φ : A →* B) (f : I → L)
    (hf : ∀ i, b (f i) = φ (a i)) (R : Finset (FreeGroup I))
    (hr : ∀ x ∈ R, FreeGroup.lift a x = 1) {x} (hx : x ∈ R) :
    ∃ w ∈ install a b φ f hf R hr, w.val = rename f (syntaxOf x) := by
  unfold install
  exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ (⟨x,hx⟩ : ↥R)),rfl⟩

theorem surj (a : I → A) (ha : Subgroup.closure (Set.range a) = ⊤)
    {R : Set (FreeGroup I)} (hr : ∀ x ∈ R, FreeGroup.lift a x = 1) :
    Function.Surjective (PresentedGroup.toGroup hr) := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← ha]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨PresentedGroup.of i,PresentedGroup.toGroup.of hr⟩

end OuterKit

variable (r p : ℕ) [Fact p.Prime] (J : Type) [Fintype J]

abbrev Phi (r p : ℕ) (J : Type) := ↥(Tag.EL (Body r p J) Three)

def phiGen (z : Source r p J) : Phi r p J :=
  ⟨letter r p J z,Tag.root_mem _ _⟩

theorem phiGenerates : Subgroup.closure (Set.range (phiGen r p J)) = ⊤ :=
  OuterKit.generate_inside _ _ (generates r p J)

theorem phiProperty : RelativeT.Property (Phi r p J) ⊤ :=
  Kazhdan.Upgrade.elementary_property _ (generators_closure r p J)

def phiR : Finset (FreeGroup (Source r p J)) :=
  (Kazhdan.Cover.finite_relations _ (phiGenerates r p J) (phiProperty r p J)).choose

abbrev PhiCover := PresentedGroup (phiR r p J : Set (FreeGroup (Source r p J)))

theorem phiR_true : ∀ x ∈ phiR r p J, FreeGroup.lift (phiGen r p J) x = 1 :=
  (Kazhdan.Cover.finite_relations _ (phiGenerates r p J) (phiProperty r p J)).choose_spec.1

theorem phiT : RelativeT.Property (PhiCover r p J) ⊤ :=
  (Kazhdan.Cover.finite_relations _ (phiGenerates r p J) (phiProperty r p J)).choose_spec.2

def phiMap : PhiCover r p J →* Phi r p J := PresentedGroup.toGroup (phiR_true r p J)

theorem phiMap_surjective : Function.Surjective (phiMap r p J) :=
  OuterKit.surj _ (phiGenerates r p J) (R := ↑(phiR r p J)) (phiR_true r p J)

theorem phiMap_gen (z : Source r p J) :
    phiMap r p J (PresentedGroup.of z) = phiGen r p J z :=
  PresentedGroup.toGroup.of (phiR_true r p J)

def intoOuter : Phi r p J →* OuterGroup r p J :=
  (extend r p J).comp (Tag.EL (Body r p J) Three).subtype

def phiC : Laws (directionMap r p J) :=
  OuterKit.install (phiGen r p J) (group (directionMap r p J)) (intoOuter r p J)
    rootOf rootOf_eval (phiR r p J) (phiR_true r p J)

theorem phiInstalled {x} (hx : x ∈ phiR r p J) :
    ∃ w ∈ phiC r p J, w.val = rename rootOf (OuterKit.syntaxOf x) :=
  OuterKit.installed (phiGen r p J) (group (directionMap r p J)) (intoOuter r p J)
    rootOf rootOf_eval (phiR r p J) (phiR_true r p J) hx

end LinearTest.Hon.Generate
