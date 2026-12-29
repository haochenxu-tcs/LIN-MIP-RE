import Advance.QuotTemplate
import Advance.OuterPhi
import Recovery.HonResult

/-! Instantiate the template with the actual coefficient space and
alphabet. The quotient is chosen once for r,p,J, before the family of
strategies and before the expander components. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
namespace LinearTest.Hon.FiniteImage
open Draw Test Words BitGame ChartsRecovery Parity Filter Atom Panel Generate Equiv
open scoped Classical Topology
attribute [local irreducible] System.time

variable (r p : ℕ) [Fact p.Prime] (J : Type) [Fintype J]

abbrev groupAt := Local p (Wide r p J)

def actual : ∀ i, groupAt r p J i →* Phi r p J :=
  incl (LinearMap.range (coeffMap r p J)).subtype

theorem faithful :
    ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (π : Phi r p J →* Q),
      Function.Surjective π ∧ ∀ i, Function.Injective (π.comp (actual r p J i)) :=
  simultaneous (LinearMap.range (coeffMap r p J)).subtype Subtype.val_injective (outer r p J)

def Q : Type := (faithful r p J).choose
instance qGroup : Group (Q r p J) := (faithful r p J).choose_spec.choose
instance qFinite : Fintype (Q r p J) := (faithful r p J).choose_spec.choose_spec.choose

def proj : Phi r p J →* Q r p J := (faithful r p J).choose_spec.choose_spec.choose_spec.choose

theorem proj_onto : Function.Surjective (proj r p J) :=
  (faithful r p J).choose_spec.choose_spec.choose_spec.choose_spec.1

theorem inj (i : Three) : Function.Injective ((proj r p J).comp (actual r p J i)) :=
  (faithful r p J).choose_spec.choose_spec.choose_spec.choose_spec.2 i

def fixed : PanelRepair.Template p (Q r p J) :=
  template (V:=Wide r p J) (fun i => PanelRepair.Free.quotientAction _ (inj r p J i))

theorem fixed_degree (i : Three) :
    p ≤ Fintype.card ((fixed r p J).U i) ∧
    Fintype.card ((fixed r p J).U i) ≤ p ^ exponent r J := by
  fin_cases i
  · exact (degree r p J).2
  · exact (degree r p J).2
  · change p ≤ Fintype.card (ZMod p) ∧ Fintype.card (ZMod p) ≤ p ^ exponent r J
    rw [ZMod.card]
    exact ⟨le_rfl,(degree r p J).2.1.trans (degree r p J).2.2⟩

theorem auxiliary_agrees (t : Slot) (h : (fixed r p J).K t) (q : Q r p J) :
    let D := fixed r p J
    (D.quotient (PanelRepair.Atlas.exchange t).1).act (D.right t h) q =
      (D.quotient t.1).act (D.left t h) q := by
  exact congrArg (fun x => proj r p J x * q)
    (same_in_EL (LinearMap.range (coeffMap r p J)).subtype t h)

def localWord : ∀ i, groupAt r p J i → W (Native r J (H r p J))
  | 0, x => wordAt 0 (Pair.first (sectionMap r p J) x)
  | 1, x => wordAt 2 (Pair.second (sectionMap r p J) x)
  | 2, x => wordAt 1 (Pair.third x)

def label : ∀ t : Slot, D p (Wide r p J) (kind t) → H r p J
  | (0,true), d => (sectionMap r p J d,0)
  | (1,true), d => (sectionMap r p J d,0)
  | (0,false), d => (0,d)
  | (2,true), d => (0,d)
  | (1,false), d => (0,d)
  | (2,false), d => (0,d)

theorem translation_root (t : Slot) (d : (fixed r p J).D ((fixed r p J).kind t)) :
    actual r p J t.1 ((fixed r p J).translation t d) =
      root (next_ne (kind t)) (baseCoeff (kind t) (label r p J t d)) := by
  have e (x : Wide r p J) : coeffMap r p J (sectionMap r p J x) = x.val :=
    congrArg Subtype.val (section_left r p J x)
  rcases t with ⟨i,b⟩
  fin_cases i <;> cases b
  · exact forward_line 0 (LinearMap.range (coeffMap r p J)).subtype d
  · change _ = root (next_ne 0) (coeffMap r p J (sectionMap r p J d))
    rw [e]
    exact forward_row 0 (LinearMap.range (coeffMap r p J)).subtype d
  · exact backward_line 2 (LinearMap.range (coeffMap r p J)).subtype d
  · change _ = root (next_ne 0) (coeffMap r p J (sectionMap r p J d))
    rw [e]
    exact backward_row 2 (LinearMap.range (coeffMap r p J)).subtype d
  · exact forward_line 1 (scalar p (Body r p J)) d
  · exact forward_row 1 (scalar p (Body r p J)) d

variable {r p J} {k : ℕ} {O : Type}
    (A : System r k J (H r p J)) (B : Family r k O J) (S : ∀ i, (A.pad B i).Points p)

def run (a : Three) (i : ℕ) (x : groupAt r p J a) : Perm (Pt (S i).dim) :=
  A.runWord B S i (localWord r p J a x)

theorem raw_near {l : Filter ℕ} (hz : HasZero A B S l)
    (t : Slot) (d : (fixed r p J).D ((fixed r p J).kind t)) :
    Panel.Close l (fun n => run A B S t.1 n ((fixed r p J).translation t d))
      (rootSeq A B S (kind t) (label r p J t d)) := by
  rcases t with ⟨i,b⟩
  fin_cases i <;> cases b
  · change Panel.Close l (pairs A B S 0 (Pair.first (sectionMap r p J) (Pair.line d)))
      (rootSeq A B S 1 (0,d))
    simp only [Pair.first,Pair.line,smul_zero,sub_zero,map_zero]
    exact snd_close A B S hz 0 (0,d)
  · change Panel.Close l (pairs A B S 0 (Pair.first (sectionMap r p J) (Pair.row d)))
      (rootSeq A B S 0 (sectionMap r p J d,0))
    simp only [Pair.first,Pair.row,zero_smul,sub_zero,map_zero]
    exact fst_close A B S hz 0 _
  · change Panel.Close l (pairs A B S 2 (Pair.second (sectionMap r p J) (Pair.line d)))
      (rootSeq A B S 2 (0,d))
    simp only [Pair.second,Pair.line,map_zero]
    exact fst_close A B S hz 2 _
  · change Panel.Close l (pairs A B S 2 (Pair.second (sectionMap r p J) (Pair.row d)))
      (rootSeq A B S 0 (sectionMap r p J d,0))
    simp only [Pair.second,Pair.row,map_zero]
    exact snd_close A B S hz 2 _
  · change Panel.Close l (pairs A B S 1 (Pair.third (Pair.line d))) (rootSeq A B S 2 (0,d))
    simp only [Pair.third,Pair.line,mul_zero,sub_zero]
    exact snd_close A B S hz 1 _
  · change Panel.Close l (pairs A B S 1 (Pair.third (Pair.row d))) (rootSeq A B S 1 (0,d))
    simp only [Pair.third,Pair.row,zero_mul,sub_zero]
    exact fst_close A B S hz 1 _

theorem raw_shared {l : Filter ℕ} (hs : Shared A B S (sectionMap r p J) l)
    (t : Slot) (h : (fixed r p J).K t) :
    let D := fixed r p J
    let t' := PanelRepair.Atlas.exchange t
    Panel.Close l (fun i => run A B S t'.1 i (D.right t h))
      (fun i => run A B S t.1 i (D.left t h)) := by
  rcases t with ⟨i,b⟩
  fin_cases i <;> cases b
  · exact (hs.2.1 h.toAdd).symm
  · exact (hs.1 h.toAdd).symm
  · exact (hs.2.2 h.toAdd).symm
  · exact hs.1 h.toAdd
  · exact hs.2.2 h.toAdd
  · exact hs.2.1 h.toAdd

variable (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (ℓ : ℕ) {l : Filter ℕ}
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
include hs

theorem raw_acts (a : Three) :
    acts (X:=fun i => Pt (S i).dim) l (run (concrete k p σ P C) B S a) := by
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := local_groups σ P C B ℓ hs
  fin_cases a
  · exact h₁
  · exact h₂
  · exact h₃

end LinearTest.Hon.FiniteImage
