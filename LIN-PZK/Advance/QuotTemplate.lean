import Advance.QuotPair
import Recovery.MassRecovery

/-! A simultaneous, coherent realization of all six directed slots.
The two embeddings of each panel have identical image in the elementary
group, even before taking the fixed quotient. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000
namespace LinearTest.Hon.FiniteImage
open BitGame Panel PanelRepair.Atlas
open scoped Classical
abbrev Slot := PanelRepair.Tag

def kind : Slot → Three
  | (0,true) => 0
  | (0,false) => 1
  | (1,true) => 0
  | (1,false) => 2
  | (2,true) => 1
  | (2,false) => 2

theorem kind_same : ∀ t : Slot, kind t = kind (exchange t) := by decide

variable (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V]

def D : Three → Type
  | 0 => V
  | 1 => ZMod p
  | 2 => ZMod p

instance ad : ∀ i, AddCommGroup (D p V i)
  | 0 => inferInstanceAs (AddCommGroup V)
  | 1 => inferInstanceAs (AddCommGroup (ZMod p))
  | 2 => inferInstanceAs (AddCommGroup (ZMod p))

instance md : ∀ i, Module (ZMod p) (D p V i)
  | 0 => inferInstanceAs (Module (ZMod p) V)
  | 1 => inferInstanceAs (Module (ZMod p) (ZMod p))
  | 2 => inferInstanceAs (Module (ZMod p) (ZMod p))

instance fd [Fintype V] : ∀ i, Fintype (D p V i)
  | 0 => inferInstanceAs (Fintype V)
  | 1 => inferInstanceAs (Fintype (ZMod p))
  | 2 => inferInstanceAs (Fintype (ZMod p))

abbrev U (i : Three) := D p V (kind (i,true))
abbrev Local (i : Three) := Pair p (U p V i)
abbrev Side (t : Slot) := Multiplicative (D p V (kind t))

def lineMap : ∀ i : Three, D p V (kind (i,false)) ≃ₗ[ZMod p] ZMod p
  | 0 => LinearEquiv.refl _ _
  | 1 => LinearEquiv.refl _ _
  | 2 => LinearEquiv.refl _ _

def rowHom (i : Three) : Side p V (i,true) →* Local p V i where
  toFun x := Pair.row x.toAdd
  map_one' := rfl
  map_mul' x y := by
    refine Pair.ext ?_ ?_ ?_
    · rfl
    · exact (zero_add _).symm
    · change 0 = 0 + 0 + (0:ZMod p) • _
      simp

def lineHom (i : Three) : Side p V (i,false) →* Local p V i where
  toFun x := Pair.line (lineMap p V i x.toAdd)
  map_one' := by change Pair.line (lineMap p V i 0) = _; rw [map_zero]; rfl
  map_mul' x y := by
    apply Pair.ext (zero_add _).symm
    · exact map_add (lineMap p V i) x.toAdd y.toAdd
    · change 0 = 0 + 0 + (lineMap p V i x.toAdd) • (0:U p V i)
      simp

def incident : ∀ t, Side p V t →* Local p V t.1
  | (i,true) => rowHom p V i
  | (i,false) => lineHom p V i

theorem inc_inj : ∀ t, Function.Injective (incident p V t)
  | (_,true) => fun _ _ e => Multiplicative.toAdd.injective (congrArg Pair.x e)
  | (i,false) => fun _ _ e =>
      Multiplicative.toAdd.injective ((lineMap p V i).injective (congrArg Pair.y e))

def other : ∀ t, Side p V t →* Local p V (exchange t).1
  | (0,true) => rowHom p V 1
  | (0,false) => rowHom p V 2
  | (1,true) => rowHom p V 0
  | (1,false) => lineHom p V 2
  | (2,true) => lineHom p V 0
  | (2,false) => lineHom p V 1

theorem other_inj : ∀ t, Function.Injective (other p V t)
  | (0,true) => inc_inj p V (1,true)
  | (0,false) => inc_inj p V (2,true)
  | (1,true) => inc_inj p V (0,true)
  | (1,false) => inc_inj p V (2,false)
  | (2,true) => inc_inj p V (0,false)
  | (2,false) => inc_inj p V (1,false)

theorem adjacent (t : Slot) (d : D p V (kind t)) :
    other p V t (Multiplicative.ofAdd d) = incident p V (exchange t)
      (Multiplicative.ofAdd (cast (congrArg (D p V) (kind_same t)) d)) := by
  rcases t with ⟨i,b⟩
  fin_cases i <;> cases b <;> rfl

variable {p V} {R : Type} [Ring R] [Algebra (ZMod p) R] (L : V →ₗ[ZMod p] R)

def scalar (p : ℕ) [Fact p.Prime] (R : Type) [Ring R] [Algebra (ZMod p) R] :
    ZMod p →ₗ[ZMod p] R :=
  (LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p).smulRight (1:R)

def incl : ∀ i, Local p V i →* EL R
  | 0 => forward 0 L
  | 1 => backward 2 L
  | 2 => forward 1 (scalar p R)

theorem incl_inj [Nontrivial R] (hL : Function.Injective L) :
    ∀ i, Function.Injective (incl L i)
  | 0 => forward_inj 0 hL
  | 1 => backward_inj 2 hL
  | 2 => forward_inj 1 (show Function.Injective (scalar p R) from smul_left_injective _ one_ne_zero)

theorem same_in_EL (t : Slot) (h : Side p V t) :
    incl L (exchange t).1 (other p V t h) = incl L t.1 (incident p V t h) := by
  rcases t with ⟨i,b⟩
  fin_cases i <;> cases b
  all_goals
    simp only [Fin.zero_eta,Fin.reduceFinMk,exchange,kind,incl,other,incident,rowHom,lineHom,
      lineMap,MonoidHom.coe_mk,OneHom.coe_mk,LinearEquiv.refl_apply,forward_row,forward_line,
      backward_row,backward_line]
    try rfl

variable [Fintype V]
def template {Q : Type} (act : ∀ i, PanelRepair.Free (Local p V i) Q) :
    PanelRepair.Template p Q where
  J := Local p V
  quotient := act
  U := U p V
  regular _ := Pair.regular
  kind := kind
  same := kind_same
  D := D p V
  K := Side p V
  left := incident p V
  right := other p V
  injL := inc_inj p V
  injR := other_inj p V
  param _ := Multiplicative.ofAdd
  adjacent := adjacent p V
  rowMap _ := LinearEquiv.refl _ _
  lineMap := lineMap p V
  rows _ := Pair.rows
  lines i d := Pair.lines (lineMap p V i d)

theorem simultaneous [Nontrivial R] (hL : Function.Injective L) (h : Separates (EL R)) :
    ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (π : EL R →* Q),
      Function.Surjective π ∧ ∀ i, Function.Injective (π.comp (incl L i)) := by
  let F : Finset (EL R) := Finset.univ.biUnion fun i => Finset.univ.image (incl L i)
  have hf (i : Three) (a : Local p V i) : incl L i a ∈ F :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  obtain ⟨Q,gQ,hQ,π,hπ⟩ := h F
  exact ⟨π.range,inferInstance,Fintype.ofFinite _,π.rangeRestrict,
    fun x => by obtain ⟨x,y,rfl⟩ := x; exact ⟨y,rfl⟩,
    fun i a b e => incl_inj L hL i (hπ (hf i a) (hf i b) (congrArg Subtype.val e))⟩

end LinearTest.Hon.FiniteImage
