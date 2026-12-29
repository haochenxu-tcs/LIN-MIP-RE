import Recovery.MassFromFree
import Recovery.MassOrient

/-!
# Fixed group data of the three pair models

The panel group at a slot embeds into the two incident pair groups.
The two embeddings read the same translation of the common panel
parameter. The template contains no sequence of actions or codes.
-/
noncomputable section
namespace LinearTest.PanelRepair
open Star Atlas ExpanderMass Filter
open scoped Classical Topology

structure Template (p : ℕ) [Fact p.Prime] (Q : Type) where
  J : Fin 3 → Type
  [grp : ∀ i, Group (J i)]
  [finJ : ∀ i, Fintype (J i)]
  quotient : ∀ i, Free (J i) Q
  U : Fin 3 → Type
  [add : ∀ i, AddCommGroup (U i)]
  [modu : ∀ i, Module (ZMod p) (U i)]
  [finU : ∀ i, Fintype (U i)]
  regular : ∀ i, W (U i) p ≃ J i
  kind : Tag → Fin 3
  same : ∀ t, kind t = kind (exchange t)
  D : Fin 3 → Type
  [addD : ∀ i, AddCommGroup (D i)]
  [moduD : ∀ i, Module (ZMod p) (D i)]
  K : Tag → Type
  [grpK : ∀ t, Group (K t)]
  [finK : ∀ t, Fintype (K t)]
  left : ∀ t, K t →* J t.1
  right : ∀ t, K t →* J (exchange t).1
  injL : ∀ t, Function.Injective (left t)
  injR : ∀ t, Function.Injective (right t)
  param : ∀ t, D (kind t) → K t
  adjacent : ∀ t d, right t (param t d) =
    left (exchange t) (param (exchange t) (cast (congrArg D (same t)) d))
  rowMap : ∀ i, D (kind (i,true)) ≃ₗ[ZMod p] U i
  lineMap : ∀ i, D (kind (i,false)) ≃ₗ[ZMod p] ZMod p
  rows : ∀ i d w, regular i (row (rowMap i d) w) =
    left (i,true) (param (i,true) d) * regular i w
  lines : ∀ i d w, regular i (line (lineMap i d) w) =
    left (i,false) (param (i,false) d) * regular i w

attribute [instance] Template.grp Template.finJ Template.add Template.modu Template.finU
  Template.addD Template.moduD Template.grpK Template.finK

namespace Template
variable {p : ℕ} [Fact p.Prime] {Q : Type} (D : Template p Q)

def translation (t : Tag) (d : D.D (D.kind t)) := D.left t (D.param t d)

variable {L X : Type} [Group L] [Fintype L] [Fintype X] [MulAction L X]
    (R : ∀ i, Free (L × D.J i) X)

def step (t : Tag) (d : D.D (D.kind t)) (x : X) :=
  (R t.1).act (1,D.translation t d) x

def glued (ha : ∀ i a x, (R i).act (a,1) x = a • x)
    (g : Tag → Equiv.Perm X) (hc : ∀ t (a : L) x, g t (a • x) = a • g t x)
    (hm : ∀ t h x, g t ((R t.1).act (1,D.left t h) x) =
      (R (exchange t).1).act (1,D.right t h) (g t x)) : Atlas p L X :=
  Atlas.fromFree D.J R ha D.U D.regular D.kind D.D D.translation D.rowMap D.lineMap
    D.rows D.lines exchange exchange_inv exchange_ne D.same (orient g) (orient_back g)
    (orient_commute g hc) (orient_match (D.step R) D.same g (fun t d x => by
      have he := hm t (D.param t d) x
      rw [D.adjacent] at he
      exact he))

end Template

section Transfer
variable {X : ℕ → Type} [∀ n, Fintype (X n)] (U V : ∀ n, Equiv.Perm (X n))

def near := Tendsto (fun n => density {x | U n x ≠ V n x}) atTop (𝓝 0)

theorem near_comp (W : ∀ n, Equiv.Perm (X n)) (hu : near U V) (hv : near V W) :
    near U W := by
  unfold near at *
  have ht := hu.add hv
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => density_nonneg _) ?_ ht
  intro n
  apply density_union_bound
  intro x hx
  by_cases h : U n x = V n x
  · exact Or.inr (fun he => hx (h.trans he))
  · exact Or.inl h

end Transfer
end LinearTest.PanelRepair
