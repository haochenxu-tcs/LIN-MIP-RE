import Recovery.MassAtlas
import Recovery.MassCharts

/-! # Realizing the original atlas by free actions of the pair groups -/
noncomputable section
namespace LinearTest.PanelRepair
open Star
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {L H X : Type} [Group L] [Group H] [MulAction L X]

def Free.vertexAction (R : Free (L × H) X) : MulAction L R.Vertex where
  smul := R.push
  one_smul v := Prod.ext (one_mul v.1) rfl
  mul_smul a b v := Prod.ext (mul_assoc a b v.1) rfl

def Free.asPair [Fintype L] [Fintype X] (R : Free (L × H) X)
    (ha : ∀ a x, R.act (a,1) x = a • x)
    (U : Type) [AddCommGroup U] [Module (ZMod p) U] [Fintype U] (e : W U p ≃ H) :
    Pair p L X where
  U := U
  V := R.Vertex
  finV := Fintype.ofFinite _
  action := R.vertexAction
  free := R.push_free
  chart := R.chart e
  equivariant a v w := (R.auxiliary e a v w).symm.trans (ha a _)

/-- The only mixed-star calculation in these inputs is the regular
group model at each of the three types. The identities for every
individual star follow by transport through the free actions. -/
def Atlas.fromFree [Fintype L] [Fintype X]
    (J : Fin 3 → Type) [∀ i, Group (J i)]
    (R : ∀ i, Free (L × J i) X) (ha : ∀ i a x, (R i).act (a,1) x = a • x)
    (U : Fin 3 → Type) [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod p) (U i)]
    [∀ i, Fintype (U i)] (e : ∀ i, W (U i) p ≃ J i)
    (kind : Tag → Fin 3) (D : Fin 3 → Type)
    [∀ i, AddCommGroup (D i)] [∀ i, Module (ZMod p) (D i)]
    (ι : ∀ t : Tag, D (kind t) → J t.1)
    (r : ∀ i, D (kind (i,true)) ≃ₗ[ZMod p] U i)
    (l : ∀ i, D (kind (i,false)) ≃ₗ[ZMod p] ZMod p)
    (hr : ∀ i d w, e i (row (r i d) w) = ι (i,true) d * e i w)
    (hl : ∀ i d w, e i (line (l i d) w) = ι (i,false) d * e i w)
    (rev : Tag → Tag) (hinv : Function.Involutive rev)
    (hd : ∀ t, (rev t).1 ≠ t.1) (hs : ∀ t, kind t = kind (rev t))
    (g : Tag → Equiv.Perm X) (hg : ∀ t x, g (rev t) (g t x) = x)
    (hc : ∀ (a : L) t x, g t (a • x) = a • g t x)
    (he : ∀ t d x, g t ((R t.1).act (1,ι t d) x) =
      (R (rev t).1).act (1,ι (rev t) (cast (congrArg D (hs t)) d)) (g t x)) :
    Atlas p L X where
  j i := (R i).asPair (ha i) (U i) (e i)
  kind := kind
  D := D
  move t d := (R t.1).act (1,ι t d)
  rowMap := r
  lineMap := l
  rows i d v w := (R i).action (e i) _ v w _ (hr i d w)
  lines i d v w := (R i).action (e i) _ v w _ (hl i d w)
  rev := rev
  rev_sq := hinv
  distinct := hd
  same := hs
  glue := g
  back := hg
  commute := hc
  match_move := he

end LinearTest.PanelRepair
