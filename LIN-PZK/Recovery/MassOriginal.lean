import Recovery.MassIncidence
import LinearTest.RepairOriginal

/-! # Extracting both orientations of the original mixed stars -/
noncomputable section
namespace LinearTest.PanelRepair.Atlas
open Star Pruning
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {L X : Type} [Group L] [MulAction L X] [Fintype X]
    (P : Atlas p L X)

def raw (i : Fin 3) (v : (P.j i).V) (w : Bool × W (P.j i).U p) :
    ↥(P.geometry.star ⟨i,v⟩) :=
  ⟨((P.j i).chart (v,w.2),i,w.1),P.geometry.mem_star.mpr (P.at_chart _ _ _ _)⟩

theorem raw_bijective (i : Fin 3) (v : (P.j i).V) : Function.Bijective (P.raw i v) := by
  constructor
  · rintro ⟨b,w⟩ ⟨c,z⟩ he
    have he' : ((P.j i).chart (v,w),i,b) = ((P.j i).chart (v,z),i,c) :=
      congrArg Subtype.val he
    exact Prod.ext (Prod.mk.inj (Prod.mk.inj he').2).2
      (Prod.mk.inj ((P.j i).chart.injective (Prod.mk.inj he').1)).2
  · rintro ⟨⟨x,j,b⟩,hx⟩
    have hh : P.base (x,j,b) = ⟨i,v⟩ := P.geometry.mem_star.mp hx
    obtain rfl : j = i := congrArg Sigma.fst hh
    obtain ⟨⟨u,w⟩,rfl⟩ := (P.j j).chart.surjective x
    rw [P.at_chart] at hh
    obtain rfl : u = v := Sigma.mk.inj_iff.mp hh |>.2 |> eq_of_heq
    exact ⟨(b,w),Subtype.ext rfl⟩

def original (i : Fin 3) (v : (P.j i).V) : P.geometry.Original ⟨i,v⟩ p (P.j i).U where
  index := Equiv.ofBijective _ (P.raw_bijective i v)
  flip _ _ := rfl
  rows d w := by
    apply (P.orbit (i,true) ((P.j i).chart (v,w)) ((P.j i).chart (v,row d w))).mpr
    exact ⟨(P.rowMap i).symm d,by rw [P.rows,LinearEquiv.apply_symm_apply]⟩
  lines d w := by
    apply (P.orbit (i,false) ((P.j i).chart (v,w)) ((P.j i).chart (v,line d w))).mpr
    exact ⟨(P.lineMap i).symm d,by rw [P.lines,LinearEquiv.apply_symm_apply]⟩

end LinearTest.PanelRepair.Atlas
