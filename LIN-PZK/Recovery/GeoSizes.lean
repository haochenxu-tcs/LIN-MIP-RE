import Recovery.GeoCoords

/-! # Enumerating the original row and line cells -/
noncomputable section
namespace LinearTest.Repair.Source
open Finset Star Flags Pruning
open scoped Classical
variable {p m : ℕ} [Fact p.Prime] (A : Source p)

theorem star_size (v : A.V) :
    (A.H.star v).card = 2 * Fintype.card (W (A.U v) p) := by
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] using
    (Fintype.card_congr (A.C v).index).symm

variable {v : A.V} {x y : A.F}

theorem idx_pos (h : A.H.base x = v) (s : A.sign x = 1) :
    A.idx v true (A.loc v x) = x := by
  rw [← A.pos.mp s,A.loc_index v h]

theorem idx_neg (h : A.H.base x = v) (s : A.sign x ≠ 1) :
    A.idx v false (A.loc v x) = x := by
  rw [← A.neg.mp s,A.loc_index v h]

theorem loc_injective (hx : A.H.base x = v) (hy : A.H.base y = v)
    (hl : A.loc v x = A.loc v y) (hs : A.sign x = A.sign y) : x = y :=
  (A.loc_index v hx).symm.trans ((congrArg₂ (A.idx v) (A.same hs) hl).trans (A.loc_index v hy))

namespace Labels
variable {A} (B : A.Labels m)
include B

theorem row_iff (hx : A.H.base x = v) (hy : A.H.base y = v)
    (sx : A.sign x = 1) (sy : A.sign y = 1) : A.H.edge x = A.H.edge y ↔
    rkey p (A.U v) (A.loc v x) = rkey p (A.U v) (A.loc v y) := by
  have h := B.rows v (A.loc v x) (A.loc v y)
  rwa [A.idx_pos hx sx,A.idx_pos hy sy] at h

theorem line_iff (hx : A.H.base x = v) (hy : A.H.base y = v)
    (sx : A.sign x ≠ 1) (sy : A.sign y ≠ 1) : A.H.edge x = A.H.edge y ↔
    lkey p (A.U v) (A.loc v x) = lkey p (A.U v) (A.loc v y) := by
  have h := B.lines v (A.loc v x) (A.loc v y)
  rwa [A.idx_neg hx sx,A.idx_neg hy sy] at h

theorem row_size (v : A.V) (w : W (A.U v) p) :
    (A.H.cell (A.H.edge (A.idx v true w))).card = Fintype.card (A.U v) := by
  let f (a : A.U v) := A.idx v true (a,w.2)
  have h : A.H.cell (A.H.edge (A.idx v true w)) = univ.image f := by
    ext j
    rw [A.H.mem_cell,mem_image]
    constructor
    · intro hj
      have hb := (A.H.edge_base hj).trans (A.idx_at v true w)
      have hs := (B.side _ _ hj).trans (A.pos.mpr (A.plus_at v true w))
      have hk := (B.row_iff hb (A.idx_at v true w) hs (A.pos.mpr (A.plus_at v true w))).mp hj
      rw [A.loc_at] at hk
      refine ⟨(A.loc v j).1,mem_univ _,?_⟩
      apply Eq.trans _ (A.idx_pos hb hs)
      exact congrArg (A.idx v true) (Prod.ext rfl hk.symm)
    · rintro ⟨a,_,rfl⟩
      exact (B.rows v _ _).mpr rfl
  have hi : Function.Injective f := by
    intro x y hxy
    simpa only [f,A.loc_at] using congrArg (fun j => (A.loc v j).1) hxy
  rw [h,card_image_of_injective _ hi,card_univ]

theorem line_size (v : A.V) (w : W (A.U v) p) :
    (A.H.cell (A.H.edge (A.idx v false w))).card = p := by
  let f (a : ZMod p) := A.idx v false (w.1,a,w.2.2 - w.2.1 • w.1 + a • w.1)
  have h : A.H.cell (A.H.edge (A.idx v false w)) = univ.image f := by
    ext j
    rw [A.H.mem_cell,mem_image]
    constructor
    · intro hj
      have hb := (A.H.edge_base hj).trans (A.idx_at v false w)
      have sn := A.neg.mpr (A.plus_at v false w)
      have hs : A.sign j ≠ 1 := fun h => sn ((B.side _ _ hj).symm.trans h)
      have hk := (B.line_iff hb (A.idx_at v false w) hs sn).mp hj
      rw [A.loc_at] at hk
      have ht : w.1 = (A.loc v j).1 := congrArg (fun z : A.U v × A.U v => z.1) hk.symm
      have hz : w.2.2 - w.2.1 • w.1 =
          (A.loc v j).2.2 - (A.loc v j).2.1 • (A.loc v j).1 := congrArg Prod.snd hk.symm
      refine ⟨(A.loc v j).2.1,mem_univ _,?_⟩
      apply Eq.trans _ (A.idx_neg hb hs)
      apply congrArg (A.idx v false)
      refine Prod.ext ht (Prod.ext rfl ?_)
      exact (congrArg₂ (· + ·) hz (congrArg ((A.loc v j).2.1 • ·) ht)).trans
        (sub_add_cancel _ _)
    · rintro ⟨a,_,rfl⟩
      exact (B.lines v _ _).mpr (Prod.ext rfl (add_sub_cancel_right _ _))
  have hi : Function.Injective f := by
    intro x y hxy
    simpa only [f,A.loc_at] using congrArg (fun j => (A.loc v j).2.1) hxy
  rw [h,card_image_of_injective _ hi,card_univ,ZMod.card]

theorem cell_size (x : A.F) :
    (A.H.cell (A.H.edge x)).card =
      if A.sign x = 1 then Fintype.card (A.U (A.H.base x)) else p := by
  obtain ⟨b,w,hw⟩ := A.index_surj (A.H.base x) (i:=x) rfl
  rw [← hw,A.idx_at]
  cases b <;> simp only [A.pos,A.plus_at,Bool.false_eq_true,if_false,if_true]
  · exact B.line_size _ _
  · exact B.row_size _ _

end Labels
end LinearTest.Repair.Source
