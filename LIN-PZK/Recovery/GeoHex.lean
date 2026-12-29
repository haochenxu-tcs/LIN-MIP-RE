import Recovery.GeoDeck
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

/-! # Triangles without a regularity or simplicity assumption
An unerased braid on the original flags implies a six-element orbit.
We keep the original labels in the triangle type. -/
noncomputable section
namespace LinearTest.Repair.Deck
open Finset
open scoped Classical
variable {F V : Type} (D : Deck F V)

def hex (x : F) : Finset F :=
  {x,D.tip x,D.rev x,D.tip (D.rev x),D.rev (D.tip x),D.tip (D.rev (D.tip x))}

theorem own (x : F) : x ∈ D.hex x := by simp [hex]

theorem hex_tip (x : F) : D.hex (D.tip x) = D.hex x := by
  ext j
  simp only [hex,mem_insert,mem_singleton,D.tip_sq x]
  tauto

theorem hex_rev (x : F) (hx : D.live x) : D.hex (D.rev x) = D.hex x := by
  ext j
  simp only [hex,mem_insert,mem_singleton,D.rev_sq x,← D.braid x hx,D.tip_sq (D.rev (D.tip x))]
  tauto

theorem third (x : F) (hx : D.live x) :
    D.atV (D.rev (D.tip (D.rev x))) = D.atV (D.rev (D.tip x)) := by
  rw [← D.braid x hx,D.vert_tip]

theorem third_ne (x : F) (hx : D.live x) :
    D.atV (D.rev x) ≠ D.atV (D.rev (D.tip x)) := by
  have hn := D.distinct (D.tip (D.rev x))
  rwa [D.vert_tip,D.third x hx] at hn

theorem last_ne (x : F) : D.atV x ≠ D.atV (D.rev (D.tip x)) := by
  simpa only [D.vert_tip] using D.distinct (D.tip x)

theorem hex_card (x : F) (hx : D.live x) : (D.hex x).card = 6 := by
  let s := fun a => ({a,D.tip a} : Finset F)
  have hcard (a : F) : (s a).card = 2 := by
    simp [s,Ne.symm (D.tip_ne a)]
  have eq (a b : F) (h : a ∈ s b) : D.atV a = D.atV b := by
    simp only [s,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · rfl
    · exact D.vert_tip _
  have hd {a b : F} (h : D.atV a ≠ D.atV b) : Disjoint (s a) (s b) :=
    disjoint_left.mpr fun j hj hk => h ((eq j a hj).symm.trans (eq j b hk))
  have e : D.hex x = s x ∪ (s (D.rev x) ∪ s (D.rev (D.tip x))) := by
    ext j
    simp only [s,hex,mem_union,mem_insert,mem_singleton]
    tauto
  rw [e,card_union_of_disjoint (disjoint_union_right.mpr
    ⟨hd (D.distinct x),hd (D.last_ne x)⟩),card_union_of_disjoint (hd (D.third_ne x hx)),
    hcard,hcard,hcard]

theorem all_vertices {x y : F} (h : D.hex y = D.hex x) :
    D.atV y = D.atV x ∨ D.atV y = D.atV (D.rev x) ∨ D.atV y = D.atV (D.rev (D.tip x)) := by
  have h' : y ∈ D.hex x := by rw [← h];exact D.own y
  simp only [hex,mem_insert,mem_singleton] at h'
  rcases h' with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [D.vert_tip]

theorem vertex_pair {x y : F} (h : D.hex y = D.hex x)
    (hv : D.atV y = D.atV x) : y = x ∨ y = D.tip x := by
  have h' : y ∈ D.hex x := by rw [← h];exact D.own y
  simp only [hex,mem_insert,mem_singleton] at h'
  rcases h' with h'|h'|h'|h'|h'|h'
  · exact Or.inl h'
  · exact Or.inr h'
  · exact (D.distinct x ((congrArg D.atV h').symm.trans hv).symm).elim
  · exact (D.distinct x ((D.vert_tip _).symm.trans ((congrArg D.atV h').symm.trans hv)).symm).elim
  · exact (D.last_ne x ((congrArg D.atV h').symm.trans hv).symm).elim
  · exact (D.last_ne x ((D.vert_tip _).symm.trans ((congrArg D.atV h').symm.trans hv)).symm).elim

variable {D} (u : D.Part)

abbrev Tri := {s : Finset F // ∃ j : D.Positions u, D.hex j = s}
def tri (j : D.Positions u) : Tri u := ⟨D.hex j,j,rfl⟩

theorem tri_surj : Function.Surjective (tri u) := by
  rintro ⟨_,j,rfl⟩
  exact ⟨j,rfl⟩

theorem tri_flip (j : D.Positions u) : tri u (t u j) = tri u j :=
  Subtype.ext (D.hex_tip _)
theorem tri_swap (j : D.Positions u) : tri u (r u j) = tri u j :=
  Subtype.ext (D.hex_rev _ j.property.1)

theorem triple (j k : D.Positions u) (h : tri u j = tri u k) :
    vertex u k = vertex u j ∨ vertex u k = vertex u (r u j) ∨ vertex u k = vertex u (r u (t u j)) :=
  (D.all_vertices (x:=j.val) (y:=k.val) (congrArg Subtype.val h.symm)).imp
    (fun e => Subtype.ext e) (Or.imp (fun e => Subtype.ext e) (fun e => Subtype.ext e))

theorem fiber [Fintype F] (j : D.Positions u) :
    (univ.filter fun k => tri u k = tri u j).image Subtype.val = D.hex j.val := by
    ext x
    constructor
    · intro h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      have hh : D.hex k = D.hex j := congrArg Subtype.val (mem_filter.mp hk).2
      rw [← hh]
      exact D.own _
    · intro h
      simp only [hex,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl
      · exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
      · exact mem_image.mpr ⟨t u j,mem_filter.mpr ⟨mem_univ _,tri_flip _ _⟩,rfl⟩
      · exact mem_image.mpr ⟨r u j,mem_filter.mpr ⟨mem_univ _,tri_swap _ _⟩,rfl⟩
      · exact mem_image.mpr ⟨t u (r u j),mem_filter.mpr
          ⟨mem_univ _,(tri_flip _ _).trans (tri_swap _ _)⟩,rfl⟩
      · exact mem_image.mpr ⟨r u (t u j),mem_filter.mpr
          ⟨mem_univ _,(tri_swap _ _).trans (tri_flip _ _)⟩,rfl⟩
      · exact mem_image.mpr ⟨t u (r u (t u j)),mem_filter.mpr
          ⟨mem_univ _,(tri_flip _ _).trans ((tri_swap _ _).trans (tri_flip _ _))⟩,rfl⟩

theorem six [Fintype F] (a : Tri u) :
    (univ.filter fun j => tri u j = a).card = 6 := by
  obtain ⟨j,rfl⟩ := tri_surj u a
  rw [← card_image_of_injective _ (@Subtype.val_injective _ _),fiber u j]
  exact D.hex_card _ j.property.1

end LinearTest.Repair.Deck
