import Recovery.GeoChambers

/-! # The literal triangle subset and its symmetry action

Distinct selected letters are distinct six-element subsets of the
original flags. For each acting element we construct a permutation of
the selected triangles. On the original flags this permutation is
exactly the given action and pullback preserves the code. -/
noncomputable section
namespace LinearTest.Repair.Cover
open Finset Star Flags Selection Pruning
open scoped BigOperators Classical
variable {p M : ℕ} [Fact p.Prime] {δ η : ℝ} {A : Source p}
    (D : Cover A M δ η) (q : ℕ)

def fiber (t : D.Triangles q) : Finset A.F :=
  (univ.filter fun k => (D.chosen q t.1).G.tri k = t.2).image
    (fun k => (D.S.keep q).flag ⟨t.1,k⟩)

theorem fiber_card (t : D.Triangles q) : (D.fiber q t).card = 6 := by
  have hi : Function.Injective (fun k : (D.chosen q t.1).F => (D.S.keep q).flag ⟨t.1,k⟩) := by
    intro x y h
    have he := (D.S.keep q).flag.injective h
    cases he
    rfl
  rw [fiber,card_image_of_injective _ hi]
  exact (D.chosen q t.1).six t.2

theorem preserves_label (t : D.Triangles q) (j : D.Positions q)
    (hj : (D.S.keep q).flag j ∈ D.fiber q t) :
    (⟨j.1,(D.chosen q j.1).G.tri j.2⟩ : D.Triangles q) = t := by
  obtain ⟨k,hk,he⟩ := mem_image.mp hj
  have he' := (D.S.keep q).flag.injective he
  subst j
  exact congrArg (Sigma.mk t.1) (mem_filter.mp hk).2

def embedding : D.Triangles q ↪ Finset A.F where
  toFun := D.fiber q
  inj' := by
    rintro ⟨i,x⟩ t e
    obtain ⟨j,rfl⟩ := (D.chosen q i).full.1 x
    apply D.preserves_label q t ⟨i,j⟩
    rw [← e]
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

variable {L : Type} [Group L] [MulAction L A.F] [MulAction L A.V] [MulAction L A.E]

def Acts (L : Type) [Group L] [MulAction L A.F] : Prop :=
  ∀ a : L, ∃ π : Equiv.Perm (D.Triangles q),
    (∀ t, (D.embedding q t).map (MulAction.toPerm a).toEmbedding = D.embedding q (π t)) ∧
    ∀ f ∈ D.code q, (fun i x => f (π ⟨i,x⟩).1 (π ⟨i,x⟩).2) ∈ D.code q

theorem acts (hr : D.Realizes q) (ha : A.H.Action L) (hc : D.Compatible L) : D.Acts q L := by
  intro a
  obtain ⟨H,he⟩ := hc a
  let permute (t : D.Triangles q) : D.Triangles q :=
    ⟨H.index A q t.1,H.π t.1.val t.2⟩
  have image (t : D.Triangles q) :
      (D.embedding q t).map (MulAction.toPerm a).toEmbedding = D.embedding q (permute t) := by
    obtain ⟨i,x⟩ := t
    obtain ⟨j,rfl⟩ := (D.chosen q i).full.1 x
    let y : D.Triangles q := ⟨H.index A q i,(D.chosen q (H.index A q i)).G.tri (H.φ i.val j)⟩
    have hy : permute ⟨i,(D.chosen q i).G.tri j⟩ = y :=
      congrArg (Sigma.mk (H.index A q i)) (H.tri i.val j).symm
    rw [hy]
    have hi : D.embedding q ⟨i,(D.chosen q i).G.tri j⟩ = A.orbit (D.S.flag ⟨i.val,j⟩) :=
      (hr i j).2.2
    have hj : D.embedding q y = A.orbit (D.S.flag ⟨H.σ i.val,H.φ i.val j⟩) :=
      (hr (H.index A q i) (H.φ i.val j)).2.2
    rw [hi,hj,← he]
    simp [Source.orbit,ha.flip,ha.swap]
  have inj : Function.Injective permute := by
    intro x y e
    apply (D.embedding q).injective
    apply Finset.map_injective (MulAction.toPerm a).toEmbedding
    rw [image,image,e]
  let π := Equiv.ofBijective permute
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  exact ⟨π,image,fun _ hf => H.invariant A q hf⟩

end LinearTest.Repair.Cover
