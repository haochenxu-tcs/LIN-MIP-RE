import LinearTest.SmoothIntegral

/-! # P E.1, explicit finite generating lists for the tag groups

One additional coordinate suffices to multiply arbitrary coefficients.
No property (T) assumption is used in these generation theorems.
-/
noncomputable section
namespace LinearTest.Levi.TagPart
open Tag Tag.Block
variable {R I G : Type} [Ring R] [Group G] {d : ℕ}

theorem third (hd : 3 ≤ d) (i k : Fin d) : ∃ j, i ≠ j ∧ j ≠ k := by
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  let c : Fin d := ⟨2,by omega⟩
  by_cases ha : i ≠ a ∧ a ≠ k
  · exact ⟨_,ha⟩
  by_cases hb : i ≠ b ∧ b ≠ k
  · exact ⟨_,hb⟩
  have hab : a ≠ b := by simp [a,b]
  have hac : a ≠ c := by simp [a,c]
  have hbc : b ≠ c := by simp [b,c]
  simp only [not_and_or,not_not] at ha hb
  refine ⟨c,?_⟩
  rcases ha with h|h <;> rcases hb with l|l <;> omega

def entries (hd : 3 ≤ d) (S : Subgroup (Matrix (Fin d) (Fin d) R)ˣ)
    (h₁ : ∀ {i j : Fin d} (h : i ≠ j), root h (1:R) ∈ S) : Subring R where
  carrier := {z : R | ∀ {i j : Fin d} (h : i ≠ j), root h z ∈ S}
  one_mem' := @h₁
  zero_mem' := by
    intro i j h
    have he : root h (0:R) = 1 := by apply Units.ext; simp [root]
    rw [he]
    exact S.one_mem
  add_mem' := by
    intro x y hx hy i j h
    rw [←root_add]
    exact S.mul_mem (hx h) (hy h)
  neg_mem' := by
    intro x hx i j h
    have he : (root h x)⁻¹ = root h (-x) := Units.ext rfl
    rw [←he]
    exact S.inv_mem (hx h)
  mul_mem' := by
    intro x y hx hy i k hik
    obtain ⟨j,hij,hjk⟩ := third hd i k
    rw [←root_commutator hij hjk hik]
    exact S.mul_mem (S.mul_mem (S.mul_mem (hx hij) (hy hjk)) (S.inv_mem (hx hij)))
      (S.inv_mem (hy hjk))

theorem elementary (hd : 3 ≤ d) (a : I → R) (ha : Subring.closure (Set.range a) = ⊤)
    (S : Subgroup (Matrix (Fin d) (Fin d) R)ˣ)
    (h₁ : ∀ {i j : Fin d} (h : i ≠ j), root h (1:R) ∈ S)
    (hgen : ∀ {i j : Fin d} (h : i ≠ j) (k : I), root h (a k) ∈ S) :
    EL R (Fin d) ≤ S := by
  have he : Subring.closure (Set.range a) ≤ entries hd S h₁ := by
    apply Subring.closure_le.mpr
    rintro _ ⟨k,rfl⟩ i j h
    exact hgen h k
  rw [ha] at he
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,j,h,z,rfl⟩
  have hz : z ∈ entries hd S h₁ := he (Subring.mem_top z)
  exact hz h

abbrev Labels (d : ℕ) (I : Type) := (Roots d × Option I) ⊕ Fin d ⊕ Fin d

def tagGen (d : ℕ) (a : I → R) : Labels d I → J R (Fin d)
  | .inl (p,none) => ⟨diagonalJ (root p.property 1),root_mem p.property _⟩
  | .inl (p,some k) => ⟨diagonalJ (root p.property (a k)),root_mem p.property _⟩
  | .inr (.inl i) => ⟨_,row_mem (Pi.single i (1:R))⟩
  | .inr (.inr i) => ⟨_,col_mem (Pi.single i (1:R))⟩

def insertMiddle {D : Type} [Fintype D] [DecidableEq D] :
    (Matrix D D R)ˣ →* Block R D where
  toFun := diagonalJ
  map_one' := rfl
  map_mul' u v := by simp [diagonalJ,product]

theorem tagGen_closure (hd : 3 ≤ d) (a : I → R) (ha : Subring.closure (Set.range a) = ⊤) :
    Subgroup.closure (Set.range (tagGen d a)) = ⊤ := by
  let H := Subgroup.closure (Set.range (tagGen d a))
  have hu (k) : tagGen d a k ∈ H := Subgroup.subset_closure ⟨k,rfl⟩
  let K := H.map (J R (Fin d)).subtype
  have hL : EL R (Fin d) ≤ K.comap insertMiddle := by
    apply elementary hd a ha
    · exact fun {i j} h => ⟨_,hu (.inl (⟨(i,j),h⟩,none)),rfl⟩
    · exact fun {i j} h k => ⟨_,hu (.inl (⟨(i,j),h⟩,some k)),rfl⟩
  let eval : (ℕ → Block R (Fin d)) →* Block R (Fin d) :=
    { toFun := fun σ => σ 0, map_one' := rfl, map_mul' := fun _ _ => rfl }
  letI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
  apply H.eq_top_iff'.mpr
  intro g
  have hm : g.val ∈ K := generate_units (K.comap eval)
    (fun i => ⟨_,hu (.inr (.inl i)),rfl⟩) (fun i => ⟨_,hu (.inr (.inr i)),rfl⟩)
    (fun l => hL (l 0).property) (fun _ => g)
  obtain ⟨x,hx,hxg⟩ := hm
  exact (Subtype.ext hxg : x = g) ▸ hx

def ringGen (a : I → G) : I ⊕ I → MonoidAlgebra ℤ G
  | .inl i => MonoidAlgebra.of ℤ G (a i)
  | .inr i => MonoidAlgebra.of ℤ G (a i)⁻¹

theorem ringGen_closure (a : I → G) (ha : Subgroup.closure (Set.range a) = ⊤) :
    Subring.closure (Set.range (ringGen a)) = ⊤ := by
  let S := Subring.closure (Set.range (ringGen a))
  let m := MonoidAlgebra.of ℤ G
  have hm (g : G) : m g ∈ S ∧ m g⁻¹ ∈ S := by
    have hg : g ∈ Subgroup.closure (Set.range a) := by rw [ha];exact Subgroup.mem_top _
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨Subring.subset_closure ⟨.inl i,rfl⟩,Subring.subset_closure ⟨.inr i,rfl⟩⟩
    | one => simp [S.one_mem]
    | mul x y _ _ hx hy =>
      rw [mul_inv_rev,map_mul,map_mul]
      exact ⟨S.mul_mem hx.1 hy.1,S.mul_mem hy.2 hx.2⟩
    | inv x _ hx => rw [inv_inv];exact hx.symm
  apply top_unique
  intro x hx
  clear hx
  induction x using MonoidAlgebra.induction_on with
  | hM g => exact (hm g).1
  | hadd x y hx hy => exact S.add_mem hx hy
  | hsmul k x hx => exact S.zsmul_mem hx k

theorem groupRing_generates (hd : 3 ≤ d) (a : I → G)
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    Subgroup.closure (Set.range (tagGen d (ringGen a))) = ⊤ :=
  tagGen_closure hd _ (ringGen_closure a ha)

end LinearTest.Levi.TagPart
