import Recovery.HonGroup
import LinearTest.DrawGround

/-! # The generators of the coefficient tag and the cyclic presentation

The finite alphabet of the first root can be chosen explicitly from
the chart generators. First generate the coefficient groups, then the
whole matrix coefficient ring, then every elementary root.
-/
noncomputable section
namespace LinearTest.Hon
open Draw Test Words BitGame SemidirectProduct ChartsRecovery
open Levi.TagPart Matrix
open scoped Classical Matrix

abbrev Controls (r : ℕ) := Ground r ⊕ ↥(Set.range choose)
abbrev ChartGroup (r : ℕ) := Chart.Block 3 r × Gamma

variable {r : ℕ}
def motion : Controls r → ChartGroup r :=
  Sum.elim (fun g => (ground r g,1)) (fun a => (1,a.val))

namespace Generate

theorem controls (r : ℕ) :
    Subgroup.closure (Set.range (motion : Controls r → ChartGroup r)) = ⊤ := by
  let S := Subgroup.closure (Set.range (motion : Controls r → ChartGroup r))
  have h₁ : Subgroup.closure (Set.range (ground r)) ≤
      S.comap (MonoidHom.inl (Chart.Block 3 r) Gamma) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨g,rfl⟩
    exact Subgroup.subset_closure ⟨.inl g,rfl⟩
  have h₂ : Subgroup.closure (Set.range choose) ≤
      S.comap (MonoidHom.inr (Chart.Block 3 r) Gamma) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,rfl⟩
    exact Subgroup.subset_closure ⟨.inr ⟨choose a,Set.mem_range_self _⟩,rfl⟩
  rw [ground,Levi.chartThree] at h₁
  rw [choose_generates] at h₂
  apply top_unique
  rintro ⟨g,a⟩ _
  have hg : (g,(1 : Gamma)) ∈ S := h₁ (Subgroup.mem_top _)
  have ha : ((1 : Chart.Block 3 r),a) ∈ S := h₂ (Subgroup.mem_top _)
  simpa using S.mul_mem hg ha

section Ring
variable {G I : Type} [Group G]

def ringGen (p : ℕ) (a : I → G) : I ⊕ I → MonoidAlgebra (ZMod p) G
  | .inl i => MonoidAlgebra.of (ZMod p) G (a i)
  | .inr i => MonoidAlgebra.of (ZMod p) G (a i)⁻¹

theorem ringGen_closure (p : ℕ) [NeZero p] (a : I → G)
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    Subring.closure (Set.range (ringGen p a)) = ⊤ := by
  let S := Subring.closure (Set.range (ringGen p a))
  let m := MonoidAlgebra.of (ZMod p) G
  have hm (g : G) : m g ∈ S ∧ m g⁻¹ ∈ S := by
    have hg : g ∈ Subgroup.closure (Set.range a) := by rw [ha];exact Subgroup.mem_top _
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact ⟨Subring.subset_closure ⟨.inl i,rfl⟩,Subring.subset_closure ⟨.inr i,rfl⟩⟩
    | one => simp [S.one_mem]
    | mul x y _ _ hx hy =>
      rw [_root_.mul_inv_rev,map_mul,map_mul]
      exact ⟨S.mul_mem hx.1 hy.1,S.mul_mem hy.2 hx.2⟩
    | inv x _ hx => rw [inv_inv];exact hx.symm
  apply top_unique
  intro x hx
  clear hx
  induction x using MonoidAlgebra.induction_on with
  | hM g => exact (hm g).1
  | hadd x y hx hy => exact S.add_mem hx hy
  | hsmul k x hx =>
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, (m : ZMod p) = k := ⟨k.val,ZMod.natCast_zmod_val k⟩
    rw [Nat.cast_smul_eq_nsmul]
    exact S.nsmul_mem hx m

end Ring

abbrev OneTag (r : ℕ) := Tag.J (MonoidAlgebra (ZMod 2) (ChartGroup r)) Three
abbrev T (r : ℕ) (J : Type) := J → OneTag r
abbrev TagKey (r : ℕ) (J : Type) := J × Key (Controls r)

def tagLetter (r : ℕ) : Key (Controls r) → OneTag r := tagGen 3 (ringGen 2 motion)

theorem tag_generates (r : ℕ) : Subgroup.closure (Set.range (tagLetter r)) = ⊤ :=
  tagGen_closure (by decide) _ (ringGen_closure _ _ (controls r))

def alphabet (r : ℕ) (J : Type) : TagKey r J → T r J :=
  fun z => Pi.mulSingle z.1 (tagLetter r z.2)

theorem all_tags (r : ℕ) (J : Type) [Fintype J] :
    Subgroup.closure (Set.range (alphabet r J)) = ⊤ := by
  let S := Subgroup.closure (Set.range (alphabet r J))
  have one (j : J) (x : OneTag r) : Pi.mulSingle j x ∈ S := by
    have hx : x ∈ Subgroup.closure (Set.range (tagLetter r)) := by
      rw [tag_generates]
      exact Subgroup.mem_top _
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      exact Subgroup.subset_closure ⟨(j,a),rfl⟩
    | one => simpa using S.one_mem
    | mul x y _ _ hx hy =>
      have he : (Pi.mulSingle j (x*y) : T r J) = (Pi.mulSingle j x : T r J) * (Pi.mulSingle j y : T r J) := by
        funext k
        by_cases h : k = j <;> simp [Pi.mulSingle_apply,h]
      rw [he]
      exact S.mul_mem hx hy
    | inv x _ hx =>
      have he : (Pi.mulSingle j (x⁻¹) : T r J) = (Pi.mulSingle j x : T r J)⁻¹ := by
        funext k
        by_cases h : k = j <;> simp [Pi.mulSingle_apply,h]
      rw [he]
      exact S.inv_mem hx
  apply top_unique
  intro x _
  have hu (s : Finset J) : (fun j => if j ∈ s then x j else 1) ∈ S := by
    induction s using Finset.induction_on with
    | empty => simpa using S.one_mem
    | @insert a s ha ih =>
      have he : (fun j => if j ∈ insert a s then x j else 1) =
          Pi.mulSingle a (x a) * (fun j => if j ∈ s then x j else 1) := by
        funext j
        by_cases h : j = a
        · subst j; simp [ha]
        · simp [Pi.mulSingle_apply,h]
      rw [he]
      exact S.mul_mem (one a _) ih
  simpa using hu Finset.univ

end Generate
end LinearTest.Hon
