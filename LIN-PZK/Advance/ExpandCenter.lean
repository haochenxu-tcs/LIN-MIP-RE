import Advance.ExpandAll
import LinearTest.ChartCentralizer

/-! # Recovering central involutions as elements of the entire characteristic
elementary abelian subgroup of the separated finite label group.

Centrality and squaring to one are needed only in the *limiting action*,
not as extra identities in the Kazhdan cover. -/
noncomputable section
namespace LinearTest.Expand
open Filter Hamming ExpanderMass Decomp Equiv Finset ChartsRecovery
open scoped Classical Topology BigOperators

def twoCenter (H : Type) [Group H] : Subgroup H where
  carrier := {x | x*x = 1 ∧ ∀ y, x*y = y*x}
  one_mem' := ⟨one_mul _,fun _ => by rw [one_mul,mul_one]⟩
  mul_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    constructor
    · rw [mul_assoc,← mul_assoc y x y,hy' x,mul_assoc x y y,hy,mul_one,hx]
    · intro z
      rw [mul_assoc,hy' z,← mul_assoc,hx' z,mul_assoc]
  inv_mem' := by
    rintro x ⟨hx,hx'⟩
    rw [inv_eq_of_mul_eq_one_right hx]
    exact ⟨hx,hx'⟩

instance twoComm (H : Type) [Group H] : CommGroup (twoCenter H) :=
  { (inferInstance : Group (twoCenter H)) with
    mul_comm := fun x y => Subtype.ext (x.property.2 y.val) }

theorem twoSquare {H : Type} [Group H] (a : twoCenter H) : a*a = 1 :=
  Subtype.ext a.property.1

theorem twoCharacteristic {H K : Type} [Group H] [Group K] (e : H ≃* K) (x : H) :
    e x ∈ twoCenter K ↔ x ∈ twoCenter H := by
  change e x * e x = 1 ∧ (∀ y, e x * y = y * e x) ↔
    x*x = 1 ∧ (∀ y, x*y = y*x)
  rw [← map_mul,e.map_eq_one_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h y
    apply e.injective
    rw [map_mul,map_mul,h]
  · intro h y
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [← map_mul,h, map_mul]

variable {Γ I J : Type} [Group Γ] [Fintype I]
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    (a : I → Γ) (σ : ∀ i, Γ → Perm (X i))

/-- One abelian group and one approximate free action at every stage. -/
structure Marks (J I Y : Type) [Fintype I] [Fintype Y] (s : I → Perm Y) (δ : ℝ) where
  A : Type
  comm : CommGroup A
  fin : Fintype A
  square : ∀ x : A, x*x = 1
  z : J → A
  V : A → Perm Y
  unit : V 1 = 1
  mul : ∀ x y, d (V (x*y)) (V x * V y) ≤ δ
  defect : ∀ x, Hamming.defect s (V x) ≤ δ
  sep : ∀ x y, x ≠ y → 1-δ ≤ d (V x) (V y)

attribute [instance] Marks.comm Marks.fin

section
variable {H : ℕ → Type} [∀ i, Group (H i)] [∀ i, Fintype (H i)]
    (u : ∀ i, H i → Perm (X i))
    {η t ε : ℕ → ℝ} (hη : Tendsto η l (𝓝 0)) (ht : Tendsto t l (𝓝 1))
    (hε : Tendsto ε l (𝓝 0))
    (h₁ : ∀ i, u i 1 = 1)
    (hm : ∀ i x y, d (u i (x*y)) (u i x * u i y) ≤ η i)
    (hd : ∀ i x, defect (σ i ∘ a) (u i x) ≤ ε i)
    (hs : ∀ i x y, x ≠ y → t i ≤ d (u i x) (u i y))

include hη ht hε h₁ hm hd hs in
theorem round_central (ha : Subgroup.closure (Set.range a) = ⊤)
    (hσ : Model σ l) (g : Γ)
    (hg : Close l (fun i => σ i g * σ i g) (fun _ => 1))
    (x : ∀ i, H i) (hx : Close l (fun i => u i (x i)) (fun i => σ i g)) :
    ∃ z : ∀ i, twoCenter (H i), Close l (fun i => u i (z i).val) (fun i => σ i g) := by
  have hmul (x y : ∀ i, H i) : Close l (fun i => u i (x i * y i))
      (fun i => u i (x i) * u i (y i)) := close_bound hη (fun i => hm i _ _)
  have hsquare : ∀ᶠ i in l, x i * x i = 1 := by
    have hh := (hmul x x).trans ((hx.mul hx).trans hg)
    exact hh.mono ht (fun i hi => by simpa only [h₁] using hs i _ _ hi)
  have hcomm (y : ∀ i, H i) : ∀ᶠ i in l, x i * y i = y i * x i := by
    have hc : Tendsto (fun i => defect (σ i ∘ a) (u i (y i))) l (𝓝 0) :=
      squeeze_zero (fun _ => defect_nonneg _ _) (fun i => hd i _) hε
    have hcy := (from_generators a ha hσ hc g).change hx.symm
    have hyx := (hmul y x).trans ((show Close l _ _ from hcy).trans (hmul x y).symm)
    exact hyx.symm.mono ht (fun i => hs i _ _)
  have hall : ∀ᶠ i in l, ∀ y, x i * y = y * x i := by
    have choose (i : ℕ) : ∃ y, x i * y = y * x i → ∀ v, x i * v = v * x i := by
      by_cases he : ∀ v, x i * v = v * x i
      · exact ⟨1,fun _ => he⟩
      push_neg at he
      obtain ⟨v,hv⟩ := he
      exact ⟨v,fun h => (hv h).elim⟩
    choose y hy using choose
    exact (hcomm y).mono hy
  have hmem : ∀ᶠ i in l, x i ∈ twoCenter (H i) :=
    (hsquare.and hall).mono (fun _ h => h)
  let z : ∀ i, twoCenter (H i) := fun i =>
    if h : x i ∈ twoCenter (H i) then ⟨x i,h⟩ else 1
  refine ⟨z,(Close.eventual ?_).trans hx⟩
  filter_upwards [hmem] with i hi
  simp only [z,dif_pos hi]

end

set_option maxHeartbeats 700000 in
theorem center_marks [Countable Γ] [∀ i, Nonempty (X i)]
    (hT : RelativeT.Property Γ ⊤) (ha : Subgroup.closure (Set.range a) = ⊤)
    (hσ : Model σ l) {h : ℝ} (hh : 0 < h) (he : ∀ᶠ i in l, Expands (σ i ∘ a) h)
    (Z : J → Γ)
    (hsq : ∀ j, Close l (fun i => σ i (Z j) * σ i (Z j)) (fun _ => 1))
    (hcomm : ∀ j k, Centralizes l (fun i => σ i (Z j)) (fun i => σ i (a k))) :
    ∃ (δ : ℕ → ℝ) (M : ∀ i, Marks J I (X i) (σ i ∘ a) (δ i)),
      (∀ i, 0 ≤ δ i) ∧ Tendsto δ l (𝓝 0) ∧
      ∀ j, Close l (fun i => (M i).V ((M i).z j)) (fun i => σ i (Z j)) := by
  obtain ⟨c,_,H⟩ := Smooth.labels a hT ha
  obtain ⟨K,G,F,u,ε,hε,hu,hm,hd,hs,hr⟩ := H σ hσ hh he
  let η := fun i => 2*ε i/h + (2*(2*c)+1)*ε i
  have hη : Tendsto η l (𝓝 0) := by
    simpa only [mul_zero,zero_div,add_zero] using
      (((hε.const_mul 2).div_const h).add (hε.const_mul (2*(2*c)+1)))
  have ht : Tendsto (fun i => 1 - 2*ε i/h) l (𝓝 (1:ℝ)) := by
    simpa only [mul_zero,zero_div,sub_zero] using
      (((hε.const_mul 2).div_const h).const_sub (1:ℝ))
  have hz (j : J) : ∃ z : ∀ i, twoCenter (K i),
      Close l (fun i => u i (z i).val) (fun i => σ i (Z j)) := by
    obtain ⟨x,hx⟩ := hr _ (defect_tends a σ (hcomm j))
    exact round_central a σ u hη ht hε hu hm hd hs ha hσ (Z j) (hsq j) x hx
  choose z hz using hz
  let δ := fun i => |η i| + |ε i| + |2*ε i/h|
  have hδ : Tendsto δ l (𝓝 0) := by
    simpa only [mul_zero,zero_div,abs_zero,add_zero] using
      (hη.abs.add hε.abs).add ((hε.const_mul 2).div_const h).abs
  let M : ∀ i, Marks J I (X i) (σ i ∘ a) (δ i) := fun i => {
    A := twoCenter (K i)
    comm := twoComm _
    fin := inferInstance
    square := twoSquare
    z := fun j => z j i
    V := fun x => u i x.val
    unit := hu i
    mul := fun x y => (hm i x.val y.val).trans
      (((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))).trans
        (le_add_of_nonneg_right (abs_nonneg _)))
    defect := fun x => (hd i x.val).trans
      (((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))).trans
        (le_add_of_nonneg_right (abs_nonneg _)))
    sep := fun x y hxy => (sub_le_sub_left
      ((le_abs_self _).trans (le_add_of_nonneg_left (by positivity))) _).trans
        (hs i x.val y.val (fun he => hxy (Subtype.ext he))) }
  exact ⟨δ,M,fun _ => by unfold δ; positivity,hδ,hz⟩

end LinearTest.Expand
