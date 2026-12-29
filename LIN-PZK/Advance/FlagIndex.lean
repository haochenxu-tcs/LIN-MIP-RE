import Recovery.GeoEmbedded
import LinearTest.BitDecode

/-! Encoding retained flags as coordinates of the actual bit decoder.
Every retained triangle has exactly six flags. Keeping all six avoids
choosing a non-equivariant base point for a triangle. -/
noncomputable section
namespace LinearTest.Repair.Cover
open Finset BitGame Character Equiv
open scoped BigOperators Classical Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 410000

variable {p M : ℕ} [Fact p.Prime] {δ η : ℝ} {A : Source p} (D : Cover A M δ η) (q : ℕ)

abbrev count := Fintype.card (D.Positions q)

def enum : Fin (D.count q) ≃ D.Positions q := (Fintype.equivFin _).symm

def event (x : Fin (D.count q)) : A.F := (D.S.keep q).flag (D.enum q x)

theorem event_inj : Function.Injective (D.event q) :=
  (D.S.keep q).flag.injective.comp (D.enum q).injective

def triAt (x : Fin (D.count q)) : D.Triangles q :=
  ⟨(D.enum q x).1, (D.chosen q (D.enum q x).1).G.tri (D.enum q x).2⟩

theorem event_fiber (x : Fin (D.count q)) : D.event q x ∈ D.fiber q (D.triAt q x) :=
  mem_image.mpr ⟨(D.enum q x).2,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

theorem event_range {z : A.F} (t : D.Triangles q) (h : z ∈ D.fiber q t) :
    ∃ i, D.event q i = z := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp h
  exact ⟨(D.enum q).symm ⟨t.1,k⟩,by rw [event,Equiv.apply_symm_apply]⟩

theorem tri_sum (f : D.Triangles q → ℝ) :
    (∑ x, f (D.triAt q x)) = 6 * ∑ t, f t := by
  let g : D.Positions q → ℝ := fun j => f ⟨j.1,(D.chosen q j.1).G.tri j.2⟩
  change (∑ x, g (D.enum q x)) = _
  rw [(D.enum q).sum_comp g,Fintype.sum_sigma,Fintype.sum_sigma,mul_sum]
  exact sum_congr rfl fun i _ =>
    (D.chosen q i).G.triangle_sum (D.chosen q i).six (fun t => f ⟨i,t⟩)

theorem tri_avg (f : D.Triangles q → ℝ) :
    (𝔼 x, f (D.triAt q x)) = 𝔼 t, f t := by
  have hh : (Fintype.card (Fin (D.count q)) : ℝ) = 6 * Fintype.card (D.Triangles q) := by
    simpa using D.tri_sum q (fun _ => 1)
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,D.tri_sum q,hh,
    mul_div_mul_left _ _ (by norm_num : (6:ℝ) ≠ 0)]

def encode : D.Word q →ₗ[ZMod p] (Fin (D.count q) → ZMod p) where
  toFun f x := f (D.triAt q x).1 (D.triAt q x).2
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def flagCode := (D.code q).map (D.encode q)

theorem ham_avg {n : ℕ} {Y : Type} (f g : Fin n → Y) :
    (Character.ham f g : ℝ) / n = 𝔼 i, ind (f i ≠ g i) := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  apply congrArg (fun x : ℝ => x/n)
  unfold Character.ham
  refine (Finset.natCast_card_filter _ _).trans (sum_congr rfl (fun i _ => ?_))
  by_cases hi : f i = g i <;> simp [ind,hi]

theorem encoded_weight (f : D.Word q) :
    (Character.ham (D.encode q f) 0 : ℝ) / D.count q = D.relativeWeight q f := by
  rw [ham_avg]
  exact D.tri_avg q (fun t => ind (f t.1 t.2 ≠ 0))

theorem encoded_error (X : A.Input) (f : D.Word q) :
    (Character.ham (A.value X ∘ D.event q) (D.encode q f) : ℝ) / D.count q =
      D.relativeError q X f := by
  rw [ham_avg,Fintype.expect_eq_sum_div_card,relativeError,Fintype.expect_eq_sum_div_card,
    Fintype.card_congr (D.enum q)]
  exact congrArg (· / (Fintype.card (D.Positions q) : ℝ))
    ((D.enum q).sum_comp (fun j => ind (A.value X ((D.S.keep q).flag j) ≠
      f j.1 ((D.chosen q j.1).G.tri j.2))))

theorem flag_min {c : ℝ} (hc : ∀ f, f ∈ D.code q → f ≠ 0 → c ≤ D.relativeWeight q f) :
    Minimum (D.flagCode q) ⌈c * D.count q⌉₊ := by
  rintro _ ⟨f,hf,rfl⟩ hn
  have h : f ≠ 0 := fun e => hn (by rw [e,map_zero])
  have ht := hc f hf h
  rw [← D.encoded_weight q] at ht
  have hn' : 0 < D.count q := by
    by_contra! h0
    exact hn (funext fun i => False.elim ((Nat.not_lt.mpr h0) (Nat.zero_le i.val |>.trans_lt i.isLt)))
  exact Nat.ceil_le.mpr ((le_div_iff₀ (by positivity : (0:ℝ) < D.count q)).mp ht)

end LinearTest.Repair.Cover
