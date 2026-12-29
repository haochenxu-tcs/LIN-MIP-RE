import LinearTest.RepairUnion

/-! # From explicit mixed-star coordinates to chamber incidence measure

The assumptions on a site concern only coordinates. In particular
no distributional hypothesis is needed to define its chart.
-/
noncomputable section
namespace LinearTest.Repair.Flags
open Finset Star
open scoped BigOperators Classical
variable {F V E T : Type} [Fintype F]
variable (G : Flags F V E T) (v : V) (p : ℕ) [Fact p.Prime]
  (U : Type) [AddCommGroup U] [Module (ZMod p) U] [Fintype U]

structure Site where
  θ : F → W U p
  flip : ∀ i ∈ G.star v, θ (G.flip i) = θ i
  unique : ∀ i ∈ G.star v, ∀ j ∈ G.star v, G.tri i = G.tri j → θ i = θ j
  inj : ∀ i ∈ G.star v, ∀ j ∈ G.star v, θ i = θ j → G.side i = G.side j → i = j
  rows : ∀ i ∈ G.star v, ∀ j ∈ G.star v, G.side i = 1 → G.side j = 1 →
    (G.edge i = G.edge j ↔ rkey p U (θ i) = rkey p U (θ j))
  lines : ∀ i ∈ G.star v, ∀ j ∈ G.star v, G.side i ≠ 1 → G.side j ≠ 1 →
    (G.edge i = G.edge j ↔ lkey p U (θ i) = lkey p U (θ j))

def plus := (G.star v).filter (fun i => G.side i = 1)
def minus := (G.star v).filter (fun i => G.side i ≠ 1)

variable {G v p U}

theorem flip_minus {i : F} (h : i ∈ G.plus v) : G.flip i ∈ G.minus v := by
  obtain ⟨hi,hs⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨by simpa only [mem_star,G.base_flip] using hi,?_⟩
  rw [G.side_flip,hs]
  norm_num

theorem flip_plus {i : F} (h : i ∈ G.minus v) : G.flip i ∈ G.plus v := by
  obtain ⟨hi,hs⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨by simpa only [mem_star,G.base_flip] using hi,?_⟩
  rw [G.side_flip,(sq_eq_one_iff.mp (G.side_sq i)).resolve_left hs,neg_neg]

theorem sum_signed (G : Flags F V E T) (v : V) (f : F → ℝ) :
    (∑ i ∈ G.star v, f i) = ∑ i ∈ G.plus v, (f i + f (G.flip i)) := by
  have h : (∑ i ∈ G.plus v, f (G.flip i)) = ∑ i ∈ G.minus v, f i := by
    refine sum_bij (fun i _ => G.flip i) (fun i hi => flip_minus hi)
      (fun _ _ _ _ h => G.flip.injective h) ?_ (fun _ _ => rfl)
    exact fun i hi => ⟨G.flip i,flip_plus hi,G.flip_flip i⟩
  rw [sum_add_distrib,h]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

namespace Site
variable (S : G.Site v p U)

def mask (x : W U p) : ℝ := ind (x ∈ (G.plus v).image S.θ)

omit [Fintype U] in
theorem mask_mem (x : W U p) : S.mask x = 0 ∨ S.mask x = 1 := by
  unfold mask ind
  split <;> simp

omit [Fintype U] in
theorem mask_active {x : W U p} : S.mask x ≠ 0 ↔ ∃ i ∈ G.star v, S.θ i = x := by
  constructor
  · intro h
    have hmem : x ∈ (G.plus v).image S.θ := by
      by_contra hh
      exact h (by simp [mask,ind,hh])
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
    exact ⟨i,(mem_filter.mp hi).1,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    have hmem : S.θ i ∈ (G.plus v).image S.θ := by
      by_cases hs : G.side i = 1
      · exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hs⟩,rfl⟩
      · exact mem_image.mpr ⟨G.flip i,flip_plus (mem_filter.mpr ⟨hi,hs⟩),S.flip i hi⟩
    simp [mask,ind,hmem]

theorem mask_sum (f : W U p → ℝ) :
    (∑ x, S.mask x * f x) = ∑ i ∈ G.plus v, f (S.θ i) := by
  have hin : Set.InjOn S.θ (G.plus v) := by
    intro i hi j hj he
    obtain ⟨h,hs⟩ := mem_filter.mp hi
    obtain ⟨h',hs'⟩ := mem_filter.mp hj
    exact S.inj i h j h' he (hs.trans hs'.symm)
  rw [← sum_image hin]
  simp only [mask,ind,ite_mul,one_mul,zero_mul]
  rw [← sum_filter]
  congr 1;ext x;simp

theorem pair_sum (f g : W U p → ℝ) :
    (∑ i ∈ G.star v, if G.side i = 1 then f (S.θ i) else g (S.θ i)) =
    ∑ x, S.mask x * (f x + g x) := by
  rw [G.sum_signed,S.mask_sum (fun x => f x + g x)]
  apply sum_congr rfl
  intro i hi
  obtain ⟨h,hs⟩ := mem_filter.mp hi
  rw [if_pos hs,if_neg (mem_filter.mp (flip_minus hi)).2,S.flip _ h]

theorem card_star : ((G.star v).card:ℝ) = 2 * ∑ x, S.mask x := by
  have h := S.pair_sum (fun _ => 1) (fun _ => 1)
  simp only [ite_self,sum_const,nsmul_eq_mul,mul_one,mul_add,sum_add_distrib] at h
  linarith only [h]

theorem mass (f g : W U p → ℝ) :
    (𝔼 x, S.mask x) * G.avg v (fun i => if G.side i = 1 then f (S.θ i) else g (S.θ i)) =
      (𝔼 x, S.mask x * (f x + g x)) / 2 := by
  have h : 0 < ((G.star v).card : ℝ) := by exact_mod_cast (G.star_pos v).card_pos
  have hm : 0 < ∑ x, S.mask x := by linarith only [h,S.card_star]
  have hW : 0 < (Fintype.card (W U p):ℝ) := by positivity
  unfold avg
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,expect_eq_sum_div_card,
    card_univ,S.card_star,S.pair_sum]
  generalize h1 : (∑ x, S.mask x) = a at hm ⊢
  generalize h2 : (Fintype.card (W U p):ℝ) = b at hW ⊢
  field_simp; ring

def chart : G.Chart v p U :=
  ⟨S.θ,S.mask,S.mask_mem,S.flip,S.unique,S.rows,S.lines,S.mass⟩

end Site
end LinearTest.Repair.Flags
