import LinearTest.StarVanishing
import Mathlib.GroupTheory.GroupAction.Basic

/-! # Free orbit batches in the finite pruning algorithm -/
noncomputable section
namespace LinearTest.Pruning.Corners
open Finset Repair
open scoped BigOperators Classical
variable {F V E : Type} {A : Type} [Group A]

def Inv (A : Type) [Group A] {X : Type} [MulAction A X] (S : Set X) :=
  ∀ a : A, ∀ x, a • x ∈ S ↔ x ∈ S

def orb (A : Type) [Group A] {X : Type} [MulAction A X] (x : X) : Set X :=
  {y | ∃ a : A, a • x = y}

theorem own {X : Type} [MulAction A X] (x : X) : x ∈ orb A x := ⟨1,one_smul A x⟩

theorem join_inv {X : Type} [MulAction A X] {B C : Set X}
    (hb : Inv A B) (hc : Inv A C) : Inv A (B ∪ C) :=
  fun a x => or_congr (hb a x) (hc a x)

theorem orb_inv {X : Type} [MulAction A X] (x : X) : Inv A (orb A x) := by
  intro a y
  constructor
  · rintro ⟨b,h⟩
    exact ⟨a⁻¹*b,by rw [mul_smul,h,inv_smul_smul]⟩
  · rintro ⟨b,rfl⟩
    exact ⟨a*b,mul_smul _ _ _⟩

variable [MulAction A F] [MulAction A V] [MulAction A E]
    (G : Corners F V E)

/-- The two endpoints have distinct types, the action preserves types,
and a vertex stabilizer is trivial. Panel matching, corner flipping and
initial erasures are equivariant. -/
structure Action (A : Type) [Group A] [MulAction A F] [MulAction A V] [MulAction A E] : Prop where
  base : ∀ (a : A) i, G.base (a • i) = a • G.base i
  edge : ∀ (a : A) i, G.edge (a • i) = a • G.edge i
  swap : ∀ (a : A) i, G.swap (a • i) = a • G.swap i
  flip : ∀ (a : A) i, G.flip (a • i) = a • G.flip i
  erased : ∀ (a : A) i, G.erased (a • i) ↔ G.erased i
  erased_swap : ∀ i, G.erased (G.swap i) ↔ G.erased i
  reverse : ∀ {i j}, G.edge i = G.edge j → G.edge (G.swap i) = G.edge (G.swap j)
  free : ∀ x : V, Function.Injective (fun a : A => a • x)
  types : ∀ (a : A) i, a • G.base i ≠ G.head i

def batch (A : Type) [Group A] [MulAction A E] (i : F) :=
  orb A (G.edge i) ∪ orb A (G.edge (G.swap i))

variable {G} (H : G.Action A) {B : Set V} {R : Set E}

include H

theorem Action.endpoints (a : A) (i : F) : G.head (a • i) = a • G.head i := by
  rw [head,H.swap,H.base,head]

theorem Action.reverse_mem {i j : F} (h : G.edge j ∈ orb A (G.edge i)) :
    G.edge (G.swap j) ∈ orb A (G.edge (G.swap i)) := by
  obtain ⟨a,ha⟩ := h
  rw [← H.edge] at ha
  exact ⟨a,by rw [← H.edge,← H.swap,H.reverse ha]⟩

theorem Action.batch_symm (i : F) : G.Symm (G.batch A i) := by
  have hi (j : F) (h : G.edge j ∈ G.batch A i) : G.edge (G.swap j) ∈ G.batch A i := by
    rcases h with h|h
    · exact Or.inr (H.reverse_mem h)
    · exact Or.inl (by simpa only [G.swap_sq i] using H.reverse_mem h)
  intro j
  exact ⟨fun h => by simpa only [G.swap_sq j] using hi (G.swap j) h,hi j⟩

theorem Action.single (i j k : F) (hj : G.edge j ∈ G.batch A i)
    (hk : G.edge k ∈ G.batch A i) (hb : G.base j = G.base k) : G.edge j = G.edge k := by
  have inj (z : F) (hj : G.edge j ∈ orb A (G.edge z)) (hk : G.edge k ∈ orb A (G.edge z)) :
      G.edge j = G.edge k := by
    obtain ⟨a,ha⟩ := hj
    obtain ⟨b,hb'⟩ := hk
    rw [← H.edge] at ha hb'
    have he := (G.edge_base ha).trans (hb.trans (G.edge_base hb').symm)
    rw [H.base,H.base] at he
    rw [← ha,← hb',H.free _ he]
  have dis (j k : F) (hj : G.edge j ∈ orb A (G.edge i))
      (hk : G.edge k ∈ orb A (G.edge (G.swap i))) (hb : G.base j = G.base k) : False := by
    obtain ⟨a,ha⟩ := hj
    obtain ⟨b,hb'⟩ := hk
    rw [← H.edge] at ha hb'
    have he := (G.edge_base ha).trans (hb.trans (G.edge_base hb').symm)
    rw [H.base,H.base] at he
    exact H.types (b⁻¹*a) i (by rw [mul_smul,he,inv_smul_smul];rfl)
  rcases hj with hj|hj <;> rcases hk with hk|hk
  · exact inj _ hj hk
  · exact (dis _ _ hj hk hb).elim
  · exact (dis _ _ hk hj hb.symm).elim
  · exact inj _ hj hk

theorem Action.missing (hB : Inv A B) (hR : Inv A R) (a : A) (i : F) :
    G.missing B R (a • i) ↔ G.missing B R i := by
  simp only [Corners.missing,H.base,H.edge,H.endpoints,hB a,hR a]

theorem Action.lost (hB : Inv A B) (hR : Inv A R) (a : A) (i : F) :
    G.lost B R (a • i) ↔ G.lost B R i := by
  simp only [Corners.lost,H.erased,H.flip,H.swap,H.missing hB hR]

theorem Action.lost_swap (hs : G.Symm R) (i : F) : G.lost B R (G.swap i) ↔ G.lost B R i := by
  have hm : G.missing B R (G.swap i) ↔ G.missing B R i := by
    unfold Corners.missing
    rw [hs i,head_swap,show G.base (G.swap i) = G.head i from rfl]
    tauto
  unfold Corners.lost
  rw [G.swap_sq i,H.erased_swap,hm]
  tauto

variable [Fintype F] {p : ℝ}

theorem Action.cap (hp : 0 < p)
    (hsize : ∀ i, G.rate {G.edge i} (G.base i) ≤ 1/p)
    (i : F) (x : V) (R : Set E) : G.rate (G.batch A i \ R) x ≤ 1/p := by
  by_cases h : ∃ j, G.edge j ∈ G.batch A i ∧ G.base j = x
  · obtain ⟨j,hj,rfl⟩ := h
    apply le_trans _ (hsize j)
    apply expect_le_expect
    intro k hk
    exact ind_mono fun h => H.single i k j h.1 hj (G.mem_star.mp hk)
  apply expect_le (G.star_pos x)
  intro j hj
  have hn : G.edge j ∉ G.batch A i \ R := fun ht => h ⟨j,ht.1,G.mem_star.mp hj⟩
  rw [ind,if_neg hn]
  positivity

theorem Action.vert_equiv (hB : Inv A B) (hR : Inv A R) (a : A) (x : V) :
    G.avg (a • x) (fun i => ind (G.missing B R i)) =
      G.avg x (fun i => ind (G.missing B R i)) := by
  symm
  apply expect_bij (fun i _ => a • i)
  · intro i hi
    rw [mem_star,H.base,G.mem_star.mp hi]
  · intro i _
    rw [H.missing hB hR]
  · exact fun _ _ _ _ h => MulAction.injective a h
  · intro i hi
    refine ⟨a⁻¹ • i,?_,smul_inv_smul _ _⟩
    rw [mem_star,H.base,G.mem_star.mp hi,inv_smul_smul]

theorem Action.edge_equiv (hB : Inv A B) (hR : Inv A R) (a : A) (x : E) :
    G.freq (a • x) (fun i => ind (G.lost B R i)) =
      G.freq x (fun i => ind (G.lost B R i)) := by
  symm
  apply expect_bij (fun i _ => a • i)
  · intro i hi
    rw [mem_cell,H.edge,G.mem_cell.mp hi]
  · intro i _
    rw [H.lost hB hR]
  · exact fun _ _ _ _ h => MulAction.injective a h
  · intro i hi
    refine ⟨a⁻¹ • i,?_,smul_inv_smul _ _⟩
    rw [mem_cell,H.edge,G.mem_cell.mp hi,inv_smul_smul]

theorem Action.edge_reverse (hs : G.Symm R) (i : F) :
    G.freq (G.edge (G.swap i)) (fun j => ind (G.lost B R j)) =
      G.freq (G.edge i) (fun j => ind (G.lost B R j)) := by
  symm
  apply expect_bij (fun j _ => G.swap j)
  · exact fun j hj => G.mem_cell.mpr (H.reverse (G.mem_cell.mp hj))
  · intro j _
    rw [H.lost_swap hs]
  · exact fun _ _ _ _ h => G.swap.injective h
  · intro j hj
    refine ⟨G.swap j,G.mem_cell.mpr ?_,G.swap_sq j⟩
    simpa only [G.swap_sq i] using H.reverse (G.mem_cell.mp hj)

end LinearTest.Pruning.Corners
