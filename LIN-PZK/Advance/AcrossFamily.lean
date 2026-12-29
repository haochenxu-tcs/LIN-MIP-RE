import Advance.AcrossPad

/-! Simultaneous extension over a finite, possibly growing, collection
of disjoint components. All old arrows and all old points are retained.
The loss estimate is independent of the number of components. -/
noncomputable section
namespace LinearTest.Path.Halo
open Equiv Filter ExpanderMass PanelRepair Finset
open scoped Classical Topology BigOperators

variable {C Z : Type} {X W V : C → Type}

def Separate (e : ∀ c, X c ↪ Z) : Prop :=
  ∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))

def missing (e : ∀ c, X c ↪ Z) : Set Z := {z | ∀ c, z ∉ Set.range (e c)}

abbrev Pieces (α : ∀ c, X c ↪ W c) := Σ c, Extra (α c)
abbrev Total (Z : Type) (α : ∀ c, X c ↪ W c) := Z ⊕ Pieces α

variable (e : ∀ c, X c ↪ Z) (α : ∀ c, X c ↪ W c) (γ : ∀ c, V c ↪ W c)

def branch (c : C) : Extra (α c) ↪ Pieces α :=
  ⟨fun w => ⟨c,w⟩,sigma_mk_injective (β:=fun j => Extra (α j)) (i:=c)⟩

def component (c : C) : W c ↪ Total Z α := place (e c) (α c) (branch α c)

def core (c : C) : V c ↪ Total Z α := (γ c).trans (component e α c)

theorem component_old (c : C) (x : X c) :
    component e α c (α c x) = Sum.inl (e c x) :=
  place_old _ _ _ x

theorem component_new (c : C) (w : Extra (α c)) :
    component e α c w.val = Sum.inr (⟨c,w⟩ : Pieces α) :=
  place_new _ _ _ w

theorem components_separate (h : Separate e) : Separate (component e α) := by
  intro i j hij
  apply place_disjoint (h i j hij)
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  exact hij (congrArg Sigma.fst he.symm)

theorem cores_separate (h : Separate e) : Separate (core e α γ) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx⟩ ⟨y,hy⟩
  exact Set.disjoint_left.mp (components_separate e α h i j hij)
    (show z ∈ Set.range (component e α i) from ⟨γ i x,hx⟩) ⟨γ j y,hy⟩

theorem add_points (z : Total Z α) (hz : z ∉ Set.range (base Z (Pieces α))) :
    ∃ c, z ∈ component e α c '' (Set.range (α c))ᶜ := by
  rcases z with z|⟨c,w⟩
  · exact (hz ⟨z,rfl⟩).elim
  · exact ⟨c,w.val,w.property,component_new e α c w⟩

theorem cover (z : Total Z α) : z ∈ base Z (Pieces α) '' missing e ∨
    ∃ c, z ∈ Set.range (component e α c) := by
  rcases z with z|⟨c,w⟩
  · by_cases he : ∀ c, z ∉ Set.range (e c)
    · exact Or.inl ⟨z,he,rfl⟩
    · push_neg at he
      obtain ⟨c,x,rfl⟩ := he
      exact Or.inr ⟨c,α c x,component_old e α c x⟩
  · exact Or.inr ⟨c,w.val,component_new e α c w⟩

variable [Fintype C] [Fintype Z] [Nonempty Z] [∀ c, Fintype (W c)] [∀ c, Nonempty (W c)]

omit [∀ c, Nonempty (W c)] in
theorem sum_bound {B : Type} [Fintype B] (e : ∀ c, W c ↪ B) (h : Separate e) :
    (∑ c, (Fintype.card (W c) : ℝ)) ≤ Fintype.card B := by
  let g : (Σ c, W c) → B := fun x => e x.1 x.2
  have hi : Function.Injective g := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    by_cases hij : i = j
    · subst j
      exact congrArg (Sigma.mk i) ((e i).injective he)
    · exact (Set.disjoint_left.mp (h i j hij) ⟨x,he⟩ ⟨y,rfl⟩).elim
  have hc := Fintype.card_le_of_injective g hi
  rw [Fintype.card_sigma] at hc
  exact_mod_cast hc

theorem budget {B : Type} [Fintype B] [Nonempty B] (e : ∀ c, W c ↪ B)
    (h : Separate e) {ε : ℝ} (hε : 0 ≤ ε) (s : ∀ c, Set (W c))
    (hs : ∀ c, density (s c) ≤ ε) (A : Set B) (ha : ∀ z ∈ A, ∃ c, z ∈ e c '' s c) :
    density A ≤ ε := by
  refine (union_bound A (fun c => e c '' s c) ha).trans ?_
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < Fintype.card B)
  rw [sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_bound e h) hε)
  rw [mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [image_mass]
  exact mul_le_mul_of_nonneg_right (hs c) (by positivity)

theorem added_small (h : Separate e) {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ c, density (Set.range (α c))ᶜ ≤ ε) :
    density (Set.range (base Z (Pieces α)))ᶜ ≤ ε :=
  budget (component e α) (components_separate e α h) hε _ ha _ (add_points e α)

theorem missing_small (h : Separate e) {ε : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ c, density (Set.range (γ c))ᶜ ≤ ε) :
    density (missing (core e α γ)) ≤ density (missing e) + ε := by
  let A := {z | ∃ c, z ∈ component e α c '' (Set.range (γ c))ᶜ}
  have ha : density A ≤ ε := budget (component e α) (components_separate e α h) hε
    _ hg _ (fun _ hz => hz)
  refine (density_union_bound ?_).trans (add_le_add (image_small (base Z (Pieces α)) _) ha)
  intro z hz
  rcases cover e α z with he|⟨c,x,hx⟩
  · exact Or.inl he
  · refine Or.inr ⟨c,x,?_,hx⟩
    rintro ⟨y,rfl⟩
    exact hz c ⟨y,hx⟩

end LinearTest.Path.Halo
