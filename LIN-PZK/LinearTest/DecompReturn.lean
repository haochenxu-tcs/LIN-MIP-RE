import LinearTest.DecompResult

/-! # Completing all partial label permutations by first return
The first positive return to the initial color follows the original cycle.
Reversing a cycle gives the inverse completion, including involutive labels.
No orientation choice among inverse names is required.
-/
noncomputable section
namespace LinearTest.Decomp
open ExpanderMass Finset Equiv
open scoped Classical

variable {X Y : Type} [Fintype X] (f : X → Y)

private theorem periodic (p : Perm X) (x : X) :
    ∃ n : ℕ, 0 < n ∧ f ((p^n) x) = f x :=
  ⟨orderOf p,orderOf_pos _,by rw [pow_orderOf_eq_one];rfl⟩

def waiting (p : Perm X) (x : X) := Nat.find (periodic f p x)
def step (p : Perm X) (x : X) := (p^(waiting f p x)) x

theorem wait_pos (p : Perm X) (x : X) : 0 < waiting f p x :=
  (Nat.find_spec (periodic f p x)).1

theorem step_color (p : Perm X) (x : X) : f (step f p x) = f x :=
  (Nat.find_spec (periodic f p x)).2

theorem step_min (p : Perm X) (x : X) {m : ℕ} (hm : 0 < m) (he : f ((p^m) x) = f x) :
    waiting f p x ≤ m :=
  Nat.find_min' (periodic f p x) ⟨hm,he⟩

theorem step_cancel (p : Perm X) (x : X) : step f p⁻¹ (step f p x) = x := by
  let y := step f p x
  let n := waiting f p x
  let m := waiting f p⁻¹ y
  have hm : 0 < m := wait_pos _ _ _
  have back : ((p⁻¹)^n) y = x := by
    change ((p⁻¹)^n) ((p^n) x) = x
    rw [inv_pow,Perm.inv_apply_self]
  have hn : m ≤ n := step_min f p⁻¹ y (wait_pos _ _ _) (by rw [back];exact (step_color f p x).symm)
  have he : m = n := by
    refine hn.antisymm ?_
    by_contra! hl
    have hs : (p^(n-m)) x = (p⁻¹ ^ m) y := by
      have hmul : p^(n-m) = (p⁻¹ ^ m) * p^n := by
        rw [inv_pow,eq_comm,inv_mul_eq_iff_eq_mul,← pow_add,Nat.add_sub_of_le hn]
      rw [hmul,Perm.mul_apply]
      rfl
    have he' : f ((p^(n-m)) x) = f x := by
      rw [hs]
      exact (step_color f p⁻¹ y).trans (step_color f p x)
    have hle : n ≤ n-m := step_min f p x (by omega) he'
    omega
  change ((p⁻¹)^m) y = x
  rwa [he]

def cycle (p : Perm X) : Perm X where
  toFun := step f p
  invFun := step f p⁻¹
  left_inv := step_cancel f p
  right_inv := by simpa only [inv_inv] using step_cancel f p⁻¹

theorem cycle_inv (p : Perm X) : cycle f p⁻¹ = (cycle f p)⁻¹ := by ext; rfl

theorem cycle_color (p : Perm X) (x : X) : f (cycle f p x) = f x :=
  step_color f p x

theorem cycle_preserves (p : Perm X) (x : X) (h : f (p x) = f x) :
    cycle f p x = p x := by
  have he := step_min f p x (m := 1) (by decide) (by rwa [pow_one])
  have hl := wait_pos f p x
  change (p ^ waiting f p x) x = p x
  rw [show waiting f p x = 1 by omega,pow_one]

theorem cycle_one : cycle f 1 = 1 := by ext x; exact cycle_preserves f 1 x rfl

variable (K : Finset (Set X))

def tag (x : X) := {y | y = x ∨ ∃ A ∈ K, x ∈ A ∧ y ∈ A}

omit [Fintype X] in
theorem tag_mem (x : X) : x ∈ tag K x := Or.inl rfl

omit [Fintype X] in
theorem tag_cell (hd : (↑K : Set (Set X)).PairwiseDisjoint id)
    {A : Set X} (ha : A ∈ K) {x : X} (hx : x ∈ A) : tag K x = A := by
  ext y
  constructor
  · rintro (rfl|⟨B,hB,hx',hy⟩)
    · exact hx
    have he : A = B := hd.elim ha hB (fun h => Set.disjoint_left.mp h hx hx')
    rwa [he]
  · intro hy
    exact Or.inr ⟨A,ha,hx,hy⟩

theorem stable (hd : (↑K : Set (Set X)).PairwiseDisjoint id)
    {A : Set X} (ha : A ∈ K) (p : Perm X) (x : X) :
    x ∈ A ↔ cycle (tag K) p x ∈ A := by
  have he := cycle_color (tag K) p x
  constructor
  · intro hx
    rw [← tag_cell K hd ha hx,← he]
    exact tag_mem _ _
  · intro hx
    rw [← tag_cell K hd ha hx,he]
    exact tag_mem _ _

theorem preserve (hd : (↑K : Set (Set X)).PairwiseDisjoint id)
    {A : Set X} (ha : A ∈ K) (p : Perm X) (x : X) (hx : x ∈ A) (hy : p x ∈ A) :
    cycle (tag K) p x = p x :=
  cycle_preserves _ _ _ ((tag_cell K hd ha hy).trans (tag_cell K hd ha hx).symm)

theorem fixed {x : X} (hx : x ∈ missing K) (p : Perm X) : cycle (tag K) p x = x := by
  have hh : cycle (tag K) p x ∈ tag K x := by
    rw [← cycle_color (tag K) p x]
    exact tag_mem _ _
  rcases hh with e|⟨A,hA,hx',_⟩
  · exact e
  · exact False.elim (hx _ hA hx')

end LinearTest.Decomp
