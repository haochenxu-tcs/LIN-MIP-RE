import LinearTest.ChartClose

/-! # An actual finite abelian marking from separated centralizer labels -/
noncomputable section
namespace LinearTest.ChartsRecovery
open Filter Equiv Hamming Finset
open scoped Topology Classical

variable {r : ℕ}

theorem abelian {H : Type} [Group H] [Fintype H] (a : Fin r → H)
    (ha : ∀ j k, a j * a k = a k * a j) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A)
      (ρ : (Fin r → ℤ) →+ A) (e : A → H),
      Function.Surjective ρ ∧ (∀ j, e (ρ (axis j)) = a j) ∧
      (∀ x y, e (x+y) = e x * e y) ∧ Function.Injective e := by
  let B := Subgroup.closure (Set.range a)
  have hc : ∀ x ∈ Set.range a, ∀ y ∈ Set.range a, x*y = y*x := by
    rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩
    exact ha _ _
  letI : CommGroup B := Subgroup.closureCommGroupOfComm hc
  let b (j : Fin r) : Additive B :=
    Additive.ofMul ⟨a j, Subgroup.subset_closure (Set.mem_range_self j)⟩
  let ρ : (Fin r → ℤ) →+ Additive B := {
    toFun := fun z => ∑ j, z j • b j
    map_zero' := by simp
    map_add' := by intros; simp [add_smul,sum_add_distrib] }
  have hit (j : Fin r) : ρ (axis j) = b j := by
    change ∑ k, axis j k • b k = _
    simp [axis,Pi.single_apply,ite_smul]
  refine ⟨Additive B,inferInstance,Fintype.ofFinite _,ρ,fun x => x.toMul.val,?_,
    fun j => by rw [hit]; rfl,fun _ _ => rfl,fun x y h => congrArg Additive.ofMul (Subtype.ext h)⟩
  let D : Subgroup H := {
    carrier := Set.range fun z => (ρ z).toMul.val
    one_mem' := ⟨0, by dsimp only; rw [map_zero]; rfl⟩
    mul_mem' := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨x+y,by dsimp only; rw [map_add]; rfl⟩
    inv_mem' := by
      rintro _ ⟨x,rfl⟩
      exact ⟨-x,by dsimp only; rw [map_neg]; rfl⟩ }
  have hd : B ≤ D := by
    apply (Subgroup.closure_le D).mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨axis j, by dsimp only; rw [hit]; rfl⟩
  intro x
  obtain ⟨z,hz⟩ := hd x.toMul.property
  exact ⟨z,congrArg Additive.ofMul (Subtype.ext hz)⟩

variable {X H : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Group (H i)] {l : Filter ℕ}
    (u : ∀ i, H i → Perm (X i)) (Z : (Fin r → ℤ) → ∀ i, Perm (X i))
    {η t : ℕ → ℝ}

theorem commute_labels (hZ : Approx l Z)
    (hη : Tendsto η l (𝓝 0)) (ht : Tendsto t l (𝓝 1))
    (hm : ∀ i a b, d (u i (a*b)) (u i a * u i b) ≤ η i)
    (hs : ∀ i a b, a ≠ b → t i ≤ d (u i a) (u i b))
    (a : Fin r → ∀ i, H i) (ha : ∀ j, Close l (fun i => u i (a j i)) (Z (axis j))) :
    ∃ b : ∀ i, Fin r → H i, (∀ i j k, b i j * b i k = b i k * b i j) ∧
      ∀ j, Close l (fun i => u i (b i j)) (Z (axis j)) := by
  have hc (j k : Fin r) : Close l (fun i => u i (a j i * a k i)) (Z (axis j + axis k)) :=
    (close_bound (a := fun i => u i (a j i * a k i))
      (b := fun i => u i (a j i) * u i (a k i)) hη (fun i => hm i _ _)).trans
      (((ha j).mul (ha k)).trans (hZ _ _).symm)
  have he : ∀ᶠ i in l, ∀ j k, a j i * a k i = a k i * a j i := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    have hj := hc j k
    rw [add_comm] at hj
    exact (hj.trans (hc k j).symm).mono ht fun i => hs i _ _
  let P i := ∀ j k, a j i * a k i = a k i * a j i
  refine ⟨fun i j => if P i then a j i else 1,?_,?_⟩
  · intro i j k
    by_cases hi : P i
    · simpa only [if_pos hi] using hi j k
    · simp [hi]
  intro j
  refine (Close.eventual ?_).trans (ha j)
  filter_upwards [he] with i hi
  exact congrArg (u i) (if_pos hi)

end LinearTest.ChartsRecovery
