import Advance.ControlCenter

/-! Combine all finite packet requirements without changing the
sampler syntax or modifying the set of true inner relations. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 220000
namespace LinearTest.Hon.Generate.Center
open Test Words BitGame Draw ChartsRecovery Atom
open scoped Classical Matrix
variable {r : ℕ} {J D G : Type} [Fintype J] [Group G]

def tests (σ : J → Shape r) (F : Finset (Lattice r)) : ChartList r :=
  (nativeList r ∪ commuteList r) ∪ (offsetList F ∪ Finset.univ.biUnion
    (fun j => guardList (σ j) ∪ basisList (σ j)))

def install (σ : J → Shape r) (F : Finset (Lattice r)) (P : Relators r J D) : Relators r J D :=
  {P with chart := tests σ F ∪ P.chart}

theorem installed (σ : J → Shape r) (F : Finset (Lattice r)) (P : Relators r J D) :
    tests σ F ⊆ (install σ F P).chart := Finset.subset_union_left

theorem retained (σ : J → Shape r) (F : Finset (Lattice r)) (P : Relators r J D) :
    P.chart ⊆ (install σ F P).chart := Finset.subset_union_right

structure Certified (σ : J → Shape r) (F : Finset (Lattice r)) (u : Controls r → G) : Prop where
  nativeT : RelativeT.Property (nativeImage u) ⊤
  guardT : ∀ j, RelativeT.Property (guardImage u (σ j)) ⊤
  zero : shifts (letter u) 0 = 1
  add : ∀ x y, shifts (letter u) (x+y) = shifts (letter u) x * shifts (letter u) y
  axis_eq : ∀ i, shifts (letter u) (axis i) = letter u i
  central : ∀ z w, Commute (shifts (letter u) z) (word (orient u) w)
  subgroup : ∀ z, shifts (letter u) z ∈ nativeImage u
  kernel : ∀ j z, z ᵥ* (σ j).v = 0 → shifts (letter u) z ∈ guardImage u (σ j)
  offsets : ∀ z ∈ F, word (orient u) (move z) = shifts (letter u) z

theorem certify {σ : J → Shape r} {F : Finset (Lattice r)} {u : Controls r → G}
    (h : Satisfies u (tests σ F)) : Certified σ F u := by
  have hn : Satisfies u (nativeList r) :=
    h.mono (fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hc : Satisfies u (commuteList r) :=
    h.mono (fun _ hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have hf : Satisfies u (offsetList F) :=
    h.mono (fun _ hx => Finset.mem_union_right _ (Finset.mem_union_left _ hx))
  have hg (j : J) : Satisfies u (guardList (σ j) ∪ basisList (σ j)) :=
    h.mono (fun _ hx => Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩)))
  exact ⟨native_property u hn,fun j => guard_property u (σ j)
      ((hg j).mono Finset.subset_union_left),shifts_zero _,shifts_add _ (letter_pair hc),
    shifts_axis _,shifts_central hc,shifts_native u,
    fun j => shifts_guard hc (σ j) ((hg j).mono Finset.subset_union_right),
    fun _ hz => offset_eval hf hz⟩

end LinearTest.Hon.Generate.Center
