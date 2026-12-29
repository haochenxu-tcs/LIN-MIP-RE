import Recovery.HonHeisenberg
import Recovery.HonRelations

/-! # Three finite pair groups in the slot order of the repair construction

The map ι can be the inclusion of a complement to the kernel of the
first-root coefficient map. This keeps the degree bound independent
of the period and the table.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 180000
namespace LinearTest.Hon.Panel
open Draw Test Words BitGame ChartsRecovery Parity Filter Atom
open scoped Classical Topology

variable {r k p : ℕ} [Fact p.Prime] {O J U V : Type} [Fintype J] [Fintype U]
    [AddCommGroup U] [Module (ZMod p) U] [AddCommGroup V] [Module (ZMod p) V]
    (A : System r k J (Coeff p U)) (B : Family r k O J) (ℓ : ℕ) {l : Filter ℕ}
    {R : Plan.Presentation.MatrixData (A.pad B) p}
    {S : ∀ i, (A.pad B i).Points p} {d : ℕ → ℝ}

def HasTables : Prop := ∀ a : Three, ∀ x y : Coord p U,
  A.Has (.raw (rel (wordAt a x ++ wordAt a y) (wordAt a (Panel.mul a x y))))

theorem full_tables (D : U →ₗ[ZMod p] Lift.TwoRing r p J) (σ : J → Shape r)
    (P : Relators r J (Coeff p U)) (C : Lift.Laws D) :
    HasTables (Lift.full D k σ P C) :=
  fun a x y => ⟨.inl (.inr (.inl (a,x,y))),rfl⟩

def acts {G : Type} [Group G] {X : ℕ → Type} [∀ i, Fintype (X i)] (l : Filter ℕ)
    (F : ∀ i, G → Equiv.Perm (X i)) : Prop :=
  ∀ a b, Tendsto (fun i => ExpanderMass.density
    {x | F i a (F i b x) ≠ F i (a*b) x}) l (𝓝 0)

theorem action {G : Type} [Group G] (h : HasTables A)
    (hs : (A.presentation B ℓ).Readout R l S d) (a : Three)
    (ι : G → Coord p U) (hι : ∀ x y, ι (x*y) = Panel.mul a (ι x) (ι y)) :
    acts (X:=fun i => Pt (S i).dim) l
      (fun i x => A.runWord B S i (wordAt a (ι x))) := by
  intro x y
  dsimp only
  rw [hι]
  have ht := A.relation_limit B ℓ hs (h a (ι x) (ι y))
  simp only [System.runWord,MarkerWord.append] at ht
  exact ht

theorem three_actions (h : HasTables A)
    (hs : (A.presentation B ℓ).Readout R l S d) (ι : V →ₗ[ZMod p] U) :
    acts (X:=fun i => Pt (S i).dim) l
      (fun i x => A.runWord B S i (wordAt 0 (Pair.first ι x))) ∧
    acts (X:=fun i => Pt (S i).dim) l
      (fun i x => A.runWord B S i (wordAt 2 (Pair.second ι x))) ∧
    acts (X:=fun i => Pt (S i).dim) l
      (fun i x => A.runWord B S i (wordAt 1 (Pair.third x))) :=
  ⟨action A B ℓ h hs 0 _ (Pair.first_mul ι),
    action A B ℓ h hs 2 _ (Pair.second_mul ι),
    action A B ℓ h hs 1 _ Pair.third_mul⟩

end LinearTest.Hon.Panel
