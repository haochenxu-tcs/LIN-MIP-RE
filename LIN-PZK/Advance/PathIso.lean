import Advance.PathBest
import Advance.Across

/-! # Separation turns approximate transport into exact finite group isomorphisms

Every estimate is simultaneous in the labels of the growing groups. Multiplicativity
and inverse identities therefore hold for every label after one finite prefix. -/
noncomputable section
namespace LinearTest.Path
open Filter Equiv Hamming Finset ChartsRecovery Expand ExpanderMass
open scoped Classical Topology

def centerIso {H K : Type} [Group H] [Group K] (φ : H ≃* K) :
    twoCenter H ≃* twoCenter K where
  toEquiv := φ.toEquiv.subtypeEquiv (fun x => (twoCharacteristic φ x).symm)
  map_mul' x y := Subtype.ext (φ.map_mul x.val y.val)

variable {X Y Z W : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (W i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)] [∀ i, Nonempty (W i)]
    {e : ∀ i, X i ↪ Z i} {f : ∀ i, Y i ↪ Z i} {g : ∀ i, W i ↪ Z i}
    {U V : ∀ i, Perm (Z i)} {I : Type} [Fintype I]
    {L : ∀ i, Slot (X i)} {M : ∀ i, Slot (Y i)} {N : ∀ i, Slot (W i)}
    {θ θ' : Family L M} {ψ : Family M N}
    {σ : ∀ i, I → Perm (X i)} {τ : ∀ i, I → Perm (Y i)}

theorem Carries.unique (h : Carries e f U L M θ) (h' : Carries e f U L M θ')
    (ht : Sound τ M) : ∀ᶠ i in atTop, θ i = θ' i := by
  have he : ∀ᶠ i in atTop, ∀ x, θ i x = θ' i x := by
    apply diagonal
    intro x
    exact ht.sep _ _ ((h x).unique (h' x))
  exact he.mono fun i hi => funext hi

theorem Carries.mul (h : Carries e f U L M θ) (hs : Sound σ L) (ht : Sound τ M) :
    ∀ᶠ i in atTop, ∀ x y, θ i (x*y) = θ i x * θ i y := by
  apply diagonal₂
  intro x y
  let x' : Labels M := fun i => θ i (x i)
  let y' : Labels M := fun i => θ i (y i)
  have he := ((h x).mul (h y)).congr (hs.mul x y).symm (ht.mul x' y').symm
  exact ht.sep _ _ ((h (fun i => x i * y i)).unique he)

theorem Carries.comp (h : Carries e f U L M θ) (h' : Carries f g V M N ψ) :
    Carries e g (fun i => V i * U i) L N (fun i x => ψ i (θ i x)) := by
  intro x
  exact (h x).comp (h' (fun i => θ i (x i)))

variable {ξ : Family M L}

theorem Carries.reverse (h : Carries e f U L M θ)
    (h' : Carries f e (fun i => (U i)⁻¹) M L ξ) (hs : Sound σ L) :
    ∀ᶠ i in atTop, Function.LeftInverse (ξ i) (θ i) := by
  have hr := h.comp h'
  simp only [inv_mul_cancel] at hr
  filter_upwards [hr.unique (Carries.identity _ _) hs] with i hi
  exact fun x => congrFun hi x

theorem Carries.bijective (h : Carries e f U L M θ)
    (h' : Carries f e (fun i => (U i)⁻¹) M L ξ) (hs : Sound σ L) (ht : Sound τ M) :
    ∀ᶠ i in atTop, Function.Bijective (θ i) := by
  have hr := h'.comp h
  simp only [mul_inv_cancel] at hr
  filter_upwards [h.injective hs,hr.unique (Carries.identity _ _) ht] with i hi hi'
  exact ⟨hi,fun x => ⟨ξ i x,congrFun hi' x⟩⟩

def IsIso {H K : Type} [Group H] [Group K] (φ : H → K) : Prop :=
  ∃ F : H ≃* K, ∀ x, F x = φ x

theorem IsIso.restrict {H K : Type} [Group H] [Group K] {φ : H → K} (h : IsIso φ) :
    ∃ F : twoCenter H ≃* twoCenter K, ∀ x, (F x).val = φ x.val := by
  obtain ⟨F,he⟩ := h
  exact ⟨centerIso F,fun x => he x.val⟩

theorem Carries.iso (h : Carries e f U L M θ)
    (h' : Carries f e (fun i => (U i)⁻¹) M L ξ) (hs : Sound σ L) (ht : Sound τ M) :
    ∀ᶠ i in atTop, IsIso (θ i) := by
  filter_upwards [h.bijective h' hs ht,h.mul hs ht] with i hi hm
  exact ⟨{toEquiv := Equiv.ofBijective (θ i) hi, map_mul' := hm},fun _ => rfl⟩

end LinearTest.Path
