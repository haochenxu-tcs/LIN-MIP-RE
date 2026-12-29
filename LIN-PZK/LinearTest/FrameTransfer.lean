import LinearTest.JointCenter
import LinearTest.AtomNormalizer
import LinearTest.AtomLimits

/-!
# Simultaneous transfer from an abelian algebra to its numbered atoms

All coordinates are chosen from the algebra alone, before specifying a
generator, a sequence of signs, a phase marker, or a filter. Distance to
the algebra is tested against unrestricted approximating matrices in it.
-/
noncomputable section
namespace LinearTest.Frame
open Matrix Atom Filter
open scoped Matrix Topology
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

section MatrixTransfer
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem change_norm (e : X ≃ Y) (V : unitaryGroup Y ℂ) (B : Matrix X X ℂ) :
    ‖change e V B‖ = ‖B‖ := by
  change ‖V.val * reindex e e B * (V⁻¹).val‖ = _
  rw [HS.right,HS.left,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),HS.sq_entries,HS.sq_entries]
  exact Fintype.sum_equiv e.symm _ _ (fun i => Fintype.sum_equiv e.symm _ _ (fun _ => rfl))

theorem change_injective (e : X ≃ Y) (V : unitaryGroup Y ℂ) :
    Function.Injective (change e V) := by
  intro A B h
  apply sub_eq_zero.mp
  rw [← norm_eq_zero,← change_norm e V,map_sub,h,sub_self,norm_zero]

variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}

private theorem sign_symm (e : X ≃ Pt r) (V : U r) (s : A → Bool) :
    ((map e V).symm (signU r s)).val.IsHermitian := by
  have hi : (signU r s)⁻¹ = signU r s := by
    apply Subtype.ext
    let f := fun x : Pt r => signs s x.1
    change (diagonal f)ᴴ = diagonal f
    rw [diagonal_conjTranspose]
    apply congrArg diagonal
    funext x
    simp only [Pi.star_apply, f,signs]
    split <;> simp
  have hv := congrArg (map e V).symm hi
  rw [map_inv] at hv
  exact congrArg Subtype.val hv

end MatrixTransfer

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

def Near (l : Filter ℕ) (Z : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ))
    (B : ∀ i, Matrix (X i) (X i) ℂ) : Prop :=
  ∃ W : ∀ i, Matrix (X i) (X i) ℂ, (∀ i, W i ∈ Z i) ∧
    Tendsto (fun i => ‖B i - W i‖ / Real.sqrt (Fintype.card (X i) : ℝ)) l (𝓝 0)

def Normalizes (l : Filter ℕ) (Z : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ))
    (Y : ∀ i, unitaryGroup (X i) ℂ) : Prop :=
  ∀ S : ∀ i, unitaryGroup (X i) ℂ, (∀ i, (S i).val ∈ Z i) →
    (∀ i, (S i).val.IsHermitian) → Near l Z (fun i => (Y i * S i * (Y i)⁻¹).val)

section Coordinates
variable {A : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {r : ∀ i, A i → ℕ} {l : Filter ℕ}
    {Z : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ)}
    (e : ∀ i, X i ≃ Pt (r i)) (V : ∀ i, U (r i))
    (hz : ∀ i B, B ∈ (Z i).map (change (e i) (V i)) ↔ ∃ f, B = diagA (r i) f)

include hz in
theorem Near.diag {y : ∀ i, unitaryGroup (X i) ℂ} (h : Near l Z (fun i => (y i).val)) :
    ∃ g : ∀ i, A i → ℂ,
      Tendsto (fun i => ‖(map (e i) (V i) (y i)).val - diagA (r i) (g i)‖ /
        Real.sqrt (Fintype.card (Pt (r i)) : ℝ)) l (𝓝 0) := by
  obtain ⟨W,hw,ht⟩ := h
  choose g hg using fun i => (hz i _).mp (Subalgebra.mem_map.mpr ⟨W i,hw i,rfl⟩)
  refine ⟨g,?_⟩
  simp only [← hg,← change_unitary,← map_sub,change_norm,← Fintype.card_congr (e _)]
  exact ht

include hz in
theorem Normalizes.signs {Y : ∀ i, unitaryGroup (X i) ℂ} (h : Normalizes l Z Y) :
    Atom.NormalizesSigns l (fun i => map (e i) (V i) (Y i)) := by
  intro s
  let S := fun i => (map (e i) (V i)).symm (signU (r i) (s i))
  have hu (i : ℕ) : (S i).val ∈ Z i := by
    have ht : change (e i) (V i) (S i).val = diagA (r i) (Atom.signs (s i)) := by
      rw [change_unitary,MulEquiv.apply_symm_apply]
      rfl
    obtain ⟨W,hw,he⟩ := Subalgebra.mem_map.mp ((hz i _).mpr ⟨_,ht⟩)
    rwa [← change_injective (e i) (V i) he]
  obtain ⟨g,hg⟩ := Near.diag e V hz (y := fun i => Y i * S i * (Y i)⁻¹)
    (h S hu (fun i => sign_symm _ _ _))
  simp only [S,map_mul,map_inv,MulEquiv.apply_symm_apply] at hg
  exact ⟨g,hg⟩

include hz in
theorem Near.marker {y : ∀ i, unitaryGroup (X i) ℂ} (p : ℕ) [NeZero p]
    (h : Near l Z (fun i => (y i).val))
    (hp : Tendsto (fun i => HS.dist₂ (y i ^ p) 1) l (𝓝 0)) :
    ∃ f : ∀ i, A i → ZMod p,
      Tendsto (fun i => HS.dist₂ (map (e i) (V i) (y i))
        (phase (fun x : Pt (r i) => f i x.1))) l (𝓝 0) := by
  obtain ⟨g,hg⟩ := Near.diag e V hz (y := y) h
  apply phase_limit _ _ g hg
  have ht (i : ℕ) : HS.dist₂ ((map (e i) (V i) (y i)) ^ p) 1 = HS.dist₂ (y i ^ p) 1 := by
    simpa only [map_pow,map_one] using dist_map (e i) (V i) (y i ^ p) 1
  simpa only [ht] using hp

end Coordinates

theorem transfer (Z : ∀ i, Subalgebra ℂ (Matrix (X i) (X i) ℂ))
    (hstar : ∀ i M, M ∈ Z i → Mᴴ ∈ Z i) (hc : ∀ i M, M ∈ Z i → ∀ N ∈ Z i, Commute M N) :
    ∃ (A : ℕ → Type) (_ : ∀ i, Fintype (A i)) (_ : ∀ i, DecidableEq (A i))
      (r : ∀ i, A i → ℕ) (e : ∀ i, X i ≃ Pt (r i)) (V : ∀ i, U (r i)),
      (∀ i a, 0 < r i a) ∧
      (∀ i B, B ∈ (Z i).map (change (e i) (V i)) ↔ ∃ f, B = diagA (r i) f) ∧
      (∀ l Y, Normalizes l Z Y → Atom.NormalizesSigns l (fun i => map (e i) (V i) (Y i))) ∧
      ∀ l (y : ∀ i, unitaryGroup (X i) ℂ) (p : ℕ) [NeZero p],
        Near l Z (fun i => (y i).val) →
        Tendsto (fun i => HS.dist₂ (y i ^ p) 1) l (𝓝 0) →
        ∃ f : ∀ i, A i → ZMod p,
          Tendsto (fun i => HS.dist₂ (map (e i) (V i) (y i))
            (phase (fun x : Pt (r i) => f i x.1))) l (𝓝 0) := by
  choose A ft de r e V hr hz using fun i => center (Z i) (hstar i) (hc i)
  exact ⟨A,ft,de,r,e,V,hr,hz,fun _ _ h => Normalizes.signs e V hz h,
    fun _ y p _ h hp => Near.marker e V hz (y := y) p h hp⟩

end LinearTest.Frame
