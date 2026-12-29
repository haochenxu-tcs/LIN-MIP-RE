import Advance.Across
import Advance.ExpandFull

/-! # Transport of squares through edits and independent core restrictions

A common extension only has to preserve the two embeddings of the old
components. It can in particular add the halos of *all* components at
once. The ambient permutation need not agree with any model off the old
point space. -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass ChartsRecovery PanelRepair Pruning
open scoped Classical Topology

section Lift
variable {X Y Z T : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {e : ∀ i, X i ↪ Z i} {f : ∀ i, Y i ↪ Z i} {U : ∀ i, Perm (Z i)}
    {p : ∀ i, Perm (X i)} {q : ∀ i, Perm (Y i)}
    (j : ∀ i, Z i ↪ T i) {e' : ∀ i, X i ↪ T i} {f' : ∀ i, Y i ↪ T i}
    {U' : ∀ i, Perm (T i)}
    (he : ∀ i x, j i (e i x) = e' i x) (hf : ∀ i y, j i (f i y) = f' i y)
    (hU : ∀ i z, U' i (j i z) = j i (U i z))

include he hf hU

theorem Link.lift (h : Link e f U) : Link e' f' U' := by
  constructor
  · refine Typical.mono (R:=fun i x => U' i (e' i x) ∈ Set.range (f' i)) h.matches ?_
    rintro i x ⟨y,hy⟩
    exact ⟨y,by rw [← hf,← he,hU,hy]⟩
  · refine Typical.mono (R:=fun i y => (U' i)⁻¹ (f' i y) ∈ Set.range (e' i)) h.symm.matches ?_
    rintro i y ⟨x,hx⟩
    refine ⟨x,(U' i).injective ?_⟩
    rw [← he,hU,hx,Perm.apply_inv_self,Perm.apply_inv_self,hf]

theorem Square.lift (h : Square e f U p q) : Square e' f' U' p q := by
  refine ⟨h.link.lift j he hf hU,h.good.mono ?_⟩
  rintro i x ⟨y,hy,hy'⟩
  exact ⟨y,by rw [← he,← hf,hU,hy],by rw [← he,← hf,hU,hy']⟩

end Lift

section Full
variable {X X' W : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (X' i)]
    [∀ i, Fintype (W i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (X' i)]
    [∀ i, Nonempty (W i)] {α : ∀ i, X i ↪ W i} {γ : ∀ i, X' i ↪ W i}

theorem Link.of_full (ha : FullRange α) (hg : FullRange γ) :
    Link α γ (fun _ => 1) := by
  refine ⟨ha.restrict (s:=fun i => (Set.range (γ i))ᶜ) hg,?_⟩
  simp only [inv_one]
  exact hg.restrict (s:=fun i => (Set.range (α i))ᶜ) ha

theorem Square.of_exact (ha : FullRange α) (hg : FullRange γ)
    {p : ∀ i, Perm (X i)} {s : ∀ i, Perm (W i)} {p' : ∀ i, Perm (X' i)}
    (ht : PanelEdits.Close α s p) (hp : ∀ i y, s i (γ i y) = γ i (p' i y)) :
    Square α γ (fun _ => 1) p p' := by
  have h := Link.of_full ha hg
  have he : Typical (fun i x => s i (α i x) = α i (p i x)) := ht
  refine ⟨h,(h.matches.conj he).mono ?_⟩
  rintro i x ⟨⟨y,hy⟩,hx⟩
  change γ i y = α i x at hy
  exact ⟨y,hy.symm,hx.symm.trans ((congrArg (s i) hy.symm).trans (hp i y))⟩

variable {B : ∀ i, Set (W i)} [∀ i, Nonempty ↥(B i)]

abbrev subsetIn (B : ∀ i, Set (W i)) (i : ℕ) : ↥(B i) ↪ W i :=
  Function.Embedding.subtype (· ∈ B i)

theorem Square.of_close (ha : FullRange α) (hg : FullRange (subsetIn B))
    {p : ∀ i, Perm (X i)} {p' : ∀ i, Perm ↥(B i)}
    (ht : PanelEdits.Close α (fun i => Perm.ofSubtype (p' i)) p) :
    Square α (subsetIn B) (fun _ => 1) p p' := by
  refine Square.of_exact ha hg ht ?_
  intro i y
  exact Perm.ofSubtype_apply_of_mem (p' i) y.property

end Full

/-- A simultaneous placement of two enlarged components in an enlarged
ambient space. The two reassigned embeddings agree with the originals on
the old points. -/
structure Padding {X Y Z W V : ℕ → Type}
    (e : ∀ i, X i ↪ Z i) (f : ∀ i, Y i ↪ Z i)
    (α : ∀ i, X i ↪ W i) (β : ∀ i, Y i ↪ V i) (T : ℕ → Type) where
  old : ∀ i, Z i ↪ T i
  src : ∀ i, W i ↪ T i
  dst : ∀ i, V i ↪ T i
  src_eq : ∀ i x, old i (e i x) = src i (α i x)
  dst_eq : ∀ i y, old i (f i y) = dst i (β i y)

section Resize
variable {X Y X' Y' Z T W V : ℕ → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (X' i)]
    [∀ i, Fintype (Y i)] [∀ i, Fintype (Y' i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]
    [∀ i, Nonempty (X' i)] [∀ i, Nonempty (Y' i)]
    {e : ∀ i, X i ↪ Z i} {f : ∀ i, Y i ↪ Z i} {U : ∀ i, Perm (Z i)}
    {α : ∀ i, X i ↪ W i} {β : ∀ i, Y i ↪ V i}
    {γ : ∀ i, X' i ↪ W i} {δ : ∀ i, Y' i ↪ V i}
    (D : Padding e f α β T) {U' : ∀ i, Perm (T i)}
    (hU : ∀ i z, U' i (D.old i z) = D.old i (U i z))

def Padding.left (γ : ∀ i, X' i ↪ W i) (i : ℕ) := (γ i).trans (D.src i)
def Padding.right (δ : ∀ i, Y' i ↪ V i) (i : ℕ) := (δ i).trans (D.dst i)

include hU

theorem Link.resize (h : Link e f U)
    (ha : Link α γ (fun _ => 1)) (hb : Link β δ (fun _ => 1)) :
    Link (D.left γ) (D.right δ) U' := by
  have h₁ : Link (D.left α) (D.right β) U' := h.lift D.old D.src_eq D.dst_eq hU
  have h₂ : Link (D.left α) (D.left γ) (fun _ => 1) :=
    ha.lift D.src (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have h₃ : Link (D.right β) (D.right δ) (fun _ => 1) :=
    hb.lift D.dst (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  simpa only [inv_one,mul_one,one_mul] using (h₂.symm.compose h₁).compose h₃

theorem Square.resize {p : ∀ i, Perm (X i)} {q : ∀ i, Perm (Y i)}
    {p' : ∀ i, Perm (X' i)} {q' : ∀ i, Perm (Y' i)} (h : Square e f U p q)
    (ha : Square α γ (fun _ => 1) p p') (hb : Square β δ (fun _ => 1) q q') :
    Square (D.left γ) (D.right δ) U' p' q' := by
  have h₁ : Square (D.left α) (D.right β) U' p q := h.lift D.old D.src_eq D.dst_eq hU
  have h₂ : Square (D.left α) (D.left γ) (fun _ => 1) p p' :=
    ha.lift D.src (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have h₃ : Square (D.right β) (D.right δ) (fun _ => 1) q q' :=
    hb.lift D.dst (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  simpa only [inv_one,mul_one,one_mul] using (h₂.symm.comp h₁).comp h₃

end Resize

end LinearTest.Path
