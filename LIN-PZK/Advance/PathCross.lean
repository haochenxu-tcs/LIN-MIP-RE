import Advance.PathTrim
import Advance.AcrossBasic

/-! # Transfer ambient conjugations to arbitrary cofinal matched pairs -/
noncomputable section
namespace LinearTest.Path
open Filter Equiv Hamming Finset Expand Decomp ExpanderMass Hon.FiniteImage
open scoped Classical Topology BigOperators

section
variable {X Y Z : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {e : ∀ i, X i ↪ Z i} {f : ∀ i, Y i ↪ Z i} {U V : ∀ i, Perm (Z i)}
    {p : ∀ i, Perm (X i)} {q : ∀ i, Perm (Y i)}

theorem Square.change (h : Square e f U p q) (hv : Link e f V)
    (hc : Typical (fun i x => U i (e i x) = V i (e i x))) : Square e f V p q := by
  refine ⟨hv,((h.good.conj hc).conj (hc.pre p)).mono ?_⟩
  rintro i x ⟨⟨⟨y,hy,hz⟩,h₁⟩,h₂⟩
  exact ⟨y,h₁.symm.trans hy,h₂.symm.trans hz⟩

end

variable {Γ I : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {r : ℕ → ℕ}

abbrev incl (T : Tower a h X l) (r : ℕ → ℕ) (A : ∀ i, (T.S (r i)).Cell)
    (n : ℕ) : Cell T r A n ↪ X (r n) := Function.Embedding.subtype _

variable {A B C : ∀ n, (T.S (r n)).Cell} {U V : ∀ i, Perm (X i)}

abbrev along (U : ∀ i, Perm (X i)) (r : ℕ → ℕ) := fun i => U (r i)

theorem cross (ht : Intertwines T U) (hr : Tendsto r atTop l)
    (hu : Link (incl T r A) (incl T r B) (along U r)) (j : I) :
    ∃ g, Square (incl T r A) (incl T r B) (along U r)
      (fun i => onCell T r A i (a j)) (fun i => onCell T r B i g) := by
  obtain ⟨g,hg⟩ := ht j
  have he : Typical (fun i (x : Cell T r A i) =>
      U (r i) ((T.S (r i)).π (a j) x) = (T.S (r i)).π g (U (r i) x)) :=
    compared (T:=T) (f:=r) (A:=A)
      (s:=fun i => U i * (T.S i).π (a j)) (t:=fun i => (T.S i).π g * U i) hr hg
  refine ⟨g,hu,(hu.matches.conj he).mono ?_⟩
  rintro i x ⟨⟨y,hy⟩,hc⟩
  refine ⟨y,hy.symm,?_⟩
  change y.val = U (r i) x.val at hy
  change U (r i) ((T.S (r i)).π (a j) x.val) = (T.S (r i)).π g (U (r i) x.val) at hc
  change U (r i) ((T.S (r i)).π (a j) x.val) = (T.S (r i)).π g y.val
  rw [hy,hc]

theorem agree_targets (hr : Tendsto r atTop l)
    (hu : Link (incl T r A) (incl T r B) (along U r))
    (hv : Link (incl T r A) (incl T r C) (along V r))
    (he : T.Tracks (fun i => mismatch (U i) (V i))) :
    ∀ᶠ i in atTop, B i = C i := by
  have h : Typical (fun i (x : Cell T r A i) => U (r i) x = V (r i) x) :=
    compared (A:=A) hr he
  have ht := (hu.matches.conj hv.matches).conj h
  unfold Typical at ht
  filter_upwards [ht.eventually_lt_const one_pos] with i hi
  by_contra hn
  have hall : ∀ x : Cell T r A i,
      ¬((along U r i (incl T r A i x) ∈ Set.range (incl T r B i) ∧
        along V r i (incl T r A i x) ∈ Set.range (incl T r C i)) ∧ U (r i) x = V (r i) x) := by
    rintro x ⟨⟨⟨y,hy⟩,z,hz⟩,he'⟩
    have heq : y.val = z.val := (hy.trans he').trans hz.symm
    exact Set.disjoint_left.mp ((T.S (r i)).disj (B i).property (C i).property
      (fun h => hn (Subtype.ext h))) y.property (heq.symm ▸ z.property)
  have hd : (Fintype.card (Cell T r A i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh : density (Set.univ : Set (Cell T r A i)) = 1 := by
    rw [density,show points (Set.univ : Set (Cell T r A i)) = univ by ext; simp,
      card_univ,div_self hd]
  exact not_lt.mpr (hh.ge.trans (mono (fun x _ => hall x))) hi

end LinearTest.Path
