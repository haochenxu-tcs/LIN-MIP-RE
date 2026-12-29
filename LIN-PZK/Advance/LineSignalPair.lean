import Advance.ExpandMatch

/-! # Color transfer on partially matched expanding components -/
noncomputable section
namespace LinearTest.Expand.Stage
open Filter Hamming ExpanderMass Decomp Equiv Finset Component
open scoped Classical Topology BigOperators
set_option maxHeartbeats 420000

private theorem fraction_of_embedding {X Y : Type} [Fintype X] [Fintype Y] (e : X ↪ Y) :
    density (Set.range e) = (Fintype.card X : ℝ) / Fintype.card Y := by
  have hr : points (Set.range e) = univ.map e := by ext; simp [Set.mem_range]
  rw [density,hr,card_map,card_univ]

variable {Γ I Ω : Type} [Fintype I] [Fintype Ω] {a : I → Γ} {h : ℝ}
    {s : Stage a h Ω} {U : Perm Ω} {δ : ℝ} {A B : s.Cell}

theorem Pair.compare (hp : s.Pair U δ A B) (hd : δ ≤ 1/2) (P : Set Ω) :
    |density {x : s.Space A | U x.val ∈ P} - density {y : s.Space B | y.val ∈ P}| ≤ 2*δ := by
  let e : s.Domain U A B ↪ s.Space A := Function.Embedding.subtype _
  let f : s.Domain U A B ↪ s.Space B := (s.transfer U A B).toEmbedding.trans
    (Function.Embedding.subtype _)
  have he : 1-δ < density (Set.range e) := by rw [fraction_of_embedding]; exact hp.sizes.1
  have hf : 1-δ < density (Set.range f) := by rw [fraction_of_embedding]; exact hp.sizes.2
  haveI : Nonempty (s.Domain U A B) := by
    by_contra hn
    letI : IsEmpty (s.Domain U A B) := not_nonempty_iff.mp hn
    rw [fraction_of_embedding,Fintype.card_eq_zero,Nat.cast_zero,zero_div] at he
    linarith only [he,hd]
  let V := {x : s.Space A | U x.val ∈ P}
  let W := {y : s.Space B | y.val ∈ P}
  have h₁ := pull_upper e V
  have h₂ := pull_lower e V
  have h₃ := pull_upper f W
  have h₄ := pull_lower f W
  have hEq : e ⁻¹' V = f ⁻¹' W := rfl
  rw [hEq,density_compl] at h₁ h₂
  rw [density_compl] at h₃ h₄
  change |density V - density W| ≤ 2*δ
  apply abs_le.mpr
  constructor <;> linarith only [he,hf,h₁,h₂,h₃,h₄]

theorem Pair.signal_difference {p : ℕ} (hp : s.Pair U δ A B) (hd : δ ≤ 1/2)
    (f : Ω → ZMod p) :
    |density {x : s.Space A | f x.val ≠ 0} - density {x : s.Space B | f x.val ≠ 0}| ≤
      2*δ + density {x : s.Space A | f (U x.val) ≠ f x.val} := by
  let V := {x : s.Space A | f x.val ≠ 0}
  let W := {x : s.Space B | f x.val ≠ 0}
  let R := {x : s.Space A | f (U x.val) ≠ 0}
  let E := {x : s.Space A | f (U x.val) ≠ f x.val}
  have h₁ : |density R - density W| ≤ 2*δ := hp.compare hd {x | f x ≠ 0}
  have h₂ : V ⊆ R ∪ E := fun x hx => or_iff_not_imp_right.mpr
    (fun hn h => hx ((not_not.mp hn : f (U x.val) = f x.val).symm.trans h))
  have h₃ : R ⊆ V ∪ E := fun x hx => or_iff_not_imp_right.mpr
    (fun hn h => hx ((not_not.mp hn : f (U x.val) = f x.val).trans h))
  change |density V - density W| ≤ 2*δ + density E
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
    density_union_bound h₂, density_union_bound h₃]

end LinearTest.Expand.Stage
