import Advance.OuterLimits

/-! Both tested conjugation directions, with the actual control permutations. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

namespace LinearTest.Hon.Generate
open Test Words BitGame Lift Draw ChartsRecovery Parity Filter Atom Equiv
open scoped Classical Topology
attribute [local irreducible] System.time

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J))
    (C : Laws (directionMap r p J)) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)

def onControls (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    (i : ℕ) (x : Controls r) : Perm (Pt (S i).dim) :=
  (concrete k p σ P C).letters B S i (control x)

theorem onSymbols_chart (i : ℕ) (x : Controls r) :
    onSymbols σ P C B S i (chartLabel x) = onControls σ P C B S i x := by
  cases x <;> rfl

theorem onSymbols_root (i : ℕ) (z : Source r p J) :
    onSymbols σ P C B S i (rootOf z) = onRoots σ P C B S i z := rfl

include hs

theorem fixed_rel {u v : W (Symbols r p J)} (x : EntryName r p J)
    (hx : check x = rel u v) :
    Tendsto (fun i => Hamming.d
      (word (orient (onSymbols σ P C B S i)) u)
      (word (orient (onSymbols σ P C B S i)) v)) l (𝓝 0) := by
  have ht := symbols_limit σ P C B ℓ hs ⟨_,Finset.mem_union_left _ (includes x),hx⟩
  simp only [rel,MarkerWord.append,inv_eval,System.hamming_cancel] at ht
  exact ht

theorem root_transport (x : Controls r) (z : Source r p J) (s : Bool) :
    ∃ w : W (Source r p J), Tendsto (fun i => Hamming.d
      (word (orient (onSymbols σ P C B S i))
        [(chartLabel x,!s),(rootOf z,true),(chartLabel x,s)])
      (word (orient (onRoots σ P C B S i)) w)) l (𝓝 0) := by
  let a := z.1
  let b := (z.2,z.2 none)
  let w := (chart_expression (if s then (motion x)⁻¹ else motion x) a b).choose
  have ht := fixed_rel σ P C B ℓ hs
    (u:=[(chartLabel x,!s),(rootOf z,true),(chartLabel x,s)]) (v:=rename rootOf w)
    (.inr (.inr (x,s,a,b))) rfl
  refine ⟨w,?_⟩
  simp only [rename_eval,onSymbols_root] at ht
  exact ht

theorem roots_conj (x : Controls r) (z : Source r p J) :
    ∃ w : W (Source r p J), Tendsto (fun i => Hamming.d
      (onControls σ P C B S i x * onRoots σ P C B S i z)
      (word (orient (onRoots σ P C B S i)) w * onControls σ P C B S i x)) l (𝓝 0) := by
  obtain ⟨w,hw⟩ := root_transport σ P C B ℓ hs x z false
  refine ⟨w,hw.congr' (Eventually.of_forall fun i => ?_)⟩
  simp only [word,orient,Bool.false_eq_true,ite_true,ite_false,Bool.not_false,onSymbols_chart,onSymbols_root,mul_one,← mul_assoc]
  rw [← Hamming.invariant.right (onControls σ P C B S i x) (_ * _ * _),inv_mul_cancel_right]

theorem roots_conj_inv (x : Controls r) (z : Source r p J) :
    ∃ w : W (Source r p J), Tendsto (fun i => Hamming.d
      ((onControls σ P C B S i x)⁻¹ * onRoots σ P C B S i z)
      (word (orient (onRoots σ P C B S i)) w * (onControls σ P C B S i x)⁻¹)) l (𝓝 0) := by
  obtain ⟨w,hw⟩ := root_transport σ P C B ℓ hs x z true
  refine ⟨w,hw.congr' (Eventually.of_forall fun i => ?_)⟩
  simp only [word,orient,Bool.false_eq_true,ite_true,ite_false,Bool.not_true,onSymbols_chart,onSymbols_root,mul_one,← mul_assoc]
  rw [← Hamming.invariant.right (onControls σ P C B S i x)⁻¹ (_ * _ * _),mul_inv_cancel_right]

end LinearTest.Hon.Generate
