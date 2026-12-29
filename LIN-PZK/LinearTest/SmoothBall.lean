import LinearTest.SmoothWalk
import LinearTest.Words
/-! # The passage from labelled Cayley balls to multiplication tests. -/
noncomputable section
namespace LinearTest.Smooth
open Equiv Finset Words
open scoped Classical symmDiff

variable {Γ I X : Type} [Group Γ]

/-- Endpoint equality on the ball, including labelled arrows from its
outer sphere to vertices in the ball. In a symmetric permutation model
the words of length at most R enumerate all its vertices. -/
def CorrectBall (a : I → Γ) (σ : I → Perm X) (x : X) (R : ℕ) :=
  ∀ u v : List I, u.length ≤ R+1 → v.length ≤ R →
    (word a u = word a v ↔ word σ u x = word σ v x)

theorem word_append (a : I → Γ) (u v : List I) :
    word a (u ++ v) = word a u * word a v := by
  induction u with
  | nil => simp [word]
  | cons i u ih => simp only [List.cons_append,word,ih,mul_assoc]

theorem reaches (a : I → Γ) (ha : Subgroup.closure (Set.range a) = ⊤)
    (hi : ∀ i, (a i)⁻¹ ∈ Set.range a) : Function.Surjective (word a) := by
  have h (g : Γ) : ∃ u v : List I, word a u = g ∧ word a v = g⁻¹ := by
    have hg : g ∈ Subgroup.closure (Set.range a) := by rw [ha]; exact Subgroup.mem_top _
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,hj⟩ := hi i
      exact ⟨[i],[j],by simp [word],by simp [word,hj]⟩
    | one => exact ⟨[],[],rfl,inv_one.symm⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u,v,hu,hv⟩ := hx
      obtain ⟨b,c,hb,hc⟩ := hy
      exact ⟨u ++ b,c ++ v,by rw [word_append,hu,hb],by rw [word_append,hc,hv,mul_inv_rev]⟩
    | inv x _ hx =>
      obtain ⟨u,v,hu,hv⟩ := hx
      exact ⟨v,u,hv,by rw [hu,inv_inv]⟩
  intro g
  obtain ⟨w,_,hw,_⟩ := h g
  exact ⟨w,hw⟩

theorem representatives (a : I → Γ) (hinj : Function.Injective a)
    (hs : Function.Surjective (word a)) :
    ∃ w : Γ → List I, (∀ g, word a (w g) = g) ∧ ∀ i, w (a i) = [i] := by
  choose v hv using hs
  let w (g : Γ) := if h : g ∈ Set.range a then [h.choose] else v g
  refine ⟨w,?_,?_⟩
  · intro g
    unfold w
    split
    · rename_i hg
      simp [word,hg.choose_spec]
    exact hv _
  · intro i
    have h : a i ∈ Set.range a := ⟨i,rfl⟩
    unfold w
    rw [dif_pos h,hinj h.choose_spec]

theorem ball_laws (a : I → Γ) (w : Γ → List I) (hw : ∀ g, word a (w g) = g)
    (R : Finset (Γ × Γ)) :
    ∃ r : ℕ, ∀ (X : Type) (σ : I → Perm X) (x : X), CorrectBall a σ x r →
      ∀ t ∈ R, word σ (w t.1) (word σ (w t.2) x) = word σ (w (t.1*t.2)) x := by
  let d (t : Γ × Γ) := max (w t.1 ++ w t.2).length (w (t.1*t.2)).length
  refine ⟨R.sup d,fun X σ x hx t ht => ?_⟩
  have hd : d t ≤ R.sup d := le_sup (f := d) ht
  have he := (hx (w t.1 ++ w t.2) (w (t.1*t.2))
    ((max_le_iff.mp hd).1.trans (Nat.le_succ _)) (max_le_iff.mp hd).2).mp
    (by rw [word_append,hw,hw,hw])
  rw [word_append] at he
  exact he

end LinearTest.Smooth
