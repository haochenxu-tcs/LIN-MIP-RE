import Advance.PathNetwork

/-! # Composition and the identity on the matched groups -/
noncomputable section
set_option maxHeartbeats 160000
namespace LinearTest.Path
open Filter Equiv Hamming Finset Expand Decomp ExpanderMass Hon.FiniteImage Test Atom
open Words (word)
open scoped Classical Topology

variable {Γ I D : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}

namespace Network

variable (N : Network T U δ) {r : ℕ → ℕ}
    {A B C : ∀ n, (T.S (r n)).Cell} {v w : W D}

include N


theorem composition (hr : Tendsto r atTop l)
    (hp : ∀ᶠ n in atTop, (T.S (r n)).Chain (U (r n)) (δ (r n)) v (A n) (B n))
    (hq : ∀ᶠ n in atTop, (T.S (r n)).Chain (U (r n)) (δ (r n)) w (B n) (C n)) :
    ∀ᶠ i in atTop, N.move r (w ++ v) A C i = N.move r w B C i ∘ N.move r v A B i := by
  have he := (N.transported hr hp).forward.comp (N.transported hr hq).forward
  have hs := N.transported (A:=A) (B:=C) (w:=w ++ v) hr ((hp.and hq).mono fun _ h => h.2.append h.1)
  have hw : along (execute U (w ++ v)) r =
      fun i => along (execute U w) r i * along (execute U v) r i := by
    funext i
    exact MarkerWord.append (orient (U (r i))) w v
  have hc : Carries (incl T r A) (incl T r C) (along (execute U (w ++ v)) r)
      (N.fiber r A) (N.fiber r C) (fun i => N.move r w B C i ∘ N.move r v A B i) := by
    exact hw.symm ▸ he
  exact hs.forward.unique hc (N.G.sound r hr C)

theorem endpoints (hr : Tendsto r atTop l)
    (hp : ∀ᶠ n in atTop, (T.S (r n)).Chain (U (r n)) (δ (r n)) v (A n) (B n))
    (hq : ∀ᶠ n in atTop, (T.S (r n)).Chain (U (r n)) (δ (r n)) w (A n) (C n))
    (he : Tower.EqualAtLimit l U v w) : ∀ᶠ i in atTop, B i = C i :=
  agree_targets (A:=A) (B:=B) (C:=C) (U:=execute U v) (V:=execute U w) hr (N.link hr hp) (N.link hr hq) (N.control.equal v w he)

theorem congruent (hr : Tendsto r atTop l)
    (hp : ∀ᶠ n in atTop, (T.S (r n)).Chain (U (r n)) (δ (r n)) v (A n) (B n))
    (hq : ∀ᶠ n in atTop, (T.S (r n)).Chain (U (r n)) (δ (r n)) w (A n) (B n))
    (he : Tower.EqualAtLimit l U v w) :
    ∀ᶠ i in atTop, N.move r v A B i = N.move r w A B i := by
  have hc : Carries (incl T r A) (incl T r B) (along (execute U w) r)
      (N.fiber r A) (N.fiber r B) (N.move r v A B) := by
    intro x
    exact ((N.transported hr hp).forward x).change (N.link hr hq)
      (compared (A:=A) (s:=execute U v) (t:=execute U w) hr (N.control.equal v w he))
  exact hc.unique (N.transported hr hq).forward (N.G.sound r hr B)

theorem identity (hr : Tendsto r atTop l)
    (hp : ∀ᶠ n in atTop, (T.S (r n)).Chain (U (r n)) (δ (r n)) w (A n) (A n))
    (he : Tower.Returns l U w) :
    ∀ᶠ i in atTop, N.move r w A A i = id := by
  have hc : Carries (incl T r A) (incl T r A) (fun _ => 1)
      (N.fiber r A) (N.fiber r A) (N.move r w A A) := by
    intro x
    exact ((N.transported hr hp).forward x).change (Link.ident _)
      (compared (A:=A) (s:=execute U w) (t:=fun _ => 1) hr (N.control.trivial w he))
  exact hc.unique (Carries.identity _ _) (N.G.sound r hr A)

end Network
end LinearTest.Path
