import Advance.CanonWideGame

/-! Upper inclusion for arbitrary computable multi-arity samplers.
No time or growth bounds are required on the procedures computing the
tape length, maximum arity, arity, sign and question labels. -/
noncomputable section
namespace LinearTest.Canon.General
open Computable
variable {X : Type} [Primcodable X]

theorem rep_computable {f : X → ℕ → List ℕ} {n i : X → ℕ}
    (hf : Computable₂ f) (hn : Computable n) (hi : Computable i) :
    Computable fun x => rep (f x) (n x) (i x) := by
  let step (x : X) (p : ℕ × ℕ) :=
    bif decide (f x (p.1+1) = f x (i x)) then p.1+1 else p.2
  have hs : Computable₂ step := by
    have hsucc : Computable fun a : X × ℕ × ℕ => a.2.1 + 1 := succ.comp (fst.comp snd)
    have hdec : Computable fun a : X × ℕ × ℕ =>
        decide (f a.1 (a.2.1+1) = f a.1 (i a.1)) :=
      Primrec.beq.to_comp.comp (hf.comp fst hsucc) (hf.comp fst (hi.comp fst))
    exact Computable₂.mk (Computable.cond hdec hsucc (snd.comp snd))
  refine (Computable.nat_rec (Primrec.nat_sub.to_comp.comp hn (const 1)) (const 0) hs).of_eq ?_
  intro x
  unfold rep
  induction n x - 1 with
  | zero => rfl
  | succ m ih =>
    simp only [Nat.rec,ih]
    simp only [step,Nat.findGreatest_succ,Bool.cond_decide]

namespace Effective
variable {F : X → Sampler} (h : Effective F)
include h

theorem read : Computable (fun x : X × ℕ =>
    ((F x.1).game.draw (fun i => Flat.bits x.2 i.val)).val) := by
  have n := Flat.powTwo_pr.to_comp.comp (h.tape.comp (fst (α:=X) (β:=ℕ)))
  have r : Computable₂ (fun x : X × ℕ => (F x.1).name) :=
    Computable₂.mk (h.name.comp ((fst.comp fst).pair snd))
  refine (rep_computable r n (Primrec.nat_mod.to_comp.comp snd n)).of_eq fun x => ?_
  change _ = rep (F x.1).name _ (Flat.bitsEquiv _ (fun i => Flat.bits x.2 i.val)).val
  rw [bits_val]

theorem columns : Computable (fun x : X × ℕ × ℕ =>
    (F x.1).columnID x.2.1 x.2.2) := by
  have r : Computable₂ (fun x : X × ℕ × ℕ => (F x.1).pairs) :=
    Computable₂.mk (h.label.comp ((fst.comp fst).pair
      ((Primrec.nat_div.to_comp.comp snd (h.width.comp (fst.comp fst))).pair
       (Primrec.nat_mod.to_comp.comp snd (h.width.comp (fst.comp fst))))))
  exact rep_computable r (Primrec.nat_mul.to_comp.comp (h.width.comp fst)
    (Flat.powTwo_pr.to_comp.comp (h.tape.comp fst)))
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (h.width.comp fst) (fst.comp snd)) (snd.comp snd))

theorem access : Flat.ClockAccess (fun x => (F x).game) where
  rows := Flat.powTwo_pr.to_comp.comp h.tape
  vars := Primrec.nat_mul.to_comp.comp h.width (Flat.powTwo_pr.to_comp.comp h.tape)
  tape := h.tape
  draw := h.read
  arity := ⟨_,h.arity,fun _ _ => rfl⟩
  port := ⟨_,h.columns,fun _ _ _ => rfl⟩
  rhs := ⟨_,h.rhs,fun _ _ => rfl⟩

variable {G : X → Game.LCS} (hm : ∀ x, Nonempty (Models (F x) (G x)))
include hm

theorem renumbered : Renumbered G := by
  refine ⟨fun x => (F x).game,h.access,fun x => ?_⟩
  obtain ⟨m⟩ := hm x
  exact ⟨m.K,m.J,m.kFin,m.jFin,m.kPos,m.jPos,⟨m.sameDraw.symm⟩⟩

theorem strict_re (q : ℚ) : REPred fun x => (q : ℝ) < Game.value (G x) :=
  (h.renumbered hm).strict_re q

theorem upper {L : X → Prop} {s : ℝ} (hs : s < 1)
    (hy : ∀ x, L x → Game.attained (G x))
    (hn : ∀ x, ¬ L x → Game.value (G x) ≤ s) : REPred L :=
  (h.renumbered hm).upper hs hy hn

end Effective
end LinearTest.Canon.General
