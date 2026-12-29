import Routine

/-! Copying and moving stacks. A transfer can send the popped digit to
several fixed destinations simultaneously. Two transfers implement
a non-destructive copy. -/
noncomputable section
namespace Bridge
open Fast
open scoped Classical
set_option maxHeartbeats 650000
set_option Elab.async false

variable {I J H : Type} {e : Env}

namespace Can
variable {s t u : e.X → I → Word}

theorem single (act : (I → Option Bool) → I → Patch)
    (hout : ∀ x i, (act (heads (s x)) i).val ++ (s x i).tail = t x i) :
    Can e s t := by
  let C : Core I := {Q := Unit, start := (), tick := fun _ a => (none,act a)}
  apply directly C (Small.const 1)
  intro x
  have he : C.step C.start (s x) = (none,t x) := Prod.ext rfl (funext (hout x))
  refine ⟨1,le_rfl,?_⟩
  unfold Core.Runs
  rw [← he]
  exact C.one _ _

theorem same (s : e.X → I → Word) : Can e s s :=
  single (fun a i => stay (a i)) (fun _ _ => stay_eq _)

private def send (i : I) (p : I → Prop) (a : I → Option Bool) (b : Bool) : I → Patch :=
  fun j => if j = i then pop else if p j then push b (a j) else stay (a j)

private def fanCore (i : I) (p : I → Prop) : Core I where
  Q := Unit
  start := ()
  tick _ a := match a i with
    | none => (none,stay ∘ a)
    | some b => (some (),send i p a b)

private theorem fanRuns (i : I) (p : I → Prop) (hne : ¬p i)
    (s t : I → Word) (hem : t i = [])
    (hw : ∀ j, p j → t j = (s i).reverse ++ s j)
    (hr : ∀ j, j ≠ i → ¬p j → t j = s j) :
    (fanCore i p).Runs ((s i).length+1) s t := by
  generalize hv : s i = w
  induction w generalizing s with
  | nil =>
    have he : s = t := by
      funext j
      by_cases hj : j = i
      · subst j; rw [hv,hem]
      by_cases hp : p j
      · rw [hw _ hp,hv]; rfl
      · exact (hr _ hj hp).symm
    have h : (fanCore i p).step () s = (none,t) := by
      have ha : heads s i = none := by simp [heads,hv]
      simp only [Core.step,fanCore,ha,bump_stay]
      rw [he]
    refine .cons (C:=fanCore i p) () _ ?_
    rw [h]; exact .refl _
  | cons b w ih =>
    let r := bump s (send i p (heads s) b)
    have hs : r i = w := by simp [r,bump,send,hv,pop]
    have hr' (j) (hj : j ≠ i) : r j = if p j then b :: s j else s j := by
      by_cases hp : p j <;> simp [r,bump,send,hj,hp,heads]
    have h : (fanCore i p).step () s = (some (),r) := by
      have ha : heads s i = some b := by simp [heads,hv]
      simp only [Core.step,fanCore,ha]
      rfl
    refine .cons (C:=fanCore i p) () _ ?_
    rw [h]
    refine ih r ?_ ?_ hs
    · intro j hp
      have hj : j ≠ i := fun he => hne (he ▸ hp)
      rw [hw _ hp,hv,hs,hr' _ hj,if_pos hp,List.reverse_cons,List.append_assoc]
      rfl
    · intro j hj hp
      rw [hr _ hj hp,hr' _ hj,if_neg hp]

theorem fan (i : I) (p : I → Prop) (hne : ¬p i)
    (h : Small e (fun x => (s x i).length)) (hem : ∀ x, t x i = [])
    (hw : ∀ x j, p j → t x j = (s x i).reverse ++ s x j)
    (hr : ∀ x j, j ≠ i → ¬p j → t x j = s x j) : Can e s t :=
  directly (fanCore i p) (h.add (Small.const 1)) (fun x =>
    ⟨_,le_rfl,fanRuns i p hne (s x) (t x) (hem x) (hw x) (hr x)⟩)

theorem transfer (i j : I) (hne : i ≠ j)
    (h : Small e (fun x => (s x i).length)) (hem : ∀ x, t x i = [])
    (hw : ∀ x, t x j = (s x i).reverse ++ s x j)
    (hr : ∀ x k, k ≠ i → k ≠ j → t x k = s x k) : Can e s t :=
  fan i (· = j) hne h hem (by rintro x k rfl; exact hw _) hr

theorem copy (i j : I) (hne : i ≠ j)
    (h : Small e (fun x => (s x i).length)) (he : ∀ x, s x j = [])
    (hw : ∀ x, t x j = s x i)
    (hr : ∀ x k, k ≠ j → t x k = s x k) : Can e s t := by
  let a (x : e.X) : I ⊕ Unit → Word := Sum.elim (fun k => if k = i then [] else s x k)
    (fun _ => (s x i).reverse)
  refine hide Unit (seq (t:=a) ?_ ?_)
  · refine transfer (.inl i) (.inr ()) (by simp) h ?_ ?_ ?_
    · intro x; simp [a]
    · intro x; simp [a,empty]
    · rintro x (k|⟨⟩) hk hj
      · simpa [a] using (show (if k = i then [] else s x k) = s x k from
          if_neg fun h => hk (congrArg Sum.inl h))
      · contradiction
  · let p := fun k : I ⊕ Unit => k = .inl i ∨ k = .inl j
    have hb : Small e (fun x => (a x (.inr ())).length) := by simpa only [a,Sum.elim_inr,
      List.length_reverse] using h
    refine fan (.inr ()) p (by simp [p]) hb (fun _ => rfl) ?_ ?_
    · rintro x k (rfl | rfl)
      · simp [a,hr _ _ hne]
      · simp [a,Ne.symm hne,hw,he]
    · rintro x (k|⟨⟩) hk hp
      · simp [p] at hp
        simp [a,hp.1,hr _ _ hp.2]
      · contradiction

end Can
end Bridge
