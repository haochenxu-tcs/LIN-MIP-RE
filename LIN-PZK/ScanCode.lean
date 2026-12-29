import Registers

/-! A simultaneous finite-state scan of two stacks. Popping produces the
answer in reverse order. A final transfer restores the specified order. -/
noncomputable section
namespace Bridge
open Fast
set_option maxHeartbeats 800000
set_option Elab.async false

variable {I S : Type} [Finite S] (q : S)
  (p : S → Option Bool → Option Bool → S × Option Bool)

private abbrev Lanes (I : Type) := Option (Option (Option I))

private def sendBit (b h : Option Bool) : Patch :=
  match b with
  | none => stay h
  | some x => push x h

private theorem sendBit_eq (b : Option Bool) (v : Word) :
    (sendBit b v.head?).val ++ v.tail = b.toList ++ v := by
  cases b <;> simp [sendBit]

private def scanCode (I : Type) : Core (Lanes I) where
  Q := S
  start := q
  tick j a :=
    if a none = none ∧ a (some none) = none then (none,stay ∘ a)
    else
      let k := p j (a none) (a (some none))
      (some k.1,fun i => match i with
        | none => pop
        | some none => pop
        | some (some none) => sendBit k.2 (a i)
        | some (some (some _)) => stay (a i))

private def lanes (a b r : Word) (s : I → Word) := put a (put b (put r s))

private theorem scanStep (j : S) (a b r : Word) (s : I → Word)
    (h : ¬(a.head? = none ∧ b.head? = none)) :
    (scanCode q p I).step j (lanes a b r s) =
      (some (p j a.head? b.head?).1,lanes a.tail b.tail ((p j a.head? b.head?).2.toList ++ r) s) := by
  have he : (scanCode q p I).tick j (heads (lanes a b r s)) =
      (some (p j a.head? b.head?).1,
        fun i => match i with
          | none => pop
          | some none => pop
          | some (some none) => sendBit (p j a.head? b.head?).2 r.head?
          | some (some (some k)) => stay (s k).head?) := by
    simp only [scanCode,heads,lanes,put_none,put_some,if_neg h]
    congr 1
    funext i
    rcases i with _|(_|(_|_)) <;> rfl
  rw [Core.step,he]
  refine Prod.ext rfl ?_
  funext i
  rcases i with _|(_|(_|_))
  · rfl
  · rfl
  · exact sendBit_eq _ _
  · exact stay_eq _

private theorem scanRuns (j : S) (a b r : Word) (s : I → Word) :
    ∃ k ≤ a.length + b.length + 1, (scanCode q p I).Trace k (some j,lanes a b r s)
      (none, lanes [] [] ((zipScan j p a b).reverse ++ r) s) := by
  induction j,a,b using zipScan.induct p generalizing r with
  | case1 j =>
    refine ⟨1,by simp,.cons (C:=scanCode q p I) j _ ?_⟩
    have he : (scanCode q p I).step j (lanes [] [] r s) = (none,lanes [] [] r s) := by
      have h : heads (lanes [] [] r s) none = none ∧
          heads (lanes [] [] r s) (some none) = none := ⟨rfl,rfl⟩
      simp only [Core.step,scanCode,if_pos h,bump_stay]
    rw [he,zipScan]
    exact .refl _
  | _ =>
    rename_i ih
    simp only [zipScan,List.reverse_append,List.append_assoc]
    have rev (o : Option Bool) : o.toList.reverse = o.toList := by cases o <;> rfl
    simp only [rev]
    obtain ⟨k,hk,ht⟩ := ih _
    refine ⟨k+1,by simp only [List.length_cons,List.length_nil] at *; omega,
      .cons (C:=scanCode q p I) _ _ ?_⟩
    rw [scanStep _ _ _ _ _ _ _ (by simp)]
    exact ht

theorem Realizes.scan {e : Env} {s : e.X → I → Word} {f g : e.X → Word}
    (h : Realizes e s f) (k : Realizes e s g) :
    Realizes e s (fun x => zipScan q p (f x) (g x)) := by
  have z : Realizes e s (fun x => (zipScan q p (f x) (g x)).reverse) := by
    refine k.withValue (a:=fun _ => []) ?_
    refine Can.bind (g:=fun _ => []) ((h.pad (fun _ => [])).pad g) ?_
    apply Can.directly (scanCode q p I) ((h.small.add k.small).add (Small.const 1))
    intro x
    simpa only [List.append_nil] using scanRuns q p q (f x) (g x) [] (s x)
  simpa only [List.reverse_reverse] using z.rev

end Bridge
