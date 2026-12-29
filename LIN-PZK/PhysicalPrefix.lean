import Registers

/-! Reading bounded prefixes of long stacks. The counter controls only
the requested number of pops. The return pass restores the original
stack without traversing the unrequested tail. -/
noncomputable section
namespace Bridge
open Fast
open scoped Classical
set_option maxHeartbeats 900000
set_option Elab.async false

namespace Window
variable {I : Type}

abbrev Work (I : Type) := Option (Option (Option I))
def source (j : I) : Work I := some (some (some j))
def result : Work I := some (some none)

def stage (s : I → Word) (j : I) (n i : ℕ) : Work I → Word :=
  put ((s j).take i).reverse (put (unary (n-i)) (put []
    (fun k => if k = j then (s j).drop i else s k)))

theorem start (s : I → Word) (j : I) (n : ℕ) :
    stage s j n 0 = put [] (put (unary n) (put [] s)) := by
  have h : (fun k => if k = j then s j else s k) = s := by
    funext k
    split <;> simp_all
  simp [stage,h]

def readStep (j : I) (a : Work I → Option Bool) : Work I → Patch
  | none => push ((a (source j)).getD false) (a none)
  | some none => pop
  | some (some none) => pop
  | some (some (some k)) => if k = j then pop else stay (a (source k))

theorem tick (s : I → Word) (j : I) (n i : ℕ) (hi : i < n) (h : n ≤ (s j).length)
    (l : Work I) :
    (readStep j (heads (stage s j n i)) l).val ++ (stage s j n i l).tail =
      stage s j n (i+1) l := by
  have hl := hi.trans_le h
  rcases l with _|(_|(_|k))
  · rw [readStep]
    unfold heads
    rw [push_eq]
    simp only [stage,source,put_none,put_some,if_true,List.head?_drop,
      List.getElem?_eq_getElem hl,Option.getD_some,List.take_succ_eq_append_getElem hl,
      List.reverse_append,List.reverse_singleton,List.singleton_append]
  · have hh : n-i = n-(i+1)+1 := by omega
    simp [pop,readStep,stage,unary,hh,List.replicate_succ]
  · rfl
  · by_cases hk : k = j
    · subst k
      simp [pop,readStep,stage]
    · simp [readStep,hk,heads,source,stage]

theorem test (s : I → Word) (j : I) (n i : ℕ) :
    (heads (stage s j n i) (some none)).isSome = decide (i < n) := by
  by_cases hi : i < n
  · rw [decide_eq_true hi]
    have hh : n-i = n-(i+1)+1 := by omega
    simp [heads,stage,unary,hh,List.replicate_succ]
  · simp [heads,stage,unary,hi,Nat.sub_eq_zero_of_le (le_of_not_gt hi)]

end Window

namespace Realizes
open Window
variable {e : Env} {I : Type} {s : e.X → I → Word} {n : e.X → ℕ}

theorem readPrefix (j : I) (h : Realizes e s (fun x => unary (n x)))
    (hl : ∀ x, n x ≤ (s x j).length) :
    Realizes e s (fun x => (s x j).take (n x)) := by
  have hn : Small e n := h.small.below fun _ => (unary_length _).ge
  let v := fun x i => stage (s x) j (n x) i
  have it : Can e (fun x => v x 0) (fun x => v x (n x)) :=
    Can.iterate hn v (fun a => (a (some none)).isSome) (fun _ _ _ => test _ _ _ _)
      (Can.single (readStep j) (fun y l => tick _ j _ _ y.2.isLt (hl y.1) l))
  have hz : (fun x => v x 0) = fun x => put [] (put (unary (n x)) (put [] (s x))) :=
    funext fun _ => start _ _ _
  rw [hz] at it
  refine h.withValue (a := fun _ => []) (Can.localStack (a := fun _ => []) (it.seq ?_))
  refine Can.fan none (fun l => l = result ∨ l = source j) (by simp [result,source])
    (hn.below ?_) (fun _ => rfl) ?_ ?_
  · intro x
    simp [v,stage]
  · rintro x l (rfl|rfl)
    · simp [result,v,stage]
    · simp [source,v,stage]
  · rintro x (_|(_|(_|k))) he hp
    · contradiction
    · simp [v,stage,unary]
    · exact (hp (Or.inl rfl)).elim
    · have hk : k ≠ j := fun h => hp (.inr (congrArg source h))
      simp [v,stage,hk]

end Realizes
end Bridge
