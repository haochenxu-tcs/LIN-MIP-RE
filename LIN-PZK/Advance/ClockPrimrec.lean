import Advance.ClockStream

/-! Every fixed synchronous scan program computes a primitive-recursive
map on symbol lists, including loops of length equal to the input width. -/
noncomputable section
set_option maxHeartbeats 800000
namespace LinearTest.Time.Clock
open Primrec
variable {A B C S : Type} {m : ℕ}

theorem alphabets (p : Program A B) : Finite A ∧ Finite B := by
  induction p with
  | seq _ _ h g => exact ⟨h.1,g.2⟩
  | both _ _ h g =>
    letI := h.2
    letI := g.2
    exact ⟨h.1,inferInstance⟩
  | loop _ h => exact h
  | _ => exact ⟨inferInstance,inferInstance⟩

def Universal (p : Program A B) : Prop :=
  ∀ [Primcodable A] {Z : Type} [Primcodable Z] (u : B → Z),
    ∃ f : List A → List Z, Primrec f ∧
      ∀ m (x : Bus A m), f (List.ofFn x) = List.ofFn (fun i => u (p.eval m x i))

theorem next_list (a : A) (x : Bus A m) :
    (List.ofFn x ++ [a]).tail = List.ofFn (shift a x) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_tail,List.getElem_ofFn,shift]
  split
  · rename_i h
    rw [List.getElem_append_left (by simpa),List.getElem_ofFn]
  · rename_i h
    have h' : i+1 = m := by simp at hi; omega
    rw [List.getElem_append_right (by simp [h'])]
    simp [h']

theorem steps_prim [Primcodable A] {f : List A → List A} (hf : Primrec f) :
    Primrec (fun l : List A => steps f l.length l) := by
  refine (nat_rec' (h:=fun _ p => f p.2) list_length .id
    ((hf.comp (snd.comp snd)).to₂)).of_eq ?_
  intro l
  generalize l.length = n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem universal (p : Program A B) : Universal p := by
  induction p with
  | @table A B i j f =>
    intro _ Z _ u
    refine ⟨_,premap (u ∘ f),fun m x => ?_⟩
    rw [List.map_ofFn]
    rfl
  | @scanL A B S i j k s f =>
    intro _ Z _ u
    letI := symbolCode S
    letI := symbolCode B
    refine ⟨_,(premap u).comp (snd.comp (sweep_pr f s)),fun m x => ?_⟩
    simp only [Function.comp_apply,sweep_ok,List.map_ofFn]
    rfl
  | @report A S i j s f =>
    intro _ Z _ u
    letI := symbolCode S
    have h := (dom_fintype u).comp (fst.comp (sweep_pr (fun s a => (f s a,())) s))
    refine ⟨_,list_map (g:=fun l _ => u (sweep (fun s a => (f s a,())) s l).1)
      .id (h.comp fst).to₂,fun m x => ?_⟩
    simp only [id_eq,sweep_ok,List.map_ofFn]
    rfl
  | @next A i a =>
    intro _ Z _ u
    refine ⟨_,(premap u).comp (list_tail.comp (list_concat.comp .id (const a))),fun m x => ?_⟩
    simp only [id_eq,Function.comp_apply,next_list,List.map_ofFn]
    rfl
  | @seq A B C p q hp hq =>
    intro _ Z _ u
    letI := (alphabets p).2
    letI := symbolCode B
    obtain ⟨f,hf,ef⟩ := hp id
    obtain ⟨g,hg,eg⟩ := hq u
    refine ⟨g ∘ f,hg.comp hf,fun m x => ?_⟩
    rw [Function.comp_apply,ef,eg]
    rfl
  | @both A B C p q hp hq =>
    intro _ Z _ u
    letI := (alphabets p).2
    letI := (alphabets q).2
    letI := symbolCode B
    letI := symbolCode C
    obtain ⟨f,hf,ef⟩ := hp id
    obtain ⟨g,hg,eg⟩ := hq id
    refine ⟨_,(join_pr u).comp hf hg,fun m x => ?_⟩
    rw [ef,eg,join_ok]
    rfl
  | @loop A p hp =>
    intro _ Z _ u
    letI := (alphabets p).1
    obtain ⟨f,hf,ef⟩ := hp id
    refine ⟨_,(premap u).comp (steps_prim hf),fun m x => ?_⟩
    have he (n : ℕ) : steps f n (List.ofFn x) = List.ofFn (steps (p.eval m) n x) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [steps,ih,ef]; rfl
    simp only [Function.comp_apply,List.length_ofFn,he,List.map_ofFn]
    rfl

end LinearTest.Time.Clock
