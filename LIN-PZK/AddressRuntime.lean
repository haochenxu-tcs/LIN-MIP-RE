import InputDeck
import PlaceRuntime

/-!
## Running each marginal list

The selector is a fixed finite table, independent of the input. Its
instructions request either the identity, the list position, one
coordinate of the input tuple or the incremented low digit. Querying a
coordinate and placing its resulting address both use the costed routines.
-/

noncomputable section
namespace PZK.Input.Index.Budget
open LinearTest Multiply
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8192

inductive Request
  | one | position | coordinate (i : Fin 19) | increment
  deriving DecidableEq, Fintype

def tokenRequest (t : template.Token) : Request :=
  match tokenPort t with
  | none => .position
  | some none => .one
  | some (some i) => if i.val < 2 then .one else .coordinate i

def addRequest (b : Fin 19) (a : Fin 4) : Request :=
  ![.coordinate (pos 0),.coordinate b,.coordinate (pos 0),.one] a

def request : ∀ i : Kind16, Fin (arity i) → Request
  | none, a => tokenRequest (template.queryIndex.symm a).1
  | some none, a => ![.coordinate (pos 0),.one,.increment,.one] a
  | some (some none), a => addRequest (pos 0) a
  | some (some (some b)), a => addRequest (sym (out b)) a

variable (w : Instance) (x : Pos w)

def meaning : Request → Group w
  | .one => 1
  | .position => place w x
  | .coordinate i => (dig w (actual w.E x i : ℕ)).2
  | .increment => (dig w (AddressDigits.digit x 0 + 1)).2

theorem coord_pos (i : Fin 8) : meaning w x (.coordinate (pos i)) =
    (dig w (AddressDigits.digit x i)).2 := by
  rw [meaning,actual_pos,ZMod.natCast_zmod_val]

theorem coord_sym (i : Fin 9) : meaning w x (.coordinate (sym i)) =
    (dig w (letter w.E x i)).2 := by
  rw [meaning,actual_sym,ZMod.natCast_zmod_val]

theorem token_meaning (t : template.Token) :
    meaning w x (tokenRequest t) = (tokenAddress w x t).2 := by
  unfold tokenRequest tokenAddress
  rcases h : tokenPort t with _|(_|i)
  · rfl
  · rfl
  · simp only [port]
    by_cases h0 : i.val = 0
    · rw [if_pos (by omega),dif_pos h0]
      rfl
    rw [dif_neg h0]
    by_cases h1 : i.val = 1
    · rw [if_pos (by omega),dif_pos h1]
      rfl
    rw [if_neg (by omega),dif_neg h1]
    by_cases h2 : i.val < 10
    · rw [dif_pos h2]
      let j : Fin 8 := ⟨i.val-2,by omega⟩
      change meaning w x (.coordinate i) = (dig w (AddressDigits.digit x j)).2
      have hi : i = pos j := Fin.ext (by simp only [pos,j]; omega)
      exact (congrArg (fun v => meaning w x (.coordinate v)) hi).trans (coord_pos w x j)
    · rw [dif_neg h2]
      let j : Fin 9 := ⟨i.val-10,by omega⟩
      change meaning w x (.coordinate i) = (dig w (letter w.E x j)).2
      have hi : i = sym j := Fin.ext (by simp only [sym,j]; omega)
      exact (congrArg (fun v => meaning w x (.coordinate v)) hi).trans (coord_sym w x j)

private theorem four {T : Type} (f g : Fin 4 → T)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3)
    (a : Fin 4) : f a = g a := by
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem add_meaning (c : Pos w → Digit w) (i : Fin 19)
    (h : meaning w x (.coordinate i) = (dig w (c x)).2) (a : Fin 4) :
    meaning w x (addRequest i a) = (addList w c a x).2 :=
  four (fun t => meaning w x (addRequest i t)) (fun t => (addList w c t x).2)
    (coord_pos w x 0) h (coord_pos w x 0) rfl a

theorem request_eq (i : Kind16) (a : Fin (arity i)) :
    meaning w x (request i a) = (explicitName w i a x).2 := by
  rcases i with _|(_|(_|b))
  · exact token_meaning w x _
  · exact four (fun t => meaning w x (request (some none) t))
      (fun t => (explicitName w (some none) t x).2) (coord_pos w x 0) rfl rfl rfl a
  · exact add_meaning w x (fun j => AddressDigits.digit j 0) (pos 0) (coord_pos w x 0) a
  · exact add_meaning w x (fun j => letter w.E j (out b)) (sym (out b)) (coord_sym w x _) a

def coord : Request → Fin 19
  | .coordinate i => i
  | _ => pos 0

def locate (d : Digit w) : Request → Pos w
  | .one => 0
  | .position => x
  | .coordinate _ => AddressDigits.address d
  | .increment => AddressDigits.address (d + 1)

/-- The fixed table branch and the modular addition have a 128-instruction
allowance. A complete coordinate and placement call are charged in every case. -/
def execute (a : Request) : Group w × ℕ :=
  let r := Work.query w.m w.E x.val (coord a).val
  let y := locate w x r.out a
  let v := placeRun w y
  (v.1,r.charge + v.2 + 128*(5200*(w.m+1)+1)^2)

theorem execute_eq (a : Request) : (execute w x a).1 = meaning w x a := by
  simp only [execute,placeRun_eq,Work.query_actual]
  cases a with
  | one => exact AddressGroup.φ_zero _
  | position | coordinate => rfl
  | increment =>
    rw [show coord .increment = pos 0 by rfl,actual_pos w.E x 0,ZMod.natCast_zmod_val]
    rfl

def addressRun (j : ListKey) (i : Fin (Address.count w.m)) : Group w × ℕ :=
  execute w (Fin.cast w.count_eq i) (request j.1 j.2)

theorem addressRun_eq (j : ListKey) (i : Fin (Address.count w.m)) :
    (addressRun w j i).1 = Multiply.addresses w j i :=
  (execute_eq _ _ _).trans (request_eq _ _ _ _)

theorem addressRun_le : ∃ A d : ℕ, ∀ w j i,
    (addressRun w j i).2 ≤ A * (w.m+1)^d := by
  obtain ⟨C,d,h⟩ := placeRun_le
  refine ⟨171000000*5201^2 + C + 128*5201^2,max 4 d,?_⟩
  intro w j i
  let x := Fin.cast w.count_eq i
  let a := request j.1 j.2
  let q := Work.query w.m w.E x.val (coord a).val
  let y := locate w x q.out a
  change q.charge + (placeRun w y).2 + 128*(5200*(w.m+1)+1)^2 ≤ _
  have hq : q.charge ≤ (171000000*5201^2)*(w.m+1)^4 :=
    (Work.query_spec w.bound x (coord a)).2.2.2
  have h₂ : 128*(5200*(w.m+1)+1)^2 ≤ 128*5201^2*(w.m+1)^2 := by
    rw [mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hp : 0 < w.m+1 := Nat.succ_pos _
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add
    (hq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (le_max_left _ _))))
    ((h w y).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (le_max_right _ _)))))
    (h₂.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by omega))))

end PZK.Input.Index.Budget
