import InputWork

/-! Polynomial register cost for every external coordinate of the local tuple.
This includes the sampled position and the encoded symbol, each in radix L. -/

namespace PZK.Input.Work
open PZK.Address

private theorem small (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

theorem frame_width (out n : ℕ) (args : List ℕ) (calls : List Run) :
    out.size ≤ (frame out n args calls).width := by
  induction calls with
  | nil => exact le_max_left _ _
  | cons r rs ih => exact ih.trans (le_max_right _ _)

private def idx (a : ℕ) := if a < 10 then a-2 else a-10

private theorem idx_bound {a : ℕ} (ha : a < 19) : idx a ≤ 8 := by
  unfold idx
  split <;> omega

def project (L E j s a : ℕ) : Run :=
  let k := idx a
  let b := power L k
  let x := if a < 10 then j else s
  let q := x / b.out
  let d := q % L
  frame (if a = 0 then E else if a = 1 then L else d)
    24 [L,E,j,s,a,k,x,q,d,10,2,1,0] [b]

theorem project_out_width (L E j s a : ℕ) :
    (project L E j s a).out.size ≤ (project L E j s a).width := by
  unfold project
  exact frame_width _ _ _ _

theorem project_eq (L E j a : ℕ) :
    (project L E j (symbol L E j) a).out = actualNat L E j a := by
  simp only [project,idx,frame,power_eq,actualNat,symbolDigitNat,Message.digit]
  split_ifs <;> rfl

theorem project_steps (L E j s : ℕ) {a : ℕ} (ha : a < 19) :
    (project L E j s a).steps ≤ 70 := by
  simp only [project,frame,List.foldr_cons,List.foldr_nil]
  have := idx_bound ha
  have := power_steps L (idx a)
  omega

theorem project_width {m E j s a : ℕ} (hE : E < 2^m) (hj : j < count m)
    (hs : s < 2 * count m) (ha : a < 19) :
    (project (side m) E j s a).width ≤ 2100*(m+1) := by
  have hl : (side m).size ≤ m+2 := by
    rw [side,Nat.size_pow]
    have := level_upper m
    omega
  have hN := count_upper m
  have he := Nat.size_le.mpr hE
  have hj' := small j
  have hs' := small s
  have ha' := small a
  have hk := idx_bound ha
  have hk' := small (idx a)
  have hp : (power (side m) (idx a)).width ≤ (m+3)*9 :=
    (power_width _ _).trans (Nat.mul_le_mul (by omega) (by omega))
  let x := if a < 10 then j else s
  let q := x / (power (side m) (idx a)).out
  let d := q % side m
  have hx : x.size ≤ 2048*(m+1) := by unfold x; split <;> omega
  have hq : q.size ≤ x.size := Nat.size_le_size (Nat.div_le_self _ _)
  have hd : d.size ≤ q.size := Nat.size_le_size (Nat.mod_le _ _)
  have hout : (if a = 0 then E else if a = 1 then side m else d).size ≤ 2048*(m+1) := by
    split_ifs <;> omega
  have h10 := small 10
  have h2 := small 2
  have h1 := small 1
  simp only [project,frame,List.foldr_cons,List.foldr_nil,max_le_iff,Nat.size_zero]
  change (power (side m) (idx a)).width ≤ _ ∧
    (if a = 0 then E else if a = 1 then side m else d).size ≤ _ ∧
    (side m).size ≤ _ ∧ E.size ≤ _ ∧ j.size ≤ _ ∧ s.size ≤ _ ∧ a.size ≤ _ ∧
    (idx a).size ≤ _ ∧ x.size ≤ _ ∧ q.size ≤ _ ∧ d.size ≤ _ ∧ _
  omega

/-- Every call is total. The projection bound only needs the 19 legal inputs. -/
def query (m E j a : ℕ) : Run :=
  let L := param m 1
  let v := compute m E j
  let y := project L.out E j v.out a
  frame y.out 8 [m,1,E,j,a] [L,v,y]

theorem query_eq (m E j a : ℕ) :
    (query m E j a).out = actualNat (side m) E j a := by
  simp only [query,frame,param_side,compute_eq,project_eq]

theorem query_actual (m E : ℕ) (j : Fin ((side m)^8)) (a : Fin 19) :
    (query m E j.val a.val).out = actual E j a :=
  (query_eq m E j.val a.val).trans (actualNat_eq E j a)

theorem query_steps (m E j : ℕ) {a : ℕ} (ha : a < 19) :
    (query m E j a).steps ≤ 171000000*(m+1)^2 := by
  have h1 := param_steps m (f:=1) (by decide)
  have h2 := compute_steps m E j
  have h3 := project_steps (param m 1).out E j (compute m E j).out ha
  have h0 : 1 ≤ (m+1)^2 := Nat.pow_pos (by omega)
  simp only [query,frame,List.foldr_cons,List.foldr_nil]
  omega

theorem query_width {m E j a : ℕ} (hE : E < 2^m) (hj : j < count m) (ha : a < 19) :
    (query m E j a).width ≤ 5200*(m+1) := by
  have hs : (compute m E j).out < 2 * count m := by
    simp only [compute,frame,param_count]
    exact evalN_lt (by omega) E j
  have h1 := param_width m (f:=1) (by decide)
  have h2 := compute_width hE hj
  have h3 := project_width hE hj hs ha
  have h4 := project_out_width (side m) E j (compute m E j).out a
  have hN := count_upper m
  have hm := small m
  have he := Nat.size_le.mpr hE
  have hj' := small j
  have ha' := small a
  have hu := small 1
  simp only [query,frame,List.foldr_cons,List.foldr_nil,max_le_iff,param_side]
  omega

/-- Each register instruction is charged the square of one plus the largest
bit length encountered. This aggregate counts the scans and all arithmetic
in one query, including the prime search even if its result could be cached. -/
theorem query_polynomial {m E j a : ℕ} (hE : E < 2^m) (hj : j < count m) (ha : a < 19) :
    (query m E j a).charge ≤ (171000000*5201^2)*(m+1)^4 := by
  have hw : (query m E j a).width + 1 ≤ 5201*(m+1) := by
    have := query_width hE hj ha
    omega
  apply (Nat.mul_le_mul (query_steps m E j ha) (Nat.pow_le_pow_left hw 2)).trans
  exact le_of_eq (by ring)

theorem query_spec {m E : ℕ} (hE : E < 2^m) (j : Fin ((side m)^8)) (a : Fin 19) :
    (query m E j.val a.val).out = actual E j a ∧
    (query m E j.val a.val).steps ≤ 171000000*(m+1)^2 ∧
    (query m E j.val a.val).width ≤ 5200*(m+1) ∧
    (query m E j.val a.val).charge ≤ (171000000*5201^2)*(m+1)^4 := by
  have hj : j.val < count m := j.isLt.trans_eq (count_eq m).symm
  exact ⟨query_actual m E j a,query_steps _ _ _ a.isLt,query_width hE hj a.isLt,
    query_polynomial hE hj a.isLt⟩

end PZK.Input.Work
