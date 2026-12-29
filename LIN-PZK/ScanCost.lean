import ScanGame
import ScanDigits
import Plans
import Complexity

/-!
# Binary running time of direct sampling

The source routine supplies the row word, up to four label words, the arity
and the right-hand side. The low eight tape bits complete the key. The
arithmetic below consumes the digit strings directly. Interpreting a result
as a natural number in `outRecord` specifies its meaning.
-/
namespace PZK.ScanGame
open LinearTest.Canon PZK.Binary Finset

variable (S : Sampler) (j : ℕ)

def planKey : Key :=
  (⟨S.ar (j/256),Nat.lt_succ_of_le (S.ar_le _)⟩,
    S.rhs (j/256),⟨j%256,Nat.mod_lt _ (by decide)⟩)

def rowBits : B := ScanDigits.bits (S.name (j/256))

def labelBits (i : Fin 4) : B :=
  if i.val < S.ar (j/256) then ScanDigits.bits (S.label (j/256) i.val) else []

def calculate (i : Binary.Field) : Run :=
  calcBits (rowBits S j) (labelBits S j) (field (tableAt plans (planKey S j)) i)

def outRecord : Record :=
  let p := tableAt plans (planKey S j)
  ⟨val (calculate S j none).out,fun i => val (calculate S j (some i)).out,p.single,p.rhs⟩

theorem label_val (i : Fin 4) :
    val (labelBits S j i) =
      if i.val < S.ar (j/256) then ScanDigits.encode (S.label (j/256) i.val) else 0 := by
  unfold labelBits
  split
  · exact ScanDigits.bits_val _
  · rfl

theorem outRecord_eq : outRecord S j = sample S ScanDigits.encode plans j := by
  simp only [outRecord,calculate,calcBits_correct,rowBits,ScanDigits.bits_val,label_val]
  rfl

/-- Input symbol handling and unary runs of ones are charged linearly in
the emitted bits. The fixed key and Boolean flags take constant work. -/
def cost : ℕ :=
  (16 + 4 * ((rowBits S j).length + ∑ i, (labelBits S j i).length)) +
    ∑ i, (calculate S j i).ticks

private theorem input_bound (a c n : ℕ) (v : List ℕ)
    (hl : v.length ≤ c*(n+1)) (ha : ∀ x ∈ v, x < a) :
    (ScanDigits.bits v).length ≤ ((a+1)*c+1)*(n+1) := by
  refine (ScanDigits.bits_length v ha).trans ?_
  rw [add_mul ((a+1)*c),one_mul,mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hl) (Nat.succ_pos _)

private theorem all_fields (T : Table) (k : Key) (r : B) (l : Fin 4 → B) (m : ℕ)
    (hm : 1 ≤ m) (hr : r.length ≤ m) (hl : ∀ i, (l i).length ≤ m) :
    (∀ i, (calcBits r l (field (tableAt T k) i)).out.length ≤ budgetCoeff T * m) ∧
    (∑ i, (calcBits r l (field (tableAt T k) i)).ticks) ≤ budgetCoeff T * m^2 := by
  let f (u : Key) (i : Binary.Field) := coeff (field (tableAt T u) i)
  have hle : (∑ i, f k i) ≤ budgetCoeff T := by
    unfold budgetCoeff
    exact (single_le_sum (f := fun u => ∑ i, f u i) (fun _ _ => Nat.zero_le _)
      (mem_univ k)).trans (Nat.le_add_left _ _)
  have he (i) := calcBits_fits hm r l hr hl (field (tableAt T k) i)
  constructor
  · intro i
    refine (he i).1.trans (Nat.mul_le_mul_right _ ?_)
    exact (single_le_sum (f := f k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hle
  · refine le_trans ?_ (Nat.mul_le_mul_right _ hle)
    rw [sum_mul]
    exact sum_le_sum fun i _ => (he i).2

private theorem scales (M w n : ℕ) :
    M*(w*(n+1)) ≤ (16+20*w + M*w^2)*(n+1) ∧
      (16+4*(w*(n+1) + 4*(w*(n+1)))) + M*(w*(n+1))^2 ≤
        (16+20*w + M*w^2)*(n+1)^2 := by
  constructor
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left M
      (Nat.le_self_pow (by decide : 2 ≠ 0) w)).trans (Nat.le_add_left _ _))
  · rw [add_mul (16+20*w),mul_pow w,← mul_assoc M]
    apply Nat.add_le_add_right
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) (n+1)))
    rw [add_mul 16]
    apply Nat.add_le_add
    · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    · exact le_of_eq (by ring)

theorem costed (c a : ℕ) : ∃ K : ℕ, ∀ (S : Sampler) (n j : ℕ),
    (S.name (j/256)).length ≤ c*(n+1) →
    (∀ x ∈ S.name (j/256), x < a) →
    (∀ i : Fin 4, (S.label (j/256) i.val).length ≤ c*(n+1) ∧
      ∀ x ∈ S.label (j/256) i.val, x < a) →
    (sample S ScanDigits.encode plans j).name.size ≤ K*(n+1) ∧
    (∀ i, ((sample S ScanDigits.encode plans j).label i).size ≤ K*(n+1)) ∧
      cost S j ≤ K*(n+1)^2 := by
  let w := (a+1)*c+1
  refine ⟨16+20*w + budgetCoeff plans*w^2,fun S n j hlen hrow hlabel => ?_⟩
  let m := w*(n+1)
  have hw : 1 ≤ w := Nat.succ_pos _
  have hm : 1 ≤ m := Nat.mul_pos hw (Nat.succ_pos _)
  have hr : (rowBits S j).length ≤ m := input_bound a c n _ hlen hrow
  have hl (i : Fin 4) : (labelBits S j i).length ≤ m := by
    unfold labelBits
    split
    · exact input_bound a c n _ (hlabel i).1 (hlabel i).2
    · exact Nat.zero_le _
  have hf := all_fields plans (planKey S j) _ _ m hm hr hl
  have hs := scales (budgetCoeff plans) w n
  have hsize (i) : (val (calculate S j i).out).size ≤ (16+20*w+budgetCoeff plans*w^2)*(n+1) :=
    (size_val _).trans ((hf.1 i).trans hs.1)
  rw [← outRecord_eq]
  refine ⟨hsize none,fun i => hsize (some i),?_⟩
  have hsum : (∑ i, (labelBits S j i).length) ≤ 4*m := by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul _ _ m (fun i _ => hl i)
  exact (Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add hr hsum)) _) hf.2).trans hs.2

end PZK.ScanGame
