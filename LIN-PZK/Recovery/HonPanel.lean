import LinearTest.BitModule

/-! # Full class-two multiplication tables for the cyclic root pairs

Write X, Y for consecutive root groups. Ordered coordinates (a,b,c)
mean Y(b) X(a) Z(c), with Z in the third matrix position. The cross
term in the product is a b'. This proof works for noncommuting
endomorphism rings and uses the order a b' literally. -/
noncomputable section
namespace LinearTest.Hon.Panel
open BitGame Affine
open scoped Classical

section Matrix
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

abbrev End (K V : Type) [Field K] [AddCommGroup V] [Module K V] := Module.End K V

theorem disjoint (i j k l : Three) (h : j ≠ k) (A B : End K V) :
    block i j A * block k l B = 0 := by
  ext x r
  simp [block,h]

theorem concatenate (i j l : Three) (A B : End K V) :
    block i j A * block j l B = block i l (A*B) := by
  ext x r
  simp [block]

def upper (i j k : Three) (A B C : End K V) : End K (Three → V) :=
  1 + block i j A + block j k B + block i k C

theorem upper_mul (i j k : Three) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (A B C D E F : End K V) :
    upper i j k A B C * upper i j k D E F =
      upper i j k (A+D) (B+E) (C+F+A*E) := by
  simp only [upper,block_add,add_mul,mul_add,one_mul,mul_one,concatenate,
    zero_mul,disjoint _ _ _ _ hij.symm,disjoint _ _ _ _ hjk.symm,disjoint _ _ _ _ hik.symm]
  abel

theorem jump (i j k : Three) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (A B : End K V) :
    (1 + block i j A) * (1 + block j k B) =
      (1 + block i k (A*B)) * (1 + block j k B) * (1 + block i j A) := by
  simp only [add_mul,mul_add,one_mul,mul_one,concatenate,
    zero_mul,disjoint _ _ _ _ hij.symm,disjoint _ _ _ _ hjk.symm,disjoint _ _ _ _ hik.symm]
  abel

theorem normal (i j k : Three) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (A B C : End K V) :
    (1 + block j k B) * (1 + block i j A) * (1 + block i k C) = upper i j k A B C := by
  simp only [upper,add_mul,mul_add,one_mul,mul_one,
    zero_mul,disjoint _ _ _ _ hij.symm,disjoint _ _ _ _ hjk.symm,disjoint _ _ _ _ hik.symm]
  abel

end Matrix

theorem distinct (i : Three) : i ≠ BitGame.next (BitGame.next i) := by
  fin_cases i <;> decide

variable {G X I : Type} [Group G] {p : ℕ} [Fact p.Prime]
  {ρ : G →* Equiv.Perm X}

def bracket {U : Type} [Group U] (a b : U) : U := a*b*a⁻¹*b⁻¹

theorem bracket_eq (i : Three) (A B : Entry p ρ I) :
    (bracket (shear p ρ i A) (shear p ρ (BitGame.next i) B)).val =
      1 + block (K := K p) (V := Double p ρ I) i (BitGame.next (BitGame.next i)) (A*B) := by
  let a := shear p ρ i A
  let b := shear p ρ (BitGame.next i) B
  let c : Module.End (K p) (Space p ρ I) :=
    1 + block (K := K p) (V := Double p ρ I) i (BitGame.next (BitGame.next i)) (A*B)
  have he : a.val * b.val = c * b.val * a.val :=
    jump (K := K p) (V := Double p ρ I) i _ _ (next_ne i) (next_ne _) (distinct i) A B
  change a.val * b.val * (a⁻¹).val * (b⁻¹).val = c
  rw [he,mul_assoc _ a.val,Units.mul_inv,mul_one,mul_assoc,Units.mul_inv,mul_one]

/-- A coefficient from the wide first root, and a scalar coefficient
for the other two. The verifier identifies duplicate names. -/
abbrev Coeff (p : ℕ) (V : Type) := V × ZMod p
abbrev Coord (p : ℕ) (V : Type) := Coeff p V × Coeff p V × Coeff p V

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]

def canonical (i : Three) (a : Coeff p V) : Coeff p V :=
  if i = 0 then (a.1,0) else (0,a.2)

def cross (i : Three) (a b : Coeff p V) : Coeff p V :=
  if BitGame.next i = 0 then (a.2 • b.1,0)
  else if i = 0 then (b.2 • a.1,0) else (0,a.2*b.2)

def mul (i : Three) (x y : Coord p V) : Coord p V :=
  (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2+cross i x.1 y.2.1)

def left (i : Three) (c : Coeff p V) : Coeff p V :=
  if BitGame.next i = 0 then (0,1) else c

def right (i : Three) (c : Coeff p V) : Coeff p V :=
  if BitGame.next i = 0 then c else (0,1)

variable (L : V →ₗ[ZMod p] Entry p ρ I)

def entry (i : Three) (a : Coeff p V) : Entry p ρ I :=
  if i = 0 then L a.1 else a.2 • (1 : Entry p ρ I)

def third (i : Three) (c : Coeff p V) : Entry p ρ I :=
  if BitGame.next i = 0 then L c.1 else entry L i c

theorem entry_add (i : Three) (a b : Coeff p V) :
    entry L i (a+b) = entry L i a + entry L i b := by
  by_cases h : i = 0 <;> simp [entry,h,add_smul]

theorem entry_canonical (i : Three) (a : Coeff p V) :
    entry L i (canonical i a) = entry L i a := by
  by_cases h : i = 0 <;> simp [entry,canonical,h]

theorem third_add (i : Three) (a b : Coeff p V) :
    third L i (a+b) = third L i a + third L i b := by
  by_cases h : BitGame.next i = 0 <;> simp [third,h,entry_add]

theorem third_eq (i : Three) (c : Coeff p V) :
    entry L i (left i c) * entry L (BitGame.next i) (right i c) = third L i c := by
  by_cases h : BitGame.next i = 0
  · have hi : i ≠ 0 := (next_ne i).trans_eq h
    simp [entry,left,right,third,h,hi]
  · simp [entry,left,right,third,h]

theorem third_cross (i : Three) (a b : Coeff p V) :
    third L i (cross i a b) = entry L i a * entry L (BitGame.next i) b := by
  by_cases h : BitGame.next i = 0
  · have hi : i ≠ 0 := (next_ne i).trans_eq h
    simp [entry,cross,third,h,hi,smul_mul_assoc]
  · by_cases hi : i = 0
    · rw [third,if_neg h,cross,if_neg h,if_pos hi,entry,if_pos hi,entry,if_pos hi,entry,if_neg h,map_smul]
      rw [mul_smul_comm,mul_one]
    · simp only [third,h,cross,hi,if_false,entry]
      rw [smul_mul_assoc,one_mul,mul_smul]

def elem (i : Three) (a : Coeff p V) := shear p ρ i (entry L i a)

def panel (i : Three) (x : Coord p V) :=
  elem L (BitGame.next i) x.2.1 * elem L i x.1 *
    bracket (elem L i (left i x.2.2)) (elem L (BitGame.next i) (right i x.2.2))

theorem panel_val (i : Three) (x : Coord p V) :
    (panel L i x).val = upper (K := K p) (V := Double p ρ I) i (BitGame.next i) (BitGame.next (BitGame.next i))
      (entry L i x.1) (entry L (BitGame.next i) x.2.1) (third L i x.2.2) := by
  rw [panel,Units.val_mul,Units.val_mul,elem,elem,elem,elem,bracket_eq,third_eq]
  exact normal (K := K p) (V := Double p ρ I) i _ _ (next_ne i) (next_ne _) (distinct i) _ _ _

theorem panel_mul (i : Three) (x y : Coord p V) :
    panel L i x * panel L i y = panel L i (mul i x y) := by
  apply Units.ext
  rw [Units.val_mul,panel_val,panel_val,panel_val,
    upper_mul _ _ _ (next_ne i) (next_ne _) (distinct i)]
  simp only [mul,entry_add,third_add,third_cross]

end LinearTest.Hon.Panel
