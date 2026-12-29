import LinearTest.Parity
import LinearTest.Extension

/-!
# Simultaneous exact realization of the expanded rows

Every relation in the actual image gives a list of exact commuting triples,
with one choice of shared letters independent of the word. The two extra
block levels in the conclusion are those of the two parity gadgets.
-/

namespace LinearTest.Parity

open Gadgets Words Gadgets.Block

variable {I G : Type*} [Group G]

/-- Every listed occurrence has involutive entries and product one.
`Gadgets.Row.commute_all` supplies all pairwise commutations. -/
def Satisfied (l : List (Triple G)) : Prop :=
  ∀ r ∈ l, Row r.1 r.2.1 r.2.2

private theorem join {l m : List (Triple G)} (hl : Satisfied l) (hm : Satisfied m) :
    Satisfied (l ++ m) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (hl x) (hm x)

private theorem push {l : List (Triple G)} {x y z : G} (r : Row x y z) (h : Satisfied l) :
    Satisfied ((x,y,z) :: l) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact r
  · exact h t ht

private theorem empty : Satisfied ([] : List (Triple G)) := by
  intro r h; cases h

private theorem goodSix {a b c : G} {r : Seven G} (h : SixRows a b c r) :
    Satisfied (six a b c r) :=
  push h.h₁ (push h.h₂ (push h.h₃ (push h.h₄ (push h.h₅ (push h.h₆ empty)))))

private theorem goodShared {a : Letter G} {f : G} (h : PortRows a.x f a.p) :
    Satisfied (shared f a) :=
  push h.factors (push h.mixer (goodSix h.swap))

private theorem goodExpansion {a b c : Letter G} {f : G} {t : Aux G}
    (h : ConjugacyRows a.x b.x c.x f a.p b.p c.p t.slack t.r) :
    Satisfied (expand f a b c t) :=
  join (join (join (goodShared h.aRows) (goodShared h.bRows)) (goodShared h.cRows))
    (push h.commute (goodSix h.cross))

private theorem seven_inv {a b c : G} {r : Seven G} (h : SixRows a b c r) : r.Involutive :=
  ⟨h.h₁.y2, h.h₁.z2, h.h₂.z2, h.h₃.y2, h.h₃.z2, h.h₄.z2, h.h₅.z2⟩

/-- A reflection before adding split letters. -/
structure Ref (G : Type*) [Group G] where
  x : G
  sq : x * x = 1

abbrev Twice (G : Type*) := Block (Block G)

def liftLetter (a : Ref G) : Letter (Twice G) :=
  let h := port_extension a.sq
  ⟨embed a.x, port a.x, h.factors.x2, h.factors.y2, h.factors.z2,
    h.mixer.z2, seven_inv h.swap⟩

/-- The witnesses are involutions even at unused indices at which
the conjugacy need not hold. -/
private theorem invWitness {a b c : G} (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hbc : b * c = c * b) : (witnesses a b c).Involutive := by
  have aa (u : G) : a * (a * u) = u := by rw [← mul_assoc, ha, one_mul]
  have bb (u : G) : b * (b * u) = u := by rw [← mul_assoc, hb, one_mul]
  have cb : c * (b * c) = b := by rw [hbc, ← mul_assoc, hc, one_mul]
  constructor <;> simp only [witnesses, dd, tt, mul_assoc, one_mul, mul_one,
    aa, bb, ha, hb, hc, cb, d_one]

def liftAux (a b c : Ref G) : Aux (Twice G) where
  slack := diag (D b.x c.x)
  hslack := by rw [← map_mul, dd, b.sq, c.sq, d_one, map_one]
  r := witnesses (T a.x a.x) (D b.x 1) (D 1 c.x)
  hr := invWitness (by rw [tt, a.sq, d_one]) (by rw [dd, b.sq, one_mul, d_one])
    (by rw [dd, c.sq, one_mul, d_one]) (by simp only [dd, one_mul, mul_one])

private theorem lift_good (a b c : Ref G) (h : conj a.x b.x = c.x) :
    Satisfied (expand (swap G) (liftLetter a) (liftLetter b) (liftLetter c) (liftAux a b c)) := by
  rw [conj, inv_eq_of_mul_eq_one_right a.sq] at h
  exact goodExpansion (split_extension a.sq b.sq c.sq h)

/-- A choice of the intermediate letters, before applying the two gadgets. -/
structure Native (I G : Type*) [Group G] where
  Y : I → Ref G
  Z : I → Ref G
  X : I → Ref G
  K : I → Ref G
  P : Ref G
  Q : Ref G
  row : ∀ i, Row (X i).x (Y i).x (Z i).x
  comm : ∀ i j, (Y i).x * (Z j).x = (Z j).x * (Y i).x
  first : ∀ i, conj Q.x (Z i).x = (K i).x
  second : ∀ i, conj P.x (K i).x = (X i).x

variable (D₀ : Native I G)

def globalLift : Global I (Twice G) where
  Y i := liftLetter (D₀.Y i)
  Z i := liftLetter (D₀.Z i)
  X i := liftLetter (D₀.X i)
  K i := liftLetter (D₀.K i)
  P := liftLetter D₀.P
  Q := liftLetter D₀.Q
  f := swap G
  hf := (port_extension D₀.P.sq).mixer.y2
  qAux i := liftAux D₀.Q (D₀.Z i) (D₀.K i)
  pAux i := liftAux D₀.P (D₀.K i) (D₀.X i)

def Positions (j : ℕ → Option I) : List I → Prop
  | [] => True
  | i :: t => j t.length = some i ∧ Positions j t

private theorem positions (w t : List I) : Positions (fun n => (w.reverse ++ t)[n]?) w := by
  induction w generalizing t with
  | nil => trivial
  | cons i w ih =>
    rw [List.reverse_cons, List.append_assoc, Positions]
    constructor
    · rw [List.getElem?_append_right (by simp)]
      simp
    · exact ih (i :: t)

def atIndex (Y : I → Ref G) : Option I → Ref G
  | none => ⟨1, one_mul _⟩
  | some i => Y i

def liftPath (j : ℕ → Option I) (u : ℕ → Ref G) : Path (Twice G) where
  v n := liftLetter (u n)
  t n := liftAux (atIndex D₀.Z (j n)) (u n) (u (n+1))

private theorem slack_row (i k : Option I) :
    Row (atIndex D₀.Y i).x (atIndex D₀.Z k).x
      ((atIndex D₀.Y i).x * (atIndex D₀.Z k).x) := by
  let x := (atIndex D₀.Y i).x
  let y := (atIndex D₀.Z k).x
  have h : x * y = y * x := by
    cases i <;> cases k <;> simp [x, y, atIndex, D₀.comm]
  have hxy : x * y * (x * y) = 1 := by
    rw [mul_assoc, ← mul_assoc y, ← h, mul_assoc x y y, (atIndex D₀.Z k).sq,
      mul_one, (atIndex D₀.Y i).sq]
  exact ⟨(atIndex D₀.Y i).sq, (atIndex D₀.Z k).sq, hxy, hxy⟩

def localLift (j : ℕ → Option I) (u v : ℕ → Ref G) : Local (Twice G) where
  p := liftPath D₀ j u
  q := liftPath D₀ j v
  s k n := embed ((atIndex D₀.Y (j n)).x * (atIndex D₀.Z (j k)).x)
  hs k n := ((slack_row D₀ (j n) (j k)).map embed).z2

variable (j : ℕ → Option I) (u v : ℕ → Ref G)

private theorem crossings_good (i : I) (k : ℕ) (hk : j k = some i)
    (w : List I) (hj : Positions j w) :
    Satisfied (crossings (globalLift D₀) (localLift D₀ j u v) (embed (D₀.Z i).x) k w) := by
  induction w with
  | nil => exact empty
  | cons a w ih =>
    rw [crossings]
    apply push _ (ih hj.2)
    change Row (embed (D₀.Y a).x) (embed (D₀.Z i).x)
      (embed ((atIndex D₀.Y (j w.length)).x * (atIndex D₀.Z (j k)).x))
    rw [hj.1, hk]
    exact (slack_row D₀ (some a) (some i)).map embed

private theorem ports_good (w : List I) (hj : Positions j w) :
    Satisfied (ports (globalLift D₀) (localLift D₀ j u v) w) := by
  induction w with
  | nil => exact empty
  | cons i w ih =>
    rw [ports]
    exact join (join (join (join (crossings_good D₀ j u v i w.length hj.1 w hj.2)
      (push ((D₀.row i).map embed) empty)) (lift_good _ _ _ (D₀.first i)))
      (lift_good _ _ _ (D₀.second i))) (ih hj.2)

private theorem steps_good (w : List I) (hj : Positions j w)
    (hu : Chain (fun i => (D₀.Z i).x) (fun n => (u n).x) w) :
    Satisfied (steps (globalLift D₀) (liftPath D₀ j u) w) := by
  induction w with
  | nil => exact empty
  | cons i w ih =>
    rw [steps]
    apply join _ (ih hj.2 hu.2)
    change Satisfied (expand (swap G) (liftLetter (D₀.Z i)) (liftLetter (u w.length))
      (liftLetter (u (w.length + 1)))
      (liftAux (atIndex D₀.Z (j w.length)) (u w.length) (u (w.length+1))))
    rw [hj.1]
    exact lift_good _ _ _ hu.1.symm

theorem rows_good (w : List I) (hj : Positions j w)
    (hu : Chain (fun i => (D₀.Z i).x) (fun n => (u n).x) w)
    (hv : Chain (fun i => (D₀.Z i).x) (fun n => (v n).x) w) :
    Satisfied (rows (globalLift D₀) (localLift D₀ j u v) w) :=
  join (join (ports_good D₀ j u v w hj) (steps_good D₀ j u w hj hu)) (steps_good D₀ j v w hj hv)

private theorem ref_eq {a b : Ref G} (h : a.x = b.x) : a = b := by
  cases a; cases b; congr

theorem rows_for_word (w : List I) (h : word (fun i => (D₀.Z i).x) w = 1) :
    ∃ B, B.p.v 0 = (globalLift D₀).P ∧ B.p.v w.length = (globalLift D₀).P ∧
      B.q.v 0 = (globalLift D₀).Q ∧ B.q.v w.length = (globalLift D₀).Q ∧
      Satisfied (rows (globalLift D₀) B w) := by
  obtain ⟨p, hp, hp', cp, sp⟩ := make_chain _ w _ D₀.P.sq h
  obtain ⟨q, hq, hq', cq, sq⟩ := make_chain _ w _ D₀.Q.sq h
  let U : ℕ → Ref G := fun n => ⟨p n, sp n⟩
  let V : ℕ → Ref G := fun n => ⟨q n, sq n⟩
  refine ⟨localLift D₀ (fun n => (w.reverse ++ [])[n]?) U V, ?_, ?_, ?_, ?_,
    rows_good D₀ _ U V w (positions w []) cp cq⟩
  · exact congrArg liftLetter (ref_eq (a := U 0) (b := D₀.P) hp)
  · exact congrArg liftLetter (ref_eq (a := U w.length) (b := D₀.P) hp')
  · exact congrArg liftLetter (ref_eq (a := V 0) (b := D₀.Q) hq)
  · exact congrArg liftLetter (ref_eq (a := V w.length) (b := D₀.Q) hq')

section Linear

variable {F 𝕜 V : Type*} [Group F] [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (π : F →* (V ≃ₗ[𝕜] V)) (g : I → F) (hg : ∀ i, g i * g i = 1)

/-- The actual shared intermediate letters on the direct sum indexed by F. -/
def nativeModel : Native I ((F → V) ≃ₗ[𝕜] (F → V)) where
  Y i := ⟨copies (π (g i)), (exact_ports π (g i) (hg i)).1⟩
  Z i := ⟨regular (g i), (exact_ports π (g i) (hg i)).2.1⟩
  X i := ⟨copies (π (g i)) * regular (g i), (exact_ports π (g i) (hg i)).2.2.1⟩
  K i := ⟨conj (flipIndex * Words.control π) (regular (g i)),
    (exact_ports π (g i) (hg i)).2.2.2.2.1⟩
  P := ⟨flipIndex, (pair π).1⟩
  Q := ⟨flipIndex * Words.control π, (pair π).2.1⟩
  row i := by
    have h := exact_ports π (g i) (hg i)
    exact ⟨h.2.2.1, h.1, h.2.1, h.2.2.2.1⟩
  comm i k := cross π (g i) (g k)
  first _ := rfl
  second i := (exact_ports π (g i) (hg i)).2.2.2.2.2

include hg in
/-- Simultaneous exact realization of all words trivial in F. The native
action has identical diagonal copies, so a negative identity is preserved.
For finite F and finite-dimensional V this uses four copies of V for each
element of F. No enumeration of the sampled words is needed. -/
theorem simultaneous :
    ∃ A : Global I (Twice ((F → V) ≃ₗ[𝕜] (F → V))),
      (∀ i, (A.Y i).x = embed (copies (π (g i)))) ∧
      ∀ w : List I, word g w = 1 →
        ∃ B : Local (Twice ((F → V) ≃ₗ[𝕜] (F → V))),
          B.p.v 0 = A.P ∧ B.p.v w.length = A.P ∧
          B.q.v 0 = A.Q ∧ B.q.v w.length = A.Q ∧ Satisfied (rows A B w) := by
  refine ⟨globalLift (nativeModel π g hg), fun _ => rfl, ?_⟩
  intro w hw
  apply rows_for_word
  change word (fun i => regular (𝕜 := 𝕜) (V := V) (g i)) w = 1
  rw [word_map, hw, map_one]

end Linear
end LinearTest.Parity
