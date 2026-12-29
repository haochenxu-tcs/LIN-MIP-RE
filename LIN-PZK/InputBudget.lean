import InputBlock
import InputQuery
import ResampleTime

/-!
# Polynomial enumeration costs before the parity compiler

The raw fair tapes can be enumerated in polynomially many steps, even
before deduplication. Matrix work is counted in fixed-dimension
operations over the residue ring. Factor search includes every
comparison with the forbidden list. The coordinate table uses the
bit-weighted arithmetic register charges of InputQuery.
-/
noncomputable section

namespace PZK.Binary.Bounded

theorem scalar (a : ℕ) : Bounded (fun _ => a) := ⟨a,0,fun x => by simp⟩

theorem below {f g : Word → ℕ} (h : Bounded f) (hle : ∀ x, g x ≤ f x) :
    Bounded g := by
  obtain ⟨C,d,h⟩ := h
  exact ⟨C,d,fun x => (hle x).trans (h x)⟩

theorem mul {f g : Word → ℕ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun x => f x * g x) := by
  obtain ⟨C,d,hf⟩ := hf
  obtain ⟨K,e,hg⟩ := hg
  refine ⟨C*K,d+e,fun x => ?_⟩
  rw [pow_add]
  exact (Nat.mul_le_mul (hf x) (hg x)).trans_eq (by ring)

theorem pow {f : Word → ℕ} (h : Bounded f) (a : ℕ) :
    Bounded (fun x => (f x)^a) := by
  obtain ⟨C,d,h⟩ := h
  refine ⟨C^a,d*a,fun x => ?_⟩
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (h x) _

end PZK.Binary.Bounded

namespace PZK.Input.Index.Budget
open LinearTest LinearTest.Parity Finset PZK.Binary Multiply SparseOp
open Transducer Nat.Partrec
open scoped Classical BigOperators
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8192
set_option Elab.async false
local instance : Fintype template.Token := template.finite_token

variable (w : Instance)

def products : List (Group w × Group w × Group w) :=
  (enum w).flatMap fun g => (enum w).map fun h => (g,h,g*h)

def generators : List Generator := List.ofFn (Fintype.equivFin Generator).symm

def anchors : List (Generator × Group w) := generators.map fun b => (b,gen w b)

theorem product_spec (g h u : Group w) :
    (g,h,u) ∈ products w ↔ u = g*h := by
  constructor
  · intro ht
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp ht
    obtain ⟨b,_,hb⟩ := List.mem_map.mp ha
    cases hb
    rfl
  · rintro rfl
    exact List.mem_flatMap.mpr ⟨g,all w g,List.mem_map.mpr ⟨h,all w h,rfl⟩⟩

theorem products_length : (products w).length = (168 * Address.count w.m)^2 := by
  have h (s : List (Group w)) :
      (s.flatMap fun g => (enum w).map fun h => (g,h,g*h)).length =
        s.length * (enum w).length := by
    induction s with
    | nil => simp
    | cons a s ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
        Nat.succ_mul,add_comm]
  rw [products,h,enum_length,sq]

theorem anchor_spec (b : Generator) (g : Group w) : (b,g) ∈ anchors w ↔ g = gen w b := by
  constructor
  · intro ht
    obtain ⟨a,_,ha⟩ := List.mem_map.mp ht
    cases ha
    rfl
  · rintro rfl
    exact List.mem_map.mpr ⟨b,List.mem_ofFn.mpr ((Fintype.equivFin Generator).symm.surjective b),rfl⟩

theorem anchors_length : (anchors w).length = Fintype.card Generator := by
  rw [anchors,List.length_map,generators,List.length_ofFn]

def search (j : ListKey) := SparseMatch.run (enum w) (addresses w j) (Address.count w.m)

theorem search_spec (j : ListKey) (i : Fin (Address.count w.m)) :
    (search w j).1.reverse[i.val]? = some (factors w j i,addresses w j i * factors w j i) :=
  SparseMatch.run_index (enum w) (addresses w j) i

def factorWork := ∑ j, (search w j).2

theorem factorWork_le : factorWork w ≤ Fintype.card ListKey *
    (336*(Address.count w.m)^3 + 2*(Address.count w.m)^2 + Address.count w.m) := by
  refine (sum_le_sum (s := univ) (fun j _ => SparseMatch.cubic_charge (enum w)
    (addresses w j) (enum_length w))).trans ?_
  simp

def coordinateWork := ∑ j : Pos w, ∑ a : Fin 19, (Work.query w.m w.E j.val a.val).charge

theorem coordinateWork_le : coordinateWork w ≤
    Address.count w.m * (19 * ((171000000*5201^2)*(w.m+1)^4)) := by
  refine (sum_le_sum (s := univ) (fun j : Pos w => fun _ =>
    sum_le_sum (s := univ) (fun a : Fin 19 => fun _ =>
      (Work.query_spec w.bound j a).2.2.2))).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,w.count_eq]
  exact le_rfl

variable {H : Type} {p L s : ℕ} [Fact p.Prime] (D : Block H p L s)

def overhead (s : ℕ) := s + Deck.extra Generator ListKey + width*101 + 6

theorem tapes : 2^(D.suite.t w) =
    2^overhead s * ((Address.count w.m)^2 * w.L) := by
  change 2^(s + ((Deck.extra Generator ListKey + depth w) +
    (random w + width*101) + 1) + 1) = _
  rw [Address.count,Instance.L,Address.side,← pow_mul,← pow_add,← pow_add]
  unfold depth random overhead
  congr 1
  omega

theorem letters (H : Type) [Fintype H] :
    Fintype.card (IndexedTape.Letter Key (Group w) H) =
      Fintype.card (Draw.Ground 8) + 168 * Address.count w.m +
        (Fintype.card (IndexedTape.Key Key) + Fintype.card (BitGame.Three × H)) + 1 := by
  simp only [Fintype.card_option,Fintype.card_sum,AddressGroup.card_E]

variable (c : Code)

theorem size_bound : Bounded (fun x => (instanceOfCode c x).m+1) := by
  refine ⟨3*sizeOf c + 74,1,fun x => ?_⟩
  simp only [instanceOfCode,pow_one]
  nlinarith

theorem N_bound : Bounded (fun x => Address.count (instanceOfCode c x).m) :=
  ((size_bound c).scale 1024).below (fun _ => Work.count_upper _)

theorem L_bound : Bounded (fun x => (instanceOfCode c x).L) := by
  refine (N_bound c).below (fun x => ?_)
  rw [(instanceOfCode c x).count_eq]
  exact Nat.le_self_pow (by decide) _

theorem tape_bound : Bounded (fun x => 2^(D.suite.t (instanceOfCode c x))) :=
  ((((N_bound c).pow 2).mul (L_bound c)).scale (2^overhead s)).below
    (fun _ => (tapes _ D).le)

theorem alphabet_bound (H : Type) [Fintype H] : Bounded (fun x =>
    Fintype.card (IndexedTape.Letter Key (Group (instanceOfCode c x)) H)) := by
  simp only [letters]
  exact (((Bounded.scalar _).add ((N_bound c).scale 168)).add (Bounded.scalar _)).add
    (Bounded.scalar 1)

theorem candidate_bound : Bounded (fun x =>
    Fintype.card (AddressGroup.Candidate (Address.level (instanceOfCode c x).m+1))) := by
  refine (( (L_bound c).scale 2).pow 9).below (fun x => ?_)
  rw [Fintype.card_fin,pow_succ' 2 (Address.level (instanceOfCode c x).m)]
  exact le_rfl

theorem factor_bound : Bounded (fun x => factorWork (instanceOfCode c x)) :=
  (((((N_bound c).pow 3).scale 336).add (((N_bound c).pow 2).scale 2)).add
    (N_bound c) |>.scale (Fintype.card ListKey)).below (fun _ => factorWork_le _)

theorem coordinate_bound : Bounded (fun x => coordinateWork (instanceOfCode c x)) :=
  ((N_bound c).mul ((((size_bound c).pow 4).scale (171000000*5201^2)).scale 19)).below
    (fun _ => coordinateWork_le _)

theorem product_bound : Bounded (fun x => (products (instanceOfCode c x)).length) :=
  (((N_bound c).scale 168).pow 2).below (fun _ => (products_length _).le)

theorem anchor_bound : Bounded (fun x => (anchors (instanceOfCode c x)).length) :=
  (Bounded.scalar (Fintype.card Generator)).below (fun _ => (anchors_length _).le)

/-- Number of determinant tests, group table entries, generator reductions,
greedy group operations and comparisons. The cost of the 19 coordinates
per position is charged separately in arithmetic bit operations. -/
def groupWork :=
  Fintype.card (AddressGroup.Candidate (Address.level w.m+1)) +
    (products w).length + (anchors w).length + factorWork w

theorem group_bound : Bounded (fun x => groupWork (instanceOfCode c x)) :=
  (((candidate_bound c).add (product_bound c)).add (anchor_bound c)).add (factor_bound c)

/-- One direct list scan suffices to identify a group element's slot. -/
theorem slot_scan (g : Group w) :
    (AddressGroup.rank (Address.level w.m+1) g).val = (enum w).idxOf g ∧
      (enum w).idxOf g < 168 * Address.count w.m :=
  ⟨rfl,(List.idxOf_lt_length_iff.mpr (all w g)).trans_eq (enum_length w)⟩

def oldTable := TestResample.table (D.tests w)

theorem table_bound : Bounded (fun x => (oldTable (instanceOfCode c x) D).length) := by
  refine (tape_bound D c).below (fun x => ?_)
  rw [oldTable,TestResample.table,List.length_ofFn]
  exact le_rfl

def lookup (charge : ℕ) (z : Bits (Nat.clog 2 (TestResample.m (D.tests w)) + 1)) :=
  ResampleList.timed charge (oldTable w D) (TestResample.first (D.tests w))
    (TestResample.slotsEquiv (D.tests w) z).val

theorem lookup_spec (charge : ℕ) (z) :
    (lookup w D charge z).1 = TestResample.compact (D.tests w) z ∧
    (lookup w D charge z).2 ≤ ResampleList.clock (oldTable w D).length charge :=
  ⟨ResampleList.timed_eq _ _ _ _,(ResampleList.timed_le charge (oldTable w D) _
    _ (TestResample.slotsEquiv (D.tests w) z).isLt).trans (Nat.le_add_left _ _)⟩

/-- The charge for comparing or copying two tests can be any polynomial
bound. This includes the unary table implementation of resampling, even
when assembly starts with all original tapes and no support list. -/
theorem lookup_bound {charge : PZK.Word → ℕ} (h : Bounded charge) :
    ∃ C d : ℕ, ∀ (x : PZK.Word) z,
      (lookup (instanceOfCode c x) D (charge x) z).2 ≤ C*(x.length+1)^d := by
  obtain ⟨C,d,hb⟩ := ResampleList.clock_bounded (table_bound D c) h
  exact ⟨C,d,fun x z => (lookup_spec _ _ _ z).2.trans (hb x)⟩

end PZK.Input.Index.Budget
