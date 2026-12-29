import ResampleList
import BlockNames
import LinearTest.BitTable

/-!
# Executable row resampling on LCS games

Numerical tape indices use the least significant digit first, as in
the reference verifier. The executable definitions use only the source
game, Boolean vectors, natural-number arithmetic and lists. The proofs
compare the scores of arbitrary density-matrix and POVM strategies.
-/
namespace PZK.ResampleGame
open LinearTest.Game PZK.Sampling PZK.Blocks PZK.ResampleList Finset
open scoped BigOperators

variable {k : ℕ}

/-- Read a binary tape as its unsigned numerical index. -/
def slot (t : Tape k) : Fin (2^k) :=
  ⟨(BitVec.ofBoolListLE (List.ofFn t)).toNat,
   by simpa using (BitVec.ofBoolListLE (List.ofFn t)).isLt⟩

theorem slot_eq (t : Tape k) : slot t = LinearTest.Flat.bitsEquiv k t := by
  apply (LinearTest.Flat.bitsEquiv k).symm.injective
  rw [Equiv.symm_apply_apply]
  funext i
  change (BitVec.ofBoolListLE (List.ofFn t)).toNat.testBit i.val = t i
  rw [BitVec.testBit_toNat,BitVec.getLsb_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dif_pos i.isLt]
  rfl

variable (G : LCS)

/-- One entry per source tape, including repeated names. -/
def rows : List (Fin G.rows) :=
  List.ofFn (fun i : Fin (2^G.tape) => G.draw (fun j => i.val.testBit j.val))

def initial : Fin G.rows := G.draw (fun _ => false)

/-- The new sampler reads exactly one slot per row query. -/
def game : LCS :=
  { G with tape := ResampleList.bits (rows G)
           draw := fun t => lookup (rows G) (initial G) (slot t).val }

theorem rows_length : (rows G).length = 2^G.tape := List.length_ofFn

theorem rows_mem (r : Fin G.rows) : r ∈ rows G ↔ r ∈ Set.range G.draw := by
  rw [rows,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨LinearTest.Flat.bitsEquiv G.tape t, congrArg G.draw
      (funext (LinearTest.Flat.bitsEquiv_apply t))⟩

theorem initial_mem : initial G ∈ rows G := (rows_mem G _).mpr ⟨_,rfl⟩

theorem distinct_rows : (rows G).dedup.length = Fintype.card (Support G) := by
  have he : ((rows G).toFinset : Set _) = Set.range G.draw :=
    Set.ext fun r => List.mem_toFinset.trans (rows_mem G r)
  rw [← List.card_toFinset,← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.setCongr he)

theorem game_tape :
    (game G).tape = Nat.clog 2 (Fintype.card (Support G)) + 1 := by
  rw [← distinct_rows]
  rfl

theorem support_eq : Set.range (game G).draw = Set.range G.draw := by
  ext r
  rw [← rows_mem G,← ResampleList.support (rows G) (initial G) (initial_mem G)]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨slot t,rfl⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨t,rfl⟩ := (LinearTest.Flat.bitsEquiv _).surjective i
    exact ⟨t,congrArg (fun j : Fin (2 ^ ResampleList.bits (rows G)) => lookup (rows G) (initial G) j.val) (slot_eq t)⟩

theorem support_card :
    Fintype.card (Support (game G)) = Fintype.card (Support G) :=
  Fintype.card_congr (Equiv.setCongr (support_eq G))

theorem source_average (f : Fin G.rows → ℝ) :
    ((rows G).map f).sum / (rows G).length = 𝔼 t, f (G.draw t) := by
  symm
  refine (Fintype.expect_equiv (LinearTest.Flat.bitsEquiv G.tape) _
    (fun i => f (G.draw (fun j => i.val.testBit j.val))) ?_).trans ?_
  · intro t
    exact congrArg f (congrArg G.draw (funext (LinearTest.Flat.bitsEquiv_apply t))).symm
  · rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,rows,List.map_ofFn,List.sum_ofFn,
      List.length_ofFn]
    rfl

theorem slot_average (f : Fin G.rows → ℝ) :
    (𝔼 i : Fin (2 ^ ResampleList.bits (rows G)), f (lookup (rows G) (initial G) i.val)) =
      𝔼 t, f ((game G).draw t) := by
  symm
  apply Fintype.expect_equiv (LinearTest.Flat.bitsEquiv _)
  intro t
  exact congrArg (fun j : Fin (2 ^ ResampleList.bits (rows G)) => f (lookup (rows G) (initial G) j.val)) (slot_eq t)

/-- All original Hilbert spaces and effects are kept, for every strategy
on either game. -/
def transport : Strategy G ≃ Strategy (game G) where
  toFun S := ⟨S.aliceDim,S.bobDim,S.alicePos,S.bobPos,S.state,S.alice,S.bob⟩
  invFun S := ⟨S.aliceDim,S.bobDim,S.alicePos,S.bobPos,S.state,S.alice,S.bob⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem compare_scores (S : Strategy G) :
    (1 - score S) / 2 ≤ 1 - score (transport G S) ∧
    (score S = 1 → score (transport G S) = 1) := by
  let f (r : Fin G.rows) := 1 - rowWin S r
  have hf (r : Fin G.rows) (_ : r ∈ rows G) : 0 ≤ f r := by
    haveI : NeZero (G.arity r) := ⟨(G.positive _).ne'⟩
    exact sub_nonneg.mpr (expect_le univ_nonempty fun _ _ => (win_bounds _ _ _ _).2)
  have h := guarantee (rows G) (initial G) (initial_mem G) f hf
  rw [source_average,slot_average] at h
  have old : (𝔼 t, f (G.draw t)) = 1 - score S := by
    unfold f
    rw [expect_sub_distrib,Fintype.expect_const]
    rfl
  have new : (𝔼 t, f ((game G).draw t)) = 1 - score (transport G S) := by
    unfold f
    rw [expect_sub_distrib,Fintype.expect_const]
    rfl
  rw [old,new] at h
  exact ⟨h.1,fun hw => (sub_eq_zero.mp (h.2 (sub_eq_zero.mpr hw.symm))).symm⟩

theorem perfect : attained G → attained (game G) := by
  rintro ⟨S,hs⟩
  exact ⟨transport G S,(compare_scores G S).2 hs⟩

theorem sound : 1 - value G ≤ 2 * (1 - value (game G)) := by
  have hv : value (game G) ≤ 1 - (1 - value G) / 2 := by
    apply value_le.mpr
    intro T
    obtain ⟨S,rfl⟩ := (transport G).surjective T
    linarith only [(compare_scores G S).1,value_le.mp (le_refl (value G)) S]
  linarith only [hv]


/-- Read the two incidence bits only for a four-variable row. -/
def select (n : ℕ) (hn : 0 < n) (a : Tape 2) : Fin n :=
  if he : n = 4 then Fin.cast he.symm (slot a : Fin 4) else ⟨0,hn⟩

theorem select_mean (n : ℕ) (hn : 0 < n) (hs : n = 1 ∨ n = 4) (f : Fin n → ℝ) :
    (𝔼 a, f (select n hn a)) = 𝔼 i, f i := by
  rcases hs with rfl|rfl
  · have he : (fun i : Fin 1 => f i) = fun _ => f 0 :=
      funext fun i => congrArg f (Subsingleton.elim i 0)
    simp only [select, dif_neg (show ¬(1:ℕ) = 4 by decide), Fintype.expect_const]
    rw [he,Fintype.expect_const]
    rfl
  · apply Fintype.expect_equiv (LinearTest.Flat.bitsEquiv 2)
    intro a
    simp only [select, dif_pos rfl,slot_eq]
    rfl

def divide (n : ℕ) : Tape (n+2) ≃ Tape n × Tape 2 :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

abbrev Trials (G : LCS) := Σ r, Fin (G.arity r)

/-- A single tape produces the entire trial, including a uniform incident
port. Bob's question is obtained by looking up that port. -/
def joint (t : Tape ((game G).tape + 2)) : Trials G :=
  let a := divide (game G).tape t
  let r := (game G).draw a.1
  ⟨r,select (G.arity r) (G.positive r) a.2⟩

theorem joint_mean (hs : ∀ r ∈ Set.range G.draw, G.arity r = 1 ∨ G.arity r = 4)
    (f : Trials G → ℝ) :
    (𝔼 t, f (joint G t)) = 𝔼 t, 𝔼 i, f ⟨(game G).draw t,i⟩ := by
  refine (Fintype.expect_equiv (divide (game G).tape) _
    (fun a => let r := (game G).draw a.1
              f ⟨r,select (G.arity r) (G.positive r) a.2⟩) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ, expect_product]
  refine expect_congr rfl fun t _ => ?_
  have hr : (game G).draw t ∈ Set.range G.draw := by
    rw [← support_eq]
    exact Set.mem_range_self _
  exact select_mean _ (G.positive _) (hs _ hr) (fun i => f ⟨(game G).draw t,i⟩)

/-- Lemma 9.3 with explicit executable samplers and the score comparison on
the original state and measurement families. The arity hypothesis refers
only to rows hit by a tape. -/
theorem lemma_9_3 (hs : ∀ r ∈ Set.range G.draw, G.arity r = 1 ∨ G.arity r = 4) :
    (game G).tape + 2 = Nat.clog 2 (Fintype.card (Support G)) + 3 ∧
    Set.range (game G).draw = Set.range G.draw ∧
    (∀ f : Trials G → ℝ, (𝔼 t, f (joint G t)) =
      𝔼 t, 𝔼 i, f ⟨(game G).draw t,i⟩) ∧
    (∀ S : Strategy G, (1 - score S) / 2 ≤ 1 - score (transport G S) ∧
      (score S = 1 → score (transport G S) = 1)) ∧
    (attained G → attained (game G)) ∧ 1 - value G ≤ 2 * (1 - value (game G)) :=
  ⟨by rw [game_tape],support_eq G,joint_mean G hs,compare_scores G,perfect G,sound G⟩

end PZK.ResampleGame
