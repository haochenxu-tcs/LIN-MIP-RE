import BlockGame
import Extension
import LinearTest.Perfect

/-!
# Lemma 10.3 on the actual finite-dimensional strategy model

Start with the reference library's density-matrix and POVM semantics.
Use the exact zero-loss case of its tracial rounding theorem only on
positive rows. The result satisfies all rows of the new game, including
the global singleton. No surjectivity premise on the original draw is needed.
-/

noncomputable section
namespace PZK.Blocks
open LinearTest LinearTest.Game PZK.Extension PZK.Labels
open scoped Classical
variable {G : LCS} {d : ℕ}

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

private theorem initial_succ {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) :
    initialProduct f (n+1) = f 0 * initialProduct (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [initialProduct]
  | succ n ih =>
    rw [initialProduct, ih, mul_assoc]
    rfl

/-- The two ordered-product conventions agree even on noncommuting inputs. -/
theorem row_product {n : ℕ} (f : Fin n → Mat d) :
    rowProduct f = Measurement.product f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : (fun i => padded f (i+1)) = padded (fun j : Fin n => f j.succ) := by
      funext i
      by_cases hi : i < n
      · simp only [padded, dif_pos hi, dif_pos (Nat.succ_lt_succ hi)]
        rfl
      · simp [padded,hi]
    rw [Measurement.product, ← ih, rowProduct, initial_succ, he]
    simp [rowProduct, padded]

private def signs (G : LCS) (d : ℕ) (r : Support G) : Mat d :=
  Measurement.signed (G.rhs r.val) 1

private theorem source (A : SampledSolution G d) :
    Source (data G) (signs G d) A.R := by
  refine ⟨fun v => ⟨(A.refl v).herm, (A.refl v).sq⟩,
    fun r i j => A.comm r.val r.property i j, ?_⟩
  intro r
  rw [row_product]
  exact A.prod r.val r.property

private def assigned (A : SampledSolution G d) (u : Fin (Fintype.card (Public G))) :=
  extend (data G) A.R (decode G u)

/-- Pairwise commutation and the ordered parity of one signed row. -/
private def Valid {W : Type} (F : W → Mat d) {n : ℕ} (p : Fin n → W) (b : Bool) : Prop :=
  (∀ i j, Commute (F (p i)) (F (p j))) ∧
    Measurement.product (fun i => F (p i)) = Measurement.signed b 1

private theorem valid_four {W : Type} (F : W → Mat d) (p : Fin 4 → W) (b : Bool)
    (hp : F (p 3) = 1)
    (h : Check (F (p 0)) (F (p 1)) (F (p 2)) (Measurement.signed b 1)) :
    Valid F p b := by
  constructor
  · intro i j
    have hz (i : Fin 4) : Commute (F (p i)) (F (p 3)) := by rw [hp]; exact Commute.one_right _
    fin_cases i <;> fin_cases j <;> first
      | exact Commute.refl _
      | exact h.ab
      | exact h.ab.symm
      | exact h.ac
      | exact h.ac.symm
      | exact h.bc
      | exact h.bc.symm
      | exact hz _
      | exact (hz _).symm
  · change F (p 0) * (F (p 1) * (F (p 2) * (F (p 3) * 1))) = _
    rw [hp,mul_one,mul_one,← mul_assoc,h.prod]

private theorem valid_block (A : SampledSolution G d) (r : Support G) (s : Slot G r) :
    Valid (assigned A) (ports G r s) (rhs G (some ⟨r,s⟩)) := by
  have ht := extend_exact (source A)
  apply valid_four
  · rw [last_pin,assigned,decode_pin]
    exact ht.pin
  · cases s with
    | inl i =>
      change Check (assigned A (cycle G r i)) (assigned A (share G r i))
        (assigned A (cycle G r (nextIndex (data G) r i)))
        (Measurement.signed (if i.val+1 = 5*(data G).k r then G.rhs r.val else false) 1)
      unfold assigned
      rw [decode_cycle,decode_cycle,decode_share]
      have hsign : Measurement.signed (if i.val+1 = 5*(data G).k r then G.rhs r.val else false)
          (1 : Mat d) = if i.val+1 = 5*(data G).k r then signs G d r else 1 := by
        split <;> rfl
      rw [hsign]
      exact ht.cycle r i
    | inr p =>
      change Check (assigned A (share G r p.val.1)) (assigned A (share G r p.val.2))
        (assigned A (pair G r p)) 1
      unfold assigned
      rw [decode_share,decode_share,decode_pair]
      exact ht.pair r p.val.1 p.val.2 (fun he => Nat.ne_of_lt p.property (congrArg Fin.val he))

private theorem valid_game (A : SampledSolution G d) (h : ArityFour G)
    (q : Fin (game G h).rows) : Valid (assigned A) ((game G h).port q) ((game G h).rhs q) := by
  obtain ⟨q,rfl⟩ := (rowCode G).surjective q
  apply (transfer G h (fun _ p b => Valid (assigned A) p b) q).mpr
  rcases q with _ | ⟨r,s⟩
  · refine ⟨fun _ _ => Commute.refl _, ?_⟩
    change assigned A (pin G) * 1 = 1
    rw [mul_one,assigned,decode_pin]
    rfl
  · exact valid_block A r s

/-- The extension preserves the local dimension of the source operator solution. -/
def extendedSolution (h : ArityFour G) (A : SampledSolution G d) :
    OperatorSolution (game G h) d where
  R := assigned A
  refl u := by
    have hr := (extend_exact (source A)).refl (decode G u)
    exact ⟨hr.herm,hr.sq⟩
  comm r i j := (valid_game A h r).1 i j
  prod r := (valid_game A h r).2

theorem lemma_10_3 (G : LCS) (h : ArityFour G) (hp : attained G) :
    ∃ d : ℕ, 0 < d ∧ Nonempty (OperatorSolution (game G h) d) := by
  obtain ⟨d, hd, ⟨A⟩⟩ := sampled_of_attained hp
  exact ⟨d,hd,⟨extendedSolution h A⟩⟩

theorem game_attained (G : LCS) (h : ArityFour G) (hp : attained G) : attained (game G h) := by
  obtain ⟨d,hd,⟨A⟩⟩ := lemma_10_3 G h hp
  haveI : NeZero d := ⟨hd.ne'⟩
  exact operator_attained A

end PZK.Blocks
