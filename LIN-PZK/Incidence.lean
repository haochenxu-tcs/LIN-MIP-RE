import BlockGame
import Projective
import Branches

/-!
# Reading the normalized strategy on each concrete block

The numbered game is pulled back along its question-name equivalences.
The resulting estimates use exactly the original row law and charge the
global singleton once in each block, as in (203)–(204).
-/

noncomputable section
namespace PZK.Blocks
open LinearTest.Game PZK.Labels PZK.Sampling PZK.Operators PZK.Projective PZK.Branches Finset
open scoped Classical BigOperators

variable (G : LCS) (h : ArityFour G)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (S : ReflectionStrategy (game G h) E)

theorem codeWidth (q : Row G) :
    width G q = (game G h).arity (rowCode G q) :=
  congrArg (width G) ((rowCode G).symm_apply_apply q).symm

private theorem pull_port {p q : Row G} (he : p = q) (i : Fin (width G p)) :
    port G q (Fin.cast (congrArg (width G) he) i) = port G p i := by
  subst q
  rfl

theorem codePort (q : Row G) (i : Fin (width G q)) :
    (game G h).port (rowCode G q) (Fin.cast (codeWidth G h q) i) = port G q i :=
  pull_port G ((rowCode G).symm_apply_apply q).symm i

def rowA (q : Row G) (i : Fin (width G q)) : Op E :=
  S.A (rowCode G q) (Fin.cast (codeWidth G h q) i)

private theorem pull_list {n m : ℕ} (he : n = m) (a : Fin m → Op E) :
    (List.finRange n).reverse.map (fun i => a (Fin.cast he i)) =
      (List.finRange m).reverse.map a := by
  subst m
  rfl

theorem rowA_parity (q : Row G) (v : E) :
    ((List.finRange (width G q)).reverse.map (rowA G h S q)).prod v =
      sign (rhs G q) • v := by
  unfold rowA
  rw [pull_list (codeWidth G h q), S.parity]
  have hr : (game G h).rhs (rowCode G q) = rhs G q :=
    congrArg (rhs G) ((rowCode G).symm_apply_apply q)
  rw [hr]
  rfl

def rowLoss (q : Row G) : ℝ := S.loss (rowCode G q)
def blockLoss := delta (Slot G) (rowLoss G h S)
def eta (r : Support G) : ℝ := 4 * Real.sqrt (blockLoss G h S r)
def onBob (T : Op E) : Prop := ∃ j, S.B j = T

variable (r : Support G)

theorem pin_loss : rowLoss G h S none ≤ blockLoss G h S r :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => S.nonneg _)

theorem slot_loss (s : Slot G r) :
    rowLoss G h S (some ⟨r,s⟩) ≤ blockLoss G h S r := by
  unfold blockLoss delta
  exact (single_le_sum (f := fun i : Slot G r => rowLoss G h S (some ⟨r,i⟩))
    (fun _ _ => S.nonneg _) (mem_univ s)).trans (le_add_of_nonneg_left (S.nonneg _))

/-- Restrict (204) to an arbitrary incidence of a block or its singleton. -/
theorem partner (q : Row G) (hl : rowLoss G h S q ≤ blockLoss G h S r)
    (i : Fin (width G q)) :
    Partner (onBob G h S) S.ψ (eta G h S r) (S.B (port G q i)) (rowA G h S q i) := by
  refine ⟨⟨_, rfl⟩, S.bContract _, S.aContract _ _, ?_, ?_⟩
  · rintro _ ⟨j,rfl⟩
    exact S.cross _ _ _
  · have he := S.estimate (rowCode G q) (Fin.cast (codeWidth G h q) i)
    rw [codePort] at he
    exact he.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) (by norm_num))

theorem zero_bound : ‖S.B (pin G) S.ψ - S.ψ‖ ≤ eta G h S r := by
  have he := (partner G h S r none (pin_loss G h S r) (0 : Fin 1)).close
  have hp := rowA_parity G h S none S.ψ
  change ((List.finRange 1).reverse.map (rowA G h S none)).prod S.ψ = sign false • S.ψ at hp
  rw [show List.finRange 1 = [0] by decide] at hp
  simp only [List.reverse_singleton,List.map_singleton,List.prod_singleton,
    sign,Bool.false_eq_true,if_false,one_smul] at hp
  rw [hp] at he
  exact he

def aliceShare (i : Ix G r) : Op E := rowA G h S (some ⟨r,.inl i⟩) (1 : Fin 4)
def bobShare (i : Ix G r) : Op E := S.B (share G r i)
def bobCycle (i : Ix G r) : Op E := S.B (cycle G r i)

theorem share_partner (i : Ix G r) :
    Partner (onBob G h S) S.ψ (eta G h S r) (bobShare G h S r i) (aliceShare G h S r i) :=
  partner G h S r _ (slot_loss G h S r (.inl i)) (1 : Fin 4)

theorem increasing_pair (i j : Ix G r) (hlt : i.val < j.val) :
    ∃ a b, Partner (onBob G h S) S.ψ (eta G h S r) (bobShare G h S r i) a ∧
      Partner (onBob G h S) S.ψ (eta G h S r) (bobShare G h S r j) b ∧
      ∀ v, a (b v) = b (a v) := by
  let s : Slot G r := .inr ⟨(i,j),hlt⟩
  let a := rowA G h S (some ⟨r,s⟩)
  exact ⟨a (0 : Fin 4), a (1 : Fin 4),
    partner G h S r _ (slot_loss G h S r s) (0 : Fin 4),
    partner G h S r _ (slot_loss G h S r s) (1 : Fin 4), S.rowComm _ _ _⟩

theorem pair_partner (i j : Ix G r) (hne : i ≠ j) :
    ∃ a b, Partner (onBob G h S) S.ψ (eta G h S r) (bobShare G h S r i) a ∧
      Partner (onBob G h S) S.ψ (eta G h S r) (bobShare G h S r j) b ∧
      ∀ v, a (b v) = b (a v) := by
  rcases lt_or_gt_of_ne hne with hi|hj
  · exact increasing_pair G h S r i j hi
  · obtain ⟨a,b,ha,hb,hc⟩ := increasing_pair G h S r j i hj
    exact ⟨b,a,hb,ha,fun v => (hc v).symm⟩

local instance index_neZero (G : LCS) (r : Support G) : NeZero (5 * (data G).k r) :=
  ⟨(Nat.mul_pos (by decide : 0 < 5) ((data G).pos r)).ne'⟩

theorem next_add (i : Ix G r) : nextIndex (data G) r i = i + 1 := by
  have hp := (data G).pos r
  have ho : (1 : Ix G r).val = 1 := by
    change 1 % (5 * (data G).k r) = 1
    exact Nat.mod_eq_of_lt (by omega)
  apply Fin.ext
  rw [Fin.val_add, ho]
  unfold nextIndex
  split
  · exact (Nat.mod_eq_of_lt (by assumption)).symm
  · have he : i.val + 1 = 5 * (data G).k r := by omega
    rw [he, Nat.mod_self]

theorem edge (i : Ix G r) :
    CycleRow (onBob G h S) S.ψ (eta G h S r) (S.B (pin G)) (bobCycle G h S r i)
      (bobShare G h S r i) (bobCycle G h S r (i+1))
      (if i.val + 1 = 5*(data G).k r then sign (G.rhs r.val) else 1) := by
  rw [← next_add]
  let s : Slot G r := .inl i
  let q : Row G := some ⟨r,s⟩
  let a : Fin 4 → Op E := rowA G h S q
  have hc := partner G h S r q (slot_loss G h S r s)
  refine ⟨S.bInv _, by split <;> simp, a 0,a 1,a 2,a 3,hc (0 : Fin 4),hc (1 : Fin 4),
    hc (2 : Fin 4),hc (3 : Fin 4),?_⟩
  intro v
  have hp := rowA_parity G h S q v
  change ((List.finRange 4).reverse.map a).prod v = sign (rhs G q) • v at hp
  have hr : sign (rhs G q) =
      (if i.val + 1 = 5*(data G).k r then sign (G.rhs r.val) else 1) := by
    simp only [q,s,rhs]
    split <;> rfl
  rw [show List.finRange 4 = [0,1,2,3] by decide,hr] at hp
  exact hp


/-- The exact reflections for the recovered Alice and Bob measurements.
The share positions on Alice's side are always taken from cycle rows. -/
def block : Block E (5 * (data G).k r) :=
  Block.ofIndexed (A := aliceShare G h S r) (B := bobShare G h S r)
    (W := bobCycle G h S r) (σ := sign (G.rhs r.val)) (Bob := onBob G h S)
    (show 5 * (data G).k r ≤ 20 from Nat.mul_le_mul_left 5 (h r.val))
    (by cases G.rhs r.val <;> simp [sign]) (zero_bound G h S r) (share_partner G h S r)
    (fun _ => S.aInv _ _) (fun _ => S.bInv _) (edge G h S r) (pair_partner G h S r)

theorem block_loss_nonneg : 0 ≤ blockLoss G h S r :=
  (S.nonneg _).trans (pin_loss G h S r)

theorem eta_sq : (block G h S r).η ^ 2 = 16 * blockLoss G h S r := by
  change (4 * Real.sqrt (blockLoss G h S r)) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (block_loss_nonneg G h S r)]
  norm_num

/-- Sum first over the uniform incidence in the original row and then over
the original row law. The bound holds for every choice of the five positions.
The actual decoding takes the five copies of the indicated variable. -/
theorem aggregate (f : ∀ r : Support G, Fin (G.arity r.val) → Fin 5 → Ix G r) :
    (𝔼 t, 𝔼 i, (block G h S (base G t)).rejection (f (base G t) i)) ≤
      256 * C₀ * (𝔼 t, S.loss ((game G h).draw t)) := by
  have hc : 0 ≤ C₀ := by unfold C₀; positivity
  calc
    _ ≤ 𝔼 t, C₀ * blockLoss G h S (base G t) := by
      refine expect_le_expect (s := univ) fun t _ => ?_
      letI : NeZero (G.arity (base G t).val) := ⟨(G.positive _).ne'⟩
      exact expect_le univ_nonempty fun i _ =>
        rejection_bound _ _ (eta_sq G h S (base G t)).le
    _ = C₀ * (𝔼 t, blockLoss G h S (base G t)) := by rw [mul_expect]
    _ ≤ C₀ * (256 * (𝔼 t, S.loss ((game G h).draw t))) :=
      mul_le_mul_of_nonneg_left (draw_loss G h (rowLoss G h S) (fun _ => S.nonneg _)) hc
    _ = _ := by ring

end PZK.Blocks
