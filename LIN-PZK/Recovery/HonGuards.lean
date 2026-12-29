import Recovery.HonVisibility
import Recovery.HonLaws

/-! # The internal stabilizer words really fix their bit signs

Conjugation is checked after applying the signed permutation
representation. In general the corresponding elements of the group
algebra tag do not commute before applying that representation.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 185000
namespace LinearTest.Hon
open Draw Test Words BitGame SemidirectProduct ChartsRecovery
open scoped Classical

variable {r k : ℕ} {O J H : Type} [Fintype J] [Fintype H]
  (B : Family r k O J) (i : ℕ) (V : O → Shape r)
  (M p : ℕ) [Fact p.Prime] (f : (B.plan i).HonestTable V M)
  (T : Three → H → Ent (B.plan i) M p)

private theorem tagSquare {G : Type} [Group G] {g : G} (h : g * g = 1) :
    (inr g : Tag.Integral G Three) * inr g = 1 := by rw [← map_mul,h,map_one]

theorem bitOrder_valid : (bitOrder r k J H).Valid B i V M p f T := by
  apply valid_raw
  intro j
  simp only [word,Atom.orient,if_true,mul_one,eval_bit]
  exact tagSquare (square p (action r (B.plan i).m M) ((B.plan i).paint V M f)
    (B.e i j))

theorem bitComm_valid : (bitComm r k J H).Valid B i V M p f T := by
  apply valid_raw
  rintro ⟨j,l⟩
  apply eval_commute
  rw [eval_single,eval_bit,eval_bit]
  exact (diagonal p (action r (B.plan i).m M) ((B.plan i).paint V M f)
    (B.e i j) (B.e i l)).map inr

theorem paint_fixed (j : J) (σ : Shape r)
    (hσ : V ((B.plan i).ty (B.e i j,0)) = σ) (g : Ground r) (x : World r (B.plan i).m M) :
    (B.plan i).paint V M f (B.e i j)
      (action r (B.plan i).m M (word (Atom.orient (ground r)) (guardWord σ g),1)⁻¹ x) =
      (B.plan i).paint V M f (B.e i j) x := by
  subst σ
  let s := V ((B.plan i).ty (B.e i j,0))
  let d := word (Atom.orient (ground r)) (guardWord s g)
  have hd : d ∈ Chart.stabilizer 3 s.v := by
    have hi : d⁻¹ ∈ Chart.stabilizer 3 s.v := by
      rw [show d⁻¹ = _ from eval_guard s g]
      exact (fixedGenerators s g).property
    exact inv_mem_iff.mp hi
  rw [map_inv]
  change Chart.color s.v (f (B.e i j) (coordinate (x.2 * 1))) (Chart.act x.1 d) =
    Chart.color s.v (f (B.e i j) (coordinate x.2)) x.1
  rw [mul_one,Chart.invariant s.v _ _ hd]

theorem guards_valid (σ : J → Shape r) (hσ : ∀ j, V ((B.plan i).ty (B.e i j,0)) = σ j) :
    (guards k H σ).Valid B i V M p f T := by
  apply valid_raw
  rintro ⟨j,g⟩
  apply eval_commute
  rw [eval_ground,eval_bit]
  exact (conjugate p (action r (B.plan i).m M) ((B.plan i).paint V M f)
    _ (B.e i j) (paint_fixed B i V M f j (σ j) (hσ j) g)).map inr

end LinearTest.Hon
