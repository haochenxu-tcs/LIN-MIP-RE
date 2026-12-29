import Advance.ExpandAll
import Recovery.HonAgreement

/-! Transfer countably many additional approximate equalities on the
cover to every sequence of retained components, even when their relative
masses go to zero. -/
noncomputable section
set_option maxHeartbeats 450000
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp Panel Finset
open scoped Classical Topology BigOperators

variable {G I : Type} [Group G] [Fintype I] {a : I → G} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    (T : Tower a h X l) (f : ℕ → ℕ) (A : ∀ n, (T.S (f n)).Cell)

abbrev Cell := fun n => (T.S (f n)).Space (A n)
def onCell (n : ℕ) := (T.S (f n)).action (A n)

theorem onCell_acts (hf : Tendsto f atTop l) :
    ∀ g k, Close atTop (fun n => onCell T f A n g * onCell T f A n k)
      (fun n => onCell T f A n (g*k)) := by
  intro g k
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hf.eventually (T.mult g k δ hδ)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Hamming.invariant.nonneg _ _)]
  exact hn (A n)

variable {T f}
def Compared (s t : ∀ i, Perm (X i)) : Prop :=
  Tendsto (fun n => density {y : Cell T f A n | s (f n) y.val ≠ t (f n) y.val}) atTop (𝓝 0)

variable {A}
theorem compared (hf : Tendsto f atTop l) {s t : ∀ i, Perm (X i)}
    (ht : T.Tracks (fun i => mismatch (s i) (t i))) : Compared A s t := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hf.eventually (ht δ hδ)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (density_nonneg _)]
  have he := hn (A n)
  unfold mean at he
  rw [mismatch_mean _ _ (Subtype.val : Cell T f A n → X (f n))] at he
  exact he

variable {s t u : ∀ i, Perm (X i)}
theorem Compared.symm (e : Compared A s t) : Compared A t s := by
  apply Tendsto.congr' _ e
  filter_upwards with n
  congr 1
  ext
  exact ne_comm

theorem Compared.trans (e : Compared A s t) (d : Compared A t u) : Compared A s u := by
  have ed := e.add d
  rw [add_zero] at ed
  refine squeeze_zero (fun _ => density_nonneg _) ?_ ed
  intro n
  apply density_union_bound
  intro x hx
  exact or_iff_not_imp_left.mpr fun hh => fun hu => hx ((not_not.mp hh).trans hu)

theorem Compared.close {g k : G}
    (e : Compared A (fun i => (T.S i).π g) (fun i => (T.S i).π k)) :
    Close atTop (fun n => onCell T f A n g) (fun n => onCell T f A n k) := by
  apply Tendsto.congr' _ e
  filter_upwards with n
  apply congrArg density
  ext x
  exact not_congr (Subtype.ext_iff (a1 := onCell T f A n g x) (a2 := onCell T f A n k x)).symm

variable (T)
structure Retains (σ : ∀ i, G → Perm (X i)) : Prop where
  edit : ∀ g, T.Tracks (fun i => mismatch (σ i g) ((T.S i).π g))
  equal : ∀ g k, Close l (fun i => σ i g) (fun i => σ i k) →
    T.Tracks (fun i => mismatch (σ i g) (σ i k))

variable {T} {σ : ∀ i, G → Perm (X i)}

theorem Retains.close (hT : Retains T σ) (hf : Tendsto f atTop l) {g k : G}
    (e : Close l (fun i => σ i g) (fun i => σ i k)) :
    Close atTop (fun n => onCell T f A n g) (fun n => onCell T f A n k) :=
  Compared.close (((compared hf (hT.edit g)).symm.trans
    (compared hf (hT.equal g k e))).trans (compared hf (hT.edit k)))

end LinearTest.Hon.FiniteImage
