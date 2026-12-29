import Advance.QuotRestrict
import Advance.ExpandCenter

/-! # Pull the central-square relations through the edits to every
expanding component sequence, including sets of vanishing relative size. -/
noncomputable section
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Hamming
open scoped Classical Topology BigOperators

variable {G I J : Type} [Group G] [Fintype I] {a : I → G} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {f : ℕ → ℕ} (A : ∀ n, (T.S (f n)).Cell)
    {σ : ∀ i, G → Perm (X i)}

theorem Retains.square (hT : Retains T σ) (hf : Tendsto f atTop l)
    (hσ : Model σ l) {g : G} (e : Close l (fun i => σ i g * σ i g) (fun _ => 1)) :
    Close atTop (fun n => onCell T f A n g * onCell T f A n g) (fun _ => 1) := by
  have hm : Model (onCell T f A) atTop := onCell_acts T f A hf
  have he := (hσ g g).symm.trans (e.trans hσ.one.symm)
  have ht : Close atTop (fun n => onCell T f A n (g*g)) (fun n => onCell T f A n 1) :=
    hT.close hf he
  exact (hm _ _).trans (ht.trans hm.one)

theorem Retains.central (hT : Retains T σ) (hf : Tendsto f atTop l)
    (hσ : Model σ l) {g k : G} (e : Centralizes l (fun i => σ i g) (fun i => σ i k)) :
    Centralizes atTop (fun n => onCell T f A n g) (fun n => onCell T f A n k) := by
  have hm : Model (onCell T f A) atTop := onCell_acts T f A hf
  have he := (hσ g k).symm.trans (Close.trans e (hσ k g))
  have ht : Close atTop (fun n => onCell T f A n (g*k)) (fun n => onCell T f A n (k*g)) :=
    hT.close hf he
  exact (hm _ _).trans (ht.trans (hm _ _).symm)

theorem Retains.marks [Countable G] (hT : Retains T σ) (hf : Tendsto f atTop l)
    (hσ : Model σ l) (hp : RelativeT.Property G ⊤) (hh : 0 < h)
    (ha : Subgroup.closure (Set.range a) = ⊤) (Z : J → G)
    (u : ∀ i, J → Perm (X i))
    (hu : ∀ j, Close l (fun i => σ i (Z j)) (fun i => u i j))
    (he : ∀ j, T.Tracks (fun i => mismatch (σ i (Z j)) (u i j)))
    (hz : ∀ j, Close l (fun i => u i j * u i j) (fun _ => 1))
    (hc : ∀ j k, Centralizes l (fun i => u i j) (fun i => σ i (a k))) :
    ∃ (δ : ℕ → ℝ) (M : ∀ n, Marks J I (Cell T f A n) (onCell T f A n ∘ a) (δ n)),
      (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ j, Tendsto (fun n => density {x : Cell T f A n |
        u (f n) j x.val ≠ ((M n).V ((M n).z j) x).val}) atTop (𝓝 0) := by
  have hm : Model (onCell T f A) atTop := onCell_acts T f A hf
  have hex : ∀ᶠ n in atTop, Expands (onCell T f A n ∘ a) h :=
    Eventually.of_forall fun n => (T.S _).expands _
  have hs (j : J) := hT.square A hf hσ (((hu j).mul (hu j)).trans (hz j))
  have hcomm (j : J) (k : I) := hT.central A hf hσ (g:=Z j) (k:=a k)
    (((hu j).mul (fixed_close _)).trans (Close.trans (hc j k) ((fixed_close _).mul (hu j).symm)))
  obtain ⟨δ,M,hδ,ht,hv⟩ := center_marks a (onCell T f A) hp ha hm hh hex Z hs hcomm
  refine ⟨δ,M,hδ,ht,fun j => ?_⟩
  have hx : Compared A (fun i => u i j) (fun i => (T.S i).π (Z j)) :=
    (compared hf (he j)).symm.trans (compared hf (hT.edit _))
  have hy := (hv j).symm
  unfold Close at hy
  unfold Compared at hx
  have hb := hx.add hy
  rw [add_zero] at hb
  refine squeeze_zero (fun _ => density_nonneg _) ?_ hb
  intro n
  apply density_union_bound
  intro x hx'
  exact or_iff_not_imp_left.mpr fun he hh => hx' ((not_not.mp he).trans (congrArg Subtype.val hh))

end LinearTest.Hon.FiniteImage
