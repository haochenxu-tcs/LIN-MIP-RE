import Advance.PathBounds
import Advance.ExpandPull

/-! # Canonical central bit labels on the common atlas

The approximating central involution is chosen by minimizing its error on
the literal bit permutation. Thus even its value before taking a subsequence
is fixed. -/
noncomputable section
set_option maxHeartbeats 500000
namespace LinearTest.Path
open Filter Equiv Hamming Finset ChartsRecovery Expand ExpanderMass Decomp Hon.FiniteImage
open scoped Classical Topology

variable {I Γ J : Type} [Fintype I] [Group Γ] {a : I → Γ} {h : ℝ} {l : Filter ℕ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {T : Tower a h X l}
    {η : ℕ → ℝ} {f : ℕ → ℕ}

namespace Atlas
variable (G : Atlas T) (hG : Regulated G η) (u : ∀ i, J → Perm (X i))

def cost (i : ℕ) (A : (T.S i).Cell) (j : J) (x : twoCenter (G.L i A).H) :=
  density {y : (T.S i).Space A | u i j y.val ≠ ((G.L i A).u x.val y).val}

def mark (i : ℕ) (A : (T.S i).Cell) (j : J) : twoCenter (G.L i A).H :=
  (exists_min_image univ (G.cost u i A j) univ_nonempty).choose

theorem optimal (i : ℕ) (A : (T.S i).Cell) (j : J) (x : twoCenter (G.L i A).H) :
    G.cost u i A j (G.mark u i A j) ≤ G.cost u i A j x :=
  (exists_min_image univ (G.cost u i A j) univ_nonempty).choose_spec.2 x (mem_univ _)

def marks (i : ℕ) (A : (T.S i).Cell) :
    Marks J I ((T.S i).Space A) ((T.S i).action A ∘ a) (η i) where
  A := twoCenter (G.L i A).H
  comm := twoComm _
  fin := inferInstance
  square := twoSquare
  z := G.mark u i A
  V x := (G.L i A).u x.val
  unit := (hG.bound i A).unit
  mul x y := (hG.bound i A).mul _ _
  defect x := (hG.bound i A).comm _
  sep x y hxy := (hG.bound i A).sep x.val y.val (fun e => hxy (Subtype.ext e))

def center (i : ℕ) (A : (T.S i).Cell) :
    (G.marks hG u i A).A ≃* twoCenter (G.L i A).H := MulEquiv.refl _

theorem center_apply (i : ℕ) (A : (T.S i).Cell) (x : (G.marks hG u i A).A) :
    (G.marks hG u i A).V x = (G.L i A).u (G.center hG u i A x).val := rfl

theorem recovered (hf : Tendsto f atTop l) (A : ∀ n, (T.S (f n)).Cell)
    {σ : ∀ i, Γ → Perm (X i)} (hT : Retains T σ) (hσ : Model σ l)
    (ha : Subgroup.closure (Set.range a) = ⊤) (Z : J → Γ)
    (hu : ∀ j, Close l (fun i => σ i (Z j)) (fun i => u i j))
    (he : ∀ j, T.Tracks (fun i => mismatch (σ i (Z j)) (u i j)))
    (hz : ∀ j, Close l (fun i => u i j * u i j) (fun _ => 1))
    (hc : ∀ j k, Centralizes l (fun i => u i j) (fun i => σ i (a k))) (j : J) :
    Tendsto (fun n => density {x : Cell T f A n |
      u (f n) j x.val ≠ ((G.marks hG u (f n) (A n)).V
        ((G.marks hG u (f n) (A n)).z j) x).val}) atTop (𝓝 0) := by
  have hm : Model (onCell T f A) atTop := onCell_acts T f A hf
  have hs := hT.square A hf hσ (((hu j).mul (hu j)).trans (hz j))
  have hcomm (k : I) := hT.central A hf hσ (g:=Z j) (k:=a k)
    (((hu j).mul (fixed_close _)).trans (Close.trans (hc j k) ((fixed_close _).mul (hu j).symm)))
  obtain ⟨x,hx⟩ := (G.sound f hf A).round _ (defect_tends a (onCell T f A) hcomm)
  have hη : Tendsto (fun n => η (f n)) atTop (𝓝 0) := hG.tends.comp hf
  have ht : Tendsto (fun n => 1 - η (f n)) atTop (𝓝 (1:ℝ)) := by
    simpa using hη.const_sub (1:ℝ)
  obtain ⟨z,hz'⟩ := round_central a (onCell T f A)
    (H:=fun n => (G.L (f n) (A n)).H) (fun n => (G.L (f n) (A n)).u)
    hη ht hη (fun n => (hG.bound _ _).unit) (fun n => (hG.bound _ _).mul)
    (fun n => (hG.bound _ _).comm) (fun n => (hG.bound _ _).sep)
    ha hm (Z j) hs x hx
  have hw : Compared A (fun i => u i j) (fun i => (T.S i).π (Z j)) :=
    (compared hf (he j)).symm.trans (compared hf (hT.edit _))
  have hy := hz'.symm
  unfold Close at hy
  unfold Compared at hw
  have hb := hw.add hy
  rw [add_zero] at hb
  refine squeeze_zero (fun _ => density_nonneg _) ?_ hb
  intro n
  refine (G.optimal u (f n) (A n) j (z n)).trans ?_
  apply density_union_bound
  intro t ht'
  exact or_iff_not_imp_left.mpr fun he hh => ht' ((not_not.mp he).trans (congrArg Subtype.val hh))

end Atlas
end LinearTest.Path
