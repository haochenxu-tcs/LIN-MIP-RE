import Advance.LocalTransfer
import Advance.ExpandFull
/-! A fixed positive distance for the actual free expanding core, with
no pointwise exactness required of the word representatives. -/
noncomputable section
namespace LinearTest.Expand.Ready
open PanelRepair PanelRepair.Template Filter Finset ExpanderMass Pruning Equiv
open Repair.Flags BitGame
open scoped Classical Topology BigOperators
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 240000
variable {J I : Type} [Fintype I] {X : ℕ → Type} [∀ i, Fintype (X i)]
    {ε : ℕ → ℝ} {σ : ∀ i, I → Perm (X i)}
    {M : ∀ i, Marks J I (X i) (σ i) (ε i)} {h : ℝ} {k : ℕ}
    (R : Ready M h k) {p : ℕ} [Fact p.Prime]
    {Q : Type} [Fintype Q] [Nonempty Q] (D : Template p Q)

/-- The list of good coordinates, shift action and submodule precede
the input on the common enlargement. -/
def Coded (V : ∀ i n, D.J i → Perm (X (n+k))) (c : ℝ) :=
  0 < c ∧
  ∃ S : ∀ n, Slice ↥(R.Y n) (M (n+k)).A p,
    (∀ n, (S n).Valid (R.act n) c) ∧
    Tendsto (fun n => (S n).retained) atTop (𝓝 1) ∧
    ∀ f : ∀ n, R.Z n → ZMod p, D.GoodInput V (fun n => f n ∘ R.e n) →
      ∃ g : ∀ n, Fin (S n).size → ZMod p, (∀ n, g n ∈ (S n).code) ∧
        Tendsto (fun n => repair ((S n).decode (R.z n) (g n)) (f n)) atTop (𝓝 0) ∧
        ∀ b : ℝ, 0 < b → ∀ᶠ n in atTop,
          b ≤ (𝔼 y : ↥(R.Y n), Repair.ind (f n y.val ≠ 0)) →
            (0 < (S n).size ∧ g n ≠ 0)

theorem close_sub (j : I) :
    PanelEdits.Close R.z (fun n => Perm.ofSubtype (R.τ n j)) (fun n => R.τ n j) := by
  have he (n) : PanelEdits.cost (R.z n) (Perm.ofSubtype (R.τ n j)) (R.τ n j) = 0 := by
    have hh (x : ↥(R.Y n)) :
        Perm.ofSubtype (R.τ n j) (R.z n x) = R.z n (R.τ n j x) :=
      Perm.ofSubtype_apply_of_mem _ x.property
    simp [PanelEdits.cost,hh,density,points]
  simp only [PanelEdits.Close,he]
  exact tendsto_const_nhds

variable {G : Type} [Group G] [∀ n, Nonempty (X n)]
    (π : ∀ n, G → Perm (X n)) (a : I → G) (u : ∀ i, D.J i → G)

theorem local_code {m : ℕ} {δ η : ℝ} (hp : Sufficient m p δ η)
    (hd : ∀ i, p ≤ Fintype.card (D.U i) ∧ Fintype.card (D.U i) ≤ p^m)
    (hh : 0 < h) (hs : ∀ n i, σ n i = π n (a i))
    (hgen : Subgroup.closure (Set.range a) = ⊤)
    (hm : ∀ g j, Hon.Panel.Close atTop (fun n => π n g * π n j) (fun n => π n (g*j)))
    (hv : ∀ i s t, Tendsto (fun n => density
      {x | π n (u i s) (π n (u i t) x) ≠ π n (u i (s*t)) x}) atTop (𝓝 0))
    (hg : D.Common (D.familyAt π u))
    (w : I → List D.Letter) (γ : I → Perm Q)
    (hw : ∀ i, near (PanelEdits.evaluate (D.read (D.familyAt π u)) (w i))
      (fun n => prodCongr (π n (a i)) (γ i))) :
    R.Coded D (D.familyAt (fun n => π (n+k)) u)
      (LinearTest.Repair.lower (1/Real.sqrt p) η / (2*(Fintype.card Q:ℝ))) := by
  haveI : ∀ n, Nonempty (R.Z n) := fun n => ⟨(R.ne n).choose⟩
  haveI : ∀ n, Nonempty ↥(R.Y n) := fun n => (R.ne n).to_subtype
  have he : ∀ i, ∃ t, PanelEdits.Close R.e t (fun n => π (n+k) (a i)) ∧
      PanelEdits.Close R.z t (fun n => R.τ n i) := by
    intro i
    refine ⟨_,?_,R.close_sub i⟩
    simp_rw [← hs]
    exact R.close i
  have ht := tendsto_add_atTop_nat k
  obtain ⟨U,hu,hf⟩ := D.transported R.act (fun n => π (n+k)) a R.τ u hp hd
    (by positivity : 0 < h/8) R.expand R.fullRange R.subRange hgen
    (fun g j => (hm g j).comp ht) R.exact_comm he
    (fun i s t => (hv i s t).comp ht)
    (fun t x => (hg t x).comp ht) w γ (fun i => (hw i).comp ht)
  obtain ⟨S,hS,hd',hr⟩ := Corrects.active D U R.act hu
  exact ⟨hu.1,S,hS,hd',fun f h'f => hr (fun n => f n ∘ R.z n) (hf f h'f)⟩

end LinearTest.Expand.Ready
