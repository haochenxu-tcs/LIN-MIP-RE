import DummyMix
import DummyOccurrence
import DummyReadout
import Advance.StrategyRead

/-!
## The structural projection of a joint point model

External permutations are indexed by the full group. The native part
is the restriction to the fixed set of names, with no external letter.
-/
noncomputable section
namespace PZK.Input.Index.Dummy
open LinearTest LinearTest.Parity LinearTest.Test LinearTest.Atom LinearTest.Internal
  Finset Filter Multiply SparseOp
open scoped Classical BigOperators Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option Elab.async false
local instance : Fintype template.Token := template.finite_token
attribute [local instance] Draw.gamma_countable

abbrev Names (H : Type) := Hon.Native 8 J H
abbrev Tag (H : Type) := Hon.Slot (Hon.Outer 8 J H)
abbrev Letters (H : Type) (u : Instance) := IndexedTape.Letter Key (Group u) (Hon.Aux 8 J H)

variable {H : Type} [Fintype H] {p : ℕ} [Fact p.Prime]
  (A : Hon.System 8 0 J H) (w : ℕ → Instance)

def anchor (a : Draw.Gamma) : ∀ i, Letters H (w i) :=
  fun i => incl (w i) (Time.Structural.anchor a)

omit [Fintype H] in
theorem anchor_eq (a : Generator) (i : ℕ) :
    anchor (H:=H) w a.val i = incl (w i) (Hon.extName a) := by
  unfold anchor Time.Structural.anchor
  rw [dif_pos a.property]
  rfl

def tags (a : Tag H) : ∀ i, Letters H (w i) := fun i => incl (w i) (Hon.keyName a)

abbrev kept (p : ℕ) := fun i => Retained A p (w i)

/-- Only conditions on the fixed relators and occurrences. -/
structure Installed (p : ℕ) (B : Equations (Tag H)) : Prop where
  kaz : RelativeT.Property (Presented B) ⊤
  present : Presents (kept A w p) (tags w) B
  central : ∀ a : Tag H, Commutes (kept A w p) (tags w none) (tags w a)
  moves : ∀ x : Names H, Moves (kept A w p) (tags w) (fun i => incl (w i) x)
  usedAll : ∀ i (x : Names H), used (fun _ => true) (kept A w p i) (incl (w i) x)

def whole (p : ℕ) (u : Instance) := Draw.mix (tests A u)
  (Draw.mix (deck (H:=H) u) (masks u (Hon.Aux 8 J H) p))

structure Reading (R : ∀ i, Data H p (w i)) (l : Filter ℕ)
    (S : ∀ i, (structural (w i) A).Points p) (d : ℕ → ℝ) : Prop where
  positive : ∀ i, 0 < N (S i).dim
  dimension : Tendsto (fun i => (N (S i).dim - Draw.Plan.Presentation.size
    (P:=A.pad (book w)) (fun j => restricted A (w j) (R j)) i) /
    Draw.Plan.Presentation.size (P:=A.pad (book w)) (fun j => restricted A (w j) (R j)) i) l (𝓝 0)
  decay : Tendsto d l (𝓝 0)
  product : ∀ i g a, disagreement ((S i).external g * (S i).external a)
    ((S i).external (g*a)) ≤ 45 * (d i)^2
  signal : ∀ b : ℝ, b < 1/36 → ∀ᶠ i in l, b < Atom.failure (liftColor (S i).dim (S i).f)
  fixed : Tendsto (fun i => 𝔼 z, pointLoss (fun _ => true) (pts (w i) A (S i)).point
    (S i).f (tests A (w i) z)) l (𝓝 0)
  probed : Tendsto (fun i => (pts (w i) A (S i)).loss (coins (w i))) l (𝓝 0)
  phase : Tendsto (fun i => ham ((S i).native none)) l (𝓝 0)
  anchored : ∀ a : Generator, Tendsto (fun i => disagreement
    ((S i).native (Hon.extName a)) ((S i).external (gen (w i) a))) l (𝓝 0)
  comm : ∀ j : ℕ → Names H,
    (∀ a ∈ Set.range Draw.choose, Commutes (kept A w p) (anchor w a) (fun i => incl (w i) (j i))) →
      ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ i s,
        disagreement ((S i).external s * (S i).native (j i))
          ((S i).native (j i) * (S i).external s) ≤ b i

theorem read_points {B : Equations (Tag H)} (h : Installed A w p B)
    (R : ∀ i, Data H p (w i))
    (ha : Tendsto (fun i => ReflectSL.error (R i)
      (fun z => compile p none (whole A p (w i) z))) atTop (𝓝 0))
    (hp : Tendsto (fun i => ReflectSL.periodError (R i) none) atTop (𝓝 0))
    (hD : ∀ D' : ∀ i, (R i).Mat,
      Tendsto (fun i => ReflectSL.phaseError (R i) none (D' i)) atTop (𝓝 0) →
      ∀ b : ℝ, b < 1/36 → ∀ᶠ i in atTop, b < (R i).mass (D' i))
    (U : Ultrafilter ℕ) (hl : (U : Filter ℕ) ≤ atTop) :
    ∃ (S : ∀ i, (structural (w i) A).Points p) (d : ℕ → ℝ), Reading A w R U S d := by
  obtain ⟨hc,hd⟩ := separate A w R ha
  obtain ⟨C,_,hC⟩ := occurrence_bound A
  have he : (fun i (a : Generator) => anchor (H:=H) w a.val i) =
      (fun i (a : Generator) => incl (w i) (Hon.extName a)) :=
    funext fun i => funext fun a => anchor_eq w a i
  have hz (a : Draw.Gamma) (ha' : a ∈ Set.range Draw.choose) :
      Moves (kept A w p) (tags w) (anchor w a) := by
    have eq : anchor (H:=H) w a = (fun i => incl (w i) (Hon.extName ⟨a,ha'⟩)) :=
      funext (anchor_eq w ⟨a,ha'⟩)
    rw [eq]
    exact h.moves _
  have he' (i : ℕ) : (fun a : Generator => incl (w i) (Hon.extName a) :
      Generator → Letters H (w i)) = (fun a => anchor w a.val i) :=
    (congrFun he i).symm
  unfold deck at hd
  simp only [he'] at hd
  obtain ⟨X,ft,de,r,f,P,T,d,hpos,hdim,hdec,hprod,hsig,hpt,hphase,hanch,hcomm⟩ :=
    Deck.read_matrices (I:=fun i => Letters H (w i)) (F:=fun i => Group (w i))
      (D:=Names H) (K:=Tag H) (J:=ListKey) (t:=fun i => fixedTime A + (random (w i)+width*101)+1)
      Kazhdan.sl3_property Draw.choose_generates
      (fun i => Draw.reduction (Address.level (w i).m+1))
      (fun _ => Draw.reduction_surjective (Nat.succ_pos _))
      (fun i => σ (w i) (Hon.Aux 8 J H)) (fun _ => IndexedTape.ext Key _)
      (fun i => external (w i)) (anchor w) (fun x i => incl (w i) x)
      (tags w) none (fun _ _ => true) (kept A w p)
      (fun i => length_retained A (w i)) (fun _ => rfl)
      (fun i j _ => internal (w i) j) h.central h.moves hz
      C (fun i => depth (w i)) (fun j i => addresses (w i) j)
      (fun i => AddressGroup.card_E _) (fun i => enum (w i)) (fun i => all (w i))
      (fun i => slots (w i)) (fun i => hC (w i) p) h.present h.kaz R hc hp hD hd U hl
  let S : ∀ i, (structural (w i) A).Points p := fun i =>
    { A := X i, finite := ft i, dec := de i, dim := r i, f := f i,
      native := fun j => P i (incl (w i) j), external := T i }
  have eq (i) : assignPerm (σ (w i) (Hon.Aux 8 J H)) (P i) (T i) =
      (pts (w i) A (S i)).point := by
    funext x
    rcases x with _ | ((_ | _) | _) <;> rfl
  simp only [eq] at hpt
  obtain ⟨hfixed,hprobe⟩ := split_mean
    (fun i => pointLoss (fun _ => true) (pts (w i) A (S i)).point (f i))
    (fun _ => pointLoss_nn _ _ _) (fun i => tests A (w i))
    (fun i => masks (w i) (Hon.Aux 8 J H) p) hpt
  refine ⟨S,d,hpos,hdim,hdec,hprod,hsig,hfixed,hprobe,hphase,?_,?_⟩
  · intro a
    have h' := hanch a a.property (fun i => by
      rw [anchor_eq w a i]
      exact ⟨h.usedAll i _,sigma_incl _ _⟩)
    simp only [anchor_eq w a] at h'
    exact h'
  · intro j hj
    exact hcomm (fun i => incl (w i) (j i)) (fun i =>
      ⟨h.usedAll i _,sigma_incl _ _⟩) hj

end PZK.Input.Index.Dummy
