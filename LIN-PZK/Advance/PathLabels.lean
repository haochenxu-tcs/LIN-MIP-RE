import Advance.ExpandLabels
import Advance.ExpandCenter

/-! # A simultaneous choice of the J.3 finite groups on the whole tower

Groups are chosen once per component, before the choice of controls, words,
paths or a subsequence. Each cofinal sequence of components has the same
capture, separation and multiplication estimates in the limit. -/
noncomputable section
namespace LinearTest.Path
open Filter Equiv Hamming Finset ChartsRecovery Expand
open scoped Classical Topology

structure Slot (Y : Type) where
  H : Type
  grp : Group H
  fin : Fintype H
  u : H → Perm Y

attribute [instance] Slot.grp Slot.fin

def Slot.nil (Y : Type) : Slot Y := ⟨Unit,inferInstance,inferInstance,fun _ => 1⟩

variable {I : Type} [Fintype I]

structure Tuned {Y : Type} [Fintype Y] (σ : I → Perm Y) (L : Slot Y)
    (h C ρ ε : ℝ) : Prop where
  unit : L.u 1 = 1
  mul : ∀ a b, d (L.u (a*b)) (L.u a * L.u b) ≤ 2*ε/h + (2*C+1)*ε
  comm : ∀ a, defect σ (L.u a) ≤ ε
  sep : ∀ a b, a ≠ b → 1-2*ε/h ≤ d (L.u a) (L.u b)
  round : ∀ x, defect σ x ≤ ρ → ∃ a, d (L.u a) x ≤ C*defect σ x + ε + 2*ε/h

theorem tuned_of_frame {Y : Type} [Fintype Y] {σ : I → Perm Y} {h C ρ ε : ℝ}
    (F : Frame σ h C ρ ε) : ∃ S : Slot Y, Tuned σ S h C ρ ε :=
  ⟨⟨F.H,F.grp,F.fin,F.u⟩,F.unit,F.mul,F.comm,F.sep,F.round⟩

variable {X : ℕ → Type} [∀ i, Fintype (X i)]

abbrev Labels (L : ∀ i, Slot (X i)) := ∀ i, (L i).H

def maps (L : ∀ i, Slot (X i)) (x : Labels L) : ∀ i, Perm (X i) :=
  fun i => (L i).u (x i)

structure Sound (σ : ∀ i, I → Perm (X i)) (L : ∀ i, Slot (X i)) : Prop where
  unit : Close atTop (maps L (fun _ => 1)) (fun _ => 1)
  mul : ∀ x y, Close atTop (maps L (fun i => x i * y i)) (fun i => maps L x i * maps L y i)
  comm : ∀ x, Tendsto (fun i => defect (σ i) (maps L x i)) atTop (𝓝 0)
  sep : ∀ x y, Close atTop (maps L x) (maps L y) → ∀ᶠ i in atTop, x i = y i
  round : ∀ p : ∀ i, Perm (X i), Tendsto (fun i => defect (σ i) (p i)) atTop (𝓝 0) →
    ∃ x, Close atTop (maps L x) p

theorem sound_of_tuned {σ : ∀ i, I → Perm (X i)} {L : ∀ i, Slot (X i)}
    {h C ρ : ℝ} {ε : ℕ → ℝ} (hρ : 0 < ρ) (he : Tendsto ε atTop (𝓝 0))
    (ht : ∀ᶠ i in atTop, Tuned (σ i) (L i) h C ρ (ε i)) : Sound σ L := by
  have hq : Tendsto (fun i => 2*ε i/h) atTop (𝓝 0) := by simpa using (he.const_mul 2).div_const h
  have hr : Tendsto (fun i => 2*ε i/h + (2*C+1)*ε i) atTop (𝓝 0) := by
    simpa using hq.add (he.const_mul (2*C+1))
  refine ⟨Close.eventual (ht.mono fun _ hi => hi.unit),?_,?_,?_,?_⟩
  · intro x y
    refine squeeze_zero' (Eventually.of_forall fun _ => invariant.nonneg _ _) ?_ hr
    filter_upwards [ht] with i hi
    exact hi.mul _ _
  · intro x
    refine squeeze_zero' (Eventually.of_forall fun _ => defect_nonneg _ _) ?_ he
    filter_upwards [ht] with i hi
    exact hi.comm _
  · intro x y hxy
    unfold Close at hxy
    have hp : (0 : ℝ) < 1/2 := by norm_num
    filter_upwards [ht,hq.eventually_lt_const hp,hxy.eventually_lt_const hp] with i hi hq' hxy'
    by_contra hn
    have hd := hi.sep (x i) (y i) hn
    unfold maps at hxy'
    linarith
  · intro p hp
    have ht' : ∀ᶠ i in atTop, ∃ x, d ((L i).u x) (p i) ≤
        C*defect (σ i) (p i) + ε i + 2*ε i/h := by
      filter_upwards [ht,hp.eventually_lt_const hρ] with i hi hd
      exact hi.round _ hd.le
    let P (i : ℕ) (x : (L i).H) :=
      d ((L i).u x) (p i) ≤ C*defect (σ i) (p i) + ε i + 2*ε i/h
    let x : Labels L := fun i => if H : ∃ x, P i x then H.choose else 1
    have hm := ((hp.const_mul C).add he).add hq
    rw [mul_zero,add_zero,add_zero] at hm
    refine ⟨x,squeeze_zero' (Eventually.of_forall fun _ => invariant.nonneg _ _) ?_ hm⟩
    filter_upwards [ht'] with i hi
    change P i (x i)
    rw [show x i = hi.choose by unfold x;rw [dif_pos hi]]
    exact hi.choose_spec

variable {Γ : Type} [Group Γ] {a : I → Γ} {h : ℝ} {l : Filter ℕ}

structure Atlas (T : Tower a h X l) where
  L : ∀ i, (A : (T.S i).Cell) → Slot ((T.S i).Space A)
  sound : ∀ f : ℕ → ℕ, Tendsto f atTop l → ∀ A : ∀ n, (T.S (f n)).Cell,
    Sound (fun n => (T.S (f n)).action (A n) ∘ a) (fun n => L (f n) (A n))

theorem atlas [Countable Γ] (T : Tower a h X l)
    (hT : RelativeT.Property Γ ⊤) (ha : Subgroup.closure (Set.range a) = ⊤)
    (hh : 0 < h) (hl : l ≤ atTop) : Nonempty (Atlas T) := by
  obtain ⟨C,ρ,ε,_,hρ,_,he,ht⟩ := T.labels hT ha hh hl
  let P := fun i (A : (T.S i).Cell) => ∃ L, Tuned ((T.S i).action A ∘ a) L h C ρ (ε i)
  let L := fun i (A : (T.S i).Cell) => if H : P i A then H.choose else Slot.nil _
  refine ⟨⟨L,fun f hf A => sound_of_tuned (h:=h) (C:=C) hρ (he.comp hf) ?_⟩⟩
  filter_upwards [hf.eventually ht] with i hi
  have H : P (f i) (A i) := tuned_of_frame (hi (A i)).some
  rw [show L (f i) (A i) = H.choose by unfold L; rw [dif_pos H]]
  exact H.choose_spec

end LinearTest.Path
