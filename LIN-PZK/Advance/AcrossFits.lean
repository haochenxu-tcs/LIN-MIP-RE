import Advance.AcrossCompose
import Advance.AcrossJumpLimit
import Advance.PathBest

/-! # Simultaneous two-way estimates for the mask comparison

Both estimates use the same labels. Reindexing the labels by an arbitrary
frame preserves them. Only the forward field comparison is assumed. -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass
open scoped Classical Topology
set_option maxHeartbeats 135000

structure Fits {X Y Z H G : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ↪ Z) (f : Y ↪ Z) (U : Perm Z) (F : Z → H)
    (P : G → Perm X) (Q : G → Perm Y) (t : ℝ) : Prop where
  pull : ∀ S : Set Y, density (jump e f U ⁻¹' S) ≤ t + 2 * density S
  color : density {x | F (f (jump e f U x)) ≠ F (e x)} ≤ t
  shift : ∀ a, density {x | Q a (jump e f U x) ≠ jump e f U (P a x)} ≤ t

theorem Fits.precomp {X Y Z H G G' : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    {e : X ↪ Z} {f : Y ↪ Z} {U : Perm Z} {F : Z → H}
    {P : G → Perm X} {Q : G → Perm Y} {t : ℝ}
    (h : Fits e f U F P Q t) (a : G' → G) : Fits e f U F (P ∘ a) (Q ∘ a) t :=
  ⟨h.pull,h.color,fun x => h.shift (a x)⟩

variable {X Y Z G H : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]
    {e : ∀ i, X i ↪ Z i} {f : ∀ i, Y i ↪ Z i} {U : ∀ i, Perm (Z i)}
    {F : ∀ i, Z i → H i}

theorem Link.reverse_color (h : Link e f U)
    (hc : Tendsto (fun i => density {x | F i (U i (e i x)) ≠ F i (e i x)}) atTop (𝓝 0)) :
    Tendsto (fun i => density {y | F i ((U i)⁻¹ (f i y)) ≠ F i (f i y)}) atTop (𝓝 0) := by
  have hh : Typical (fun i x => F i (U i (e i x)) = F i (e i x)) := hc
  refine Typical.mono (R:=fun i y => F i ((U i)⁻¹ (f i y)) = F i (f i y)) (h.symm.pull hh) ?_
  rintro i y ⟨x,hx,he⟩
  change (U i)⁻¹ (f i y) = e i x at hx
  rw [← hx,Perm.apply_inv_self] at he
  exact he.symm

variable [∀ i, Nonempty (G i)] {P : ∀ i, G i → Perm (X i)}
    {Q : ∀ i, G i → Perm (Y i)} {t : ℝ}

theorem Link.fits (h : Link e f U)
    (hc : Tendsto (fun i => density {x | F i (U i (e i x)) ≠ F i (e i x)}) atTop (𝓝 0))
    (hs : ∀ a : ∀ i, G i, Square e f U (fun i => P i (a i)) (fun i => Q i (a i)))
    (ht : 0 < t) : ∀ᶠ i in atTop, Fits (e i) (f i) (U i) (F i) (P i) (Q i) t := by
  have hm : ∀ᶠ i in atTop, ∀ a, density {x |
      Q i a (jumps e f U i x) ≠ jumps e f U i (P i a x)} < t :=
    diagonal fun a => (hs a).jump_metric.eventually_lt_const ht
  filter_upwards [hm,(h.jump_color F hc).eventually_lt_const ht,h.jump_uniform ht]
    with i hm hc hp
  refine ⟨fun S => ?_,hc.le,fun a => (hm a).le⟩
  change density (jumps e f U i ⁻¹' S) ≤ _
  linarith only [(abs_lt.mp (hp S)).2,density_nonneg S]

theorem Link.both (h : Link e f U)
    (hc : Tendsto (fun i => density {x | F i (U i (e i x)) ≠ F i (e i x)}) atTop (𝓝 0))
    (hs : ∀ a : ∀ i, G i, Square e f U (fun i => P i (a i)) (fun i => Q i (a i)))
    (ht : 0 < t) : ∀ᶠ i in atTop,
      Fits (e i) (f i) (U i) (F i) (P i) (Q i) t ∧
      Fits (f i) (e i) (U i)⁻¹ (F i) (Q i) (P i) t :=
  (h.fits (P:=P) (Q:=Q) (F:=F) hc hs ht).and
    (h.symm.fits (P:=Q) (Q:=P) (F:=F) (h.reverse_color (F:=F) hc) (fun a => (hs a).symm) ht)

end LinearTest.Path
