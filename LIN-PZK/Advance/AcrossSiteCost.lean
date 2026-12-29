import Advance.AcrossCompose
import Advance.AcrossJumpLimit
import Advance.PathBest

/-! # Site error under partially matched conjugacies
The estimate is deterministic at a finite level. Only errors of the
model shifts enter the exceptional set, uniformly for every actual
ambient permutation evaluated at that site. -/
noncomputable section
namespace LinearTest.Path
open Equiv Filter ExpanderMass
open scoped Classical Topology

section Finite
variable {X Y Z G : Type} [Fintype X] [Fintype Y]

def siteError (e : X ↪ Z) (R : Perm Z) (p : Perm X) : ℝ :=
  density {x | R (e x) ≠ e (p x)}

def Sites (e : X ↪ Z) (f : Y ↪ Z) (V : Perm Z)
    (P : G → Perm X) (Q : G → Perm Y) (t : ℝ) :=
  ∀ (R : Perm Z) (a : G), siteError f (V * R * V⁻¹) (Q a) ≤ t + 2 * siteError e R (P a)

theorem Sites.precomp {e : X ↪ Z} {f : Y ↪ Z} {V : Perm Z}
    {P : G → Perm X} {Q : G → Perm Y} {t : ℝ}
    (h : Sites e f V P Q t) {G' : Type} (b : G' → G) :
    Sites e f V (P ∘ b) (Q ∘ b) t := fun R a => h R (b a)

variable [Nonempty X] [Nonempty Y]

theorem site_bound (e : X ↪ Z) (f : Y ↪ Z) (V R : Perm Z) (p : Perm X) (q : Perm Y) :
    siteError f (V * R * V⁻¹) q ≤ metric f e V⁻¹ q p +
      (Fintype.card X : ℝ) / Fintype.card Y * siteError e R p := by
  let A := {x | R (e x) ≠ e (p x)}
  let B := {y | ∃ x ∈ A, V⁻¹ (f y) = e x}
  have hb := pull_bound f e V⁻¹ B A (fun _ hy => hy)
  unfold siteError metric
  refine (density_union_bound ?_).trans (add_le_add le_rfl hb)
  intro y hy
  refine or_iff_not_imp_left.mpr ?_
  intro h
  obtain ⟨x,hx,hx'⟩ := not_not.mp h
  refine ⟨x,?_,hx⟩
  intro he
  apply hy
  rw [Perm.mul_apply,Perm.mul_apply,hx,he,← hx',Perm.apply_inv_self]

end Finite

variable {X Y Z G : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)] [∀ i, Nonempty (G i)]
    {e : ∀ i, X i ↪ Z i} {f : ∀ i, Y i ↪ Z i} {V : ∀ i, Perm (Z i)}
    {P : ∀ i, G i → Perm (X i)} {Q : ∀ i, G i → Perm (Y i)}
    {t : ℝ}

theorem Link.sites (h : Link e f V)
    (hs : ∀ a : ∀ i, G i, Square e f V (fun i => P i (a i)) (fun i => Q i (a i)))
    (ht : 0 < t) : ∀ᶠ i in atTop, Sites (e i) (f i) (V i) (P i) (Q i) t := by
  have hm : ∀ᶠ i in atTop, ∀ a, metric (f i) (e i) (V i)⁻¹ (Q i a) (P i a) < t :=
    diagonal fun a => (hs a).symm.comm.eventually_lt_const ht
  filter_upwards [hm,h.ratio.eventually_lt_const (show (1:ℝ) < 2 by norm_num)] with i hm hr
  intro R a
  exact (site_bound _ _ _ R _ _).trans
    (add_le_add (hm a).le (mul_le_mul_of_nonneg_right hr.le (density_nonneg _)))

theorem Link.site_pair (h : Link e f V)
    (hs : ∀ a : ∀ i, G i, Square e f V (fun i => P i (a i)) (fun i => Q i (a i)))
    (ht : 0 < t) : ∀ᶠ i in atTop,
      Sites (e i) (f i) (V i) (P i) (Q i) t ∧ Sites (f i) (e i) (V i)⁻¹ (Q i) (P i) t :=
  (h.sites (P:=P) (Q:=Q) hs ht).and
    (h.symm.sites (P:=Q) (Q:=P) (fun a => (hs a).symm) ht)
end LinearTest.Path
