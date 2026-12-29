import IndexedTape
import LinearTest.BitGame

/-!
# A signal supported on selected starting points (Section 4.4)

On the faithful bit module, restrict the standard vector to an inhabited
subset of the base. Only the motions preserving that subset need fix
the signal. The mask identity is required on that vector alone.
-/
noncomputable section
namespace PZK.IndexedTape.Signal

open LinearTest LinearTest.BitGame LinearTest.Parity LinearTest.Test LinearTest.Words
  LinearTest.Character Equiv SemidirectProduct
open scoped Classical

variable {G X J M E : Type} [Group G] (p : ℕ) [Fact p.Prime] (ρ : G →* Perm X)
  (D : X → Prop)

/-- Restriction of the constant vector to the starting points. -/
def vector (J : Type) : Space p ρ J :=
  fun i j x => if i = 0 ∧ j = 0 ∧ D x.1 then 1 else 0

theorem nonzero (J : Type) (h : ∃ x, D x) : vector p ρ D J ≠ 0 := by
  obtain ⟨x,hx⟩ := h
  intro eq
  have e := congrFun (congrFun (congrFun eq 0) 0) (x,0)
  simp [vector,hx] at e

variable [Fintype J] (b : J → X → Bool)

theorem fixed (g : G) (hg : ∀ x, D (ρ g⁻¹ x) ↔ D x) :
    lin p ρ J (act p ρ b (inr g)) (vector p ρ D J) = vector p ρ D J := by
  funext i j
  change Tag.Bits.realize (ZMod 2) (K p) ρ b (inr g : Tags G J)
    (vector p ρ D J i j) = vector p ρ D J i j
  rw [Tag.Bits.realize,MonoidHom.comp_apply,Tag.Bits.descend_outer,Tag.Bits.rep_inr]
  funext x
  change (if i = 0 ∧ j = 0 ∧ D _ then (1 : ZMod p) else 0) =
    if i = 0 ∧ j = 0 ∧ D x.1 then 1 else 0
  simp only [← map_inv ρ.rangeRestrict]
  exact if_congr (and_congr Iff.rfl (and_congr Iff.rfl (hg x.1))) rfl rfl

variable [DecidableEq J]

private theorem miss (q : List (G × J × Bool))
    (hx : ∀ x, D x → ∃ a ∈ q, a.2.2 ≠ b a.2.1 (ρ a.1⁻¹ x))
    (v : Base ρ J → ZMod p) (hv : ∀ x, ¬ D x.1 → v x = 0) (x : Base ρ J) :
    mask (Tag.Bits.realize (ZMod 2) (ZMod p) ρ b)
      (q.map fun a => (Tag.Bits.originalPort (D := Three) (ZMod 2) a.1 a.2.1,a.2.2)) v x = 0 := by
  specialize hx x.1
  induction q with
  | nil =>
    have h : ¬ D x.1 := by simpa using hx
    exact hv x h
  | cons a q ih =>
    simp only [List.map_cons,mask_cons,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
      Tag.Bits.realize_translated]
    by_cases h : a.2.2 = b a.2.1 (ρ a.1⁻¹ x.1)
    · have rest : D x.1 → ∃ c ∈ q, c.2.2 ≠ b c.2.1 (ρ c.1⁻¹ x.1) := by
        intro hd
        obtain ⟨c,hc,hbad⟩ := hx hd
        rcases List.mem_cons.mp hc with rfl|hc
        · contradiction
        exact ⟨c,hc,hbad⟩
      rw [ih rest]
      simp
    · rw [Affine.cancel_sign (ZMod p) _ _ h,mul_zero]

theorem forbidden (q : List (G × J × Bool))
    (hx : ∀ x, D x → ∃ a ∈ q, a.2.2 ≠ b a.2.1 (ρ a.1⁻¹ x)) :
    mask (lin p ρ J) (q.map fun a => (translated p ρ b a.1 a.2.1,a.2.2)) (vector p ρ D J) = 0 := by
  let l : List (Tags G J × Bool) :=
    q.map fun a => (Tag.Bits.originalPort (ZMod 2) a.1 a.2.1,a.2.2)
  have hl : q.map (fun a => (translated p ρ b a.1 a.2.1,a.2.2)) =
      l.map (Prod.map (act p ρ b) id) := by unfold l; rw [List.map_map]; rfl
  rw [hl]
  funext i j
  rw [mask_copy]
  funext x
  exact miss p ρ D b q hx _ (by intro a ha; simp [vector,ha]) x

theorem honest (g : M → G) (T : Three → E → Entry p ρ J) {k : ℕ}
    (u : Fin k → W M × J) (accept : Bits k → Bool) (s : Bits k)
    (ha : ∀ x, D x → accept (bitsAt ρ b g u x) = true) :
    DualHonest (lin p ρ J) (vector p ρ D J) (assign (names p ρ b g T))
      (emit p (.query u accept s)) := by
  rw [emit]
  split
  · exact raw_identity _ _ _ [] rfl
  rename_i hs
  let q : List (G × J × Bool) :=
    List.ofFn fun i => (word (Atom.orient g) (u i).1,(u i).2,s i)
  have hx (x : X) (hd : D x) : ∃ a ∈ q, a.2.2 ≠ b a.2.1 (ρ a.1⁻¹ x) := by
    by_contra! h
    apply hs
    have he : s = bitsAt ρ b g u x := funext fun i => h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rw [he,ha _ hd]
  have he : Test.ports (projected (assign (names p ρ b g T))) (portsOf E u s) =
      q.map fun a => (translated p ρ b a.1 a.2.1,a.2.2) := by
    simp only [Test.ports,portsOf,q,List.map_ofFn,Function.comp_def,up_proj,port_eval]
  refine ⟨?_,?_⟩
  · intro a hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    exact up_external _ _
  · rw [he]
    exact forbidden p ρ D b q hx

end PZK.IndexedTape.Signal
