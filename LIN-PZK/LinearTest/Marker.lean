import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Gluing the marker and taking the negative component

§2.2, p. 7. For two injections of a common subgroup, the two regular actions
become equal on this subgroup after multiplying the point sets and conjugating
one action. We swap the two subgroup coordinates explicitly. A common central
involution then admits a signed permutation model by choosing one point in
each of its two-point orbits.
-/

namespace LinearTest.Marker

open Function Equiv

noncomputable section

section Amalgamation

variable {A B C : Type*} [Group A] [Group B] [Group C]

/-- The chosen origins of the free left C-orbits in A. -/
def origin (f : C →* A) (x : A) : A :=
  Classical.choose (show (Set.range fun c => f c * x).Nonempty from ⟨_, 1, rfl⟩)

theorem origin_mem (f : C →* A) (x : A) : ∃ c, f c * x = origin f x :=
  Classical.choose_spec (show (Set.range fun c => f c * x).Nonempty from ⟨_, 1, rfl⟩)

theorem origin_mul (f : C →* A) (c : C) (x : A) : origin f (f c * x) = origin f x := by
  have h : (Set.range fun d => f d * (f c * x)) = (Set.range fun d => f d * x) := by
    ext y
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨d*c, by simp [mul_assoc]⟩
    · rintro ⟨d, rfl⟩
      exact ⟨d*c⁻¹, by simp [mul_assoc]⟩
  let pick (s : Set A) (hs : s.Nonempty) := Classical.choose hs
  have hchoose : ∀ (s t : Set A) (hs : s.Nonempty) (ht : t.Nonempty),
      s = t → pick s hs = pick t ht := by
    intro s t hs ht he
    subst t
    rfl
  exact hchoose (Set.range fun d => f d * (f c * x)) (Set.range fun d => f d * x)
    ⟨_, 1, rfl⟩ ⟨_, 1, rfl⟩ h

def coord (f : C →* A) (x : A) : C := (Classical.choose (origin_mem f x))⁻¹

theorem decompose (f : C →* A) (x : A) : f (coord f x) * origin f x = x := by
  unfold coord
  rw [map_inv, inv_mul_eq_iff_eq_mul]
  exact (Classical.choose_spec (origin_mem f x)).symm

theorem coord_mul (f : C →* A) (hf : Injective f) (c : C) (x : A) :
    coord f (f c * x) = c * coord f x := by
  apply hf
  apply mul_right_cancel (b := origin f x)
  rw [map_mul, mul_assoc, decompose]
  simpa only [origin_mul] using decompose f (f c * x)

theorem origin_origin (f : C →* A) (x : A) : origin f (origin f x) = origin f x := by
  obtain ⟨c, h⟩ := origin_mem f x
  exact (congrArg (origin f) h.symm).trans (origin_mul f c x)

theorem coord_origin (f : C →* A) (hf : Injective f) (x : A) :
    coord f (origin f x) = 1 := by
  apply hf
  apply mul_right_cancel (b := origin f x)
  simpa only [origin_origin, map_one, one_mul] using decompose f (origin f x)

/-- Swap the two free subgroup coordinates, preserving the chosen origins. -/
def exchange (f : C →* A) (g : C →* B) (p : A × B) : A × B :=
  (f (coord g p.2) * origin f p.1, g (coord f p.1) * origin g p.2)

theorem exchange_exchange (f : C →* A) (g : C →* B) (hf : Injective f) (hg : Injective g) :
    Involutive (exchange f g) := by
  rintro ⟨x,y⟩
  simp only [exchange, coord_mul _ hf, coord_mul _ hg, coord_origin _ hf,
    coord_origin _ hg, mul_one, origin_mul, origin_origin, decompose]

def twist (f : C →* A) (g : C →* B) (hf : Injective f) (hg : Injective g) : Perm (A × B) :=
  ⟨exchange f g, exchange f g, exchange_exchange f g hf hg, exchange_exchange f g hf hg⟩

def first (A B : Type*) [Group A] : A →* Perm (A × B) where
  toFun x := Equiv.prodCongr (Equiv.mulLeft x) (Equiv.refl B)
  map_one' := by ext p <;> simp
  map_mul' := by intros; ext p <;> simp [mul_assoc]

def second (A B : Type*) [Group B] : B →* Perm (A × B) where
  toFun x := Equiv.prodCongr (Equiv.refl A) (Equiv.mulLeft x)
  map_one' := by ext p <;> simp
  map_mul' := by intros; ext p <;> simp [mul_assoc]

theorem intertwine (f : C →* A) (g : C →* B) (hf : Injective f) (hg : Injective g)
    (c : C) : twist f g hf hg * second A B (g c) = first A B (f c) * twist f g hf hg := by
  apply Equiv.ext
  rintro ⟨x,y⟩
  change exchange f g (x, g c * y) =
    (f c * (exchange f g (x,y)).1, (exchange f g (x,y)).2)
  simp only [exchange, coord_mul g hg, origin_mul, map_mul, mul_assoc]

/-- Two faithful permutation images on the same set, agreeing on C. Any
nonidentity element of C acts without fixed points. The common point set
is finite when A and B are finite. -/
theorem amalgamate (f : C →* A) (g : C →* B) (hf : Injective f) (hg : Injective g) :
    ∃ (L : A →* Perm (A × B)) (R : B →* Perm (A × B)),
      Injective L ∧ Injective R ∧ (∀ c, L (f c) = R (g c)) ∧
      ∀ c, c ≠ 1 → ∀ x, L (f c) x ≠ x := by
  refine ⟨first A B, (MulAut.conj (twist f g hf hg)).toMonoidHom.comp (second A B),
    ?_, ?_, ?_, ?_⟩
  · intro x y h
    have he := congrArg Prod.fst (Equiv.congr_fun h (1,1))
    change x * 1 = y * 1 at he
    simpa using he
  · apply (MulAut.conj (twist f g hf hg)).injective.comp
    intro x y h
    have he := congrArg Prod.snd (Equiv.congr_fun h (1,1))
    change x * 1 = y * 1 at he
    simpa using he
  · intro c
    change first A B (f c) = twist f g hf hg * second A B (g c) * (twist f g hf hg)⁻¹
    rw [intertwine, mul_inv_cancel_right]
  · intro c hc x h
    have he : f c * x.1 = x.1 := congrArg Prod.fst h
    exact hc (hf (by simpa using mul_right_cancel (he.trans (one_mul x.1).symm)))

end Amalgamation

/-- A free involution on a point set. -/
structure Pairing (Ω : Type*) where
  j : Perm Ω
  invol : Involutive j
  free : ∀ x, j x ≠ x

namespace Pairing
variable {Ω K : Type*} [Field K] (P : Pairing Ω)
open scoped Classical

/-- One representative per pair. -/
def rep (x : Ω) : Ω := Classical.choose (show ∃ y, y = x ∨ y = P.j x from ⟨x, Or.inl rfl⟩)

theorem rep_cases (x : Ω) : P.rep x = x ∨ P.rep x = P.j x :=
  Classical.choose_spec (show ∃ y, y = x ∨ y = P.j x from ⟨x, Or.inl rfl⟩)

theorem rep_j (x : Ω) : P.rep (P.j x) = P.rep x := by
  have pick : ∀ (s t : Ω → Prop) (hs : ∃ y, s y) (ht : ∃ y, t y),
      s = t → Classical.choose hs = Classical.choose ht := by
    intro s t hs ht he
    subst t
    rfl
  exact pick (fun y => y = P.j x ∨ y = P.j (P.j x)) (fun y => y = x ∨ y = P.j x)
    ⟨_, Or.inl rfl⟩ ⟨_, Or.inl rfl⟩ (by funext y; rw [P.invol, or_comm])

theorem rep_rep (x : Ω) : P.rep (P.rep x) = P.rep x := by
  rcases P.rep_cases x with h | h
  · exact congrArg P.rep h
  · exact (congrArg P.rep h).trans (P.rep_j x)

abbrev Index := {x : Ω // P.rep x = x}

def idx (x : Ω) : P.Index := ⟨P.rep x, P.rep_rep x⟩

theorem idx_j (x : Ω) : P.idx (P.j x) = P.idx x := Subtype.ext (P.rep_j x)

theorem idx_rep (i : P.Index) : P.idx i.val = i := Subtype.ext i.property

/-- Coordinates in the basis of differences of paired points. -/
def lift (f : P.Index → K) (x : Ω) : K :=
  if P.rep x = x then f (P.idx x) else -f (P.idx x)

theorem lift_val (f : P.Index → K) (i : P.Index) : P.lift f i.val = f i := by
  rw [lift, if_pos i.property, P.idx_rep]

theorem lift_j (f : P.Index → K) (x : Ω) : P.lift f (P.j x) = -P.lift f x := by
  rw [lift, lift, P.rep_j, P.idx_j]
  rcases P.rep_cases x with h | h
  · rw [if_neg (h.trans_ne (P.free x).symm), if_pos h]
  · rw [if_pos h, if_neg (h.trans_ne (P.free x)), neg_neg]

/-- The entire centralizer can be used in place of its subgroup generated
by the two permutation images. It is finite whenever the point set is. -/
abbrev Central := Subgroup.centralizer ({P.j} : Set (Perm Ω))

def marker : P.Central := ⟨P.j, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩

theorem commute_j (s : P.Central) (x : Ω) :
    s.val (P.j x) = P.j (s.val x) :=
  Equiv.congr_fun (Subgroup.mem_centralizer_singleton_iff.mp s.property) x

theorem idx_move (s : P.Central) (x : Ω) :
    P.idx (s.val (P.rep x)) = P.idx (s.val x) := by
  rcases P.rep_cases x with h | h
  · rw [h]
  · rw [h, P.commute_j, P.idx_j]

def move (s : P.Central) : Perm P.Index where
  toFun i := P.idx (s.val i.val)
  invFun i := P.idx ((s⁻¹).val i.val)
  left_inv := by
    intro i
    change P.idx ((s⁻¹).val (P.rep (s.val i.val))) = i
    rw [P.idx_move]
    exact (congrArg P.idx (s.val.symm_apply_apply i.val)).trans (P.idx_rep i)
  right_inv := by
    intro i
    change P.idx (s.val (P.rep ((s⁻¹).val i.val))) = i
    rw [P.idx_move]
    exact (congrArg P.idx (s.val.apply_symm_apply i.val)).trans (P.idx_rep i)

def shift (s : P.Central) (f : P.Index → K) (i : P.Index) :=
  P.lift f ((s⁻¹).val i.val)

theorem lift_shift (s : P.Central) (f : P.Index → K) (x : Ω) :
    P.lift (P.shift s f) x = P.lift f ((s⁻¹).val x) := by
  by_cases h : P.rep x = x
  · rw [lift, if_pos h, shift]
    change P.lift f ((s⁻¹).val (P.rep x)) = _
    rw [h]
  · have he := (P.rep_cases x).resolve_left h
    rw [lift, if_neg h, shift]
    change -P.lift f ((s⁻¹).val (P.rep x)) = _
    rw [he, P.commute_j, P.lift_j, neg_neg]

theorem shift_mul (s t : P.Central) (f : P.Index → K) :
    P.shift (s * t) f = P.shift s (P.shift t f) := by
  funext i
  rw [shift, shift, P.lift_shift, mul_inv_rev]
  rfl

theorem shift_one (f : P.Index → K) : P.shift 1 f = f := by
  funext i
  rw [shift, inv_one]
  exact P.lift_val f i

/-- The signed permutation representation of the common finite group. -/
def signed (K : Type*) [Field K] :
    P.Central →* ((P.Index → K) ≃ₗ[K] (P.Index → K)) where
  toFun s :=
    { toFun := P.shift s
      invFun := P.shift s⁻¹
      left_inv := by
        intro f
        rw [← P.shift_mul, inv_mul_cancel, P.shift_one]
      right_inv := by
        intro f
        rw [← P.shift_mul, mul_inv_cancel, P.shift_one]
      map_add' := by
        intro f g
        funext i
        simp only [Pi.add_apply, shift, lift]
        split <;> simp [add_comm]
      map_smul' := by
        intro c f
        funext i
        simp only [Pi.smul_apply, shift, lift, RingHom.id_apply]
        split <;> simp }
  map_one' := by
    apply LinearEquiv.ext
    exact P.shift_one
  map_mul' := by
    intro s t
    apply LinearEquiv.ext
    exact P.shift_mul s t

theorem signed_perm (K : Type*) [Field K] (s : P.Central) :
    ∃ e : Perm P.Index, ∀ i, ∃ c : K, (c = 1 ∨ c = -1) ∧
      ∀ f, P.signed K s f i = c * f (e i) := by
  refine ⟨P.move s⁻¹, ?_⟩
  intro i
  by_cases h : P.rep ((s⁻¹).val i.val) = (s⁻¹).val i.val
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro f
    change P.lift f ((s⁻¹).val i.val) = 1 * f (P.idx ((s⁻¹).val i.val))
    rw [lift, if_pos h, one_mul]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    intro f
    change P.lift f ((s⁻¹).val i.val) = -1 * f (P.idx ((s⁻¹).val i.val))
    rw [lift, if_neg h, neg_one_mul]

/-- The common central involution acts by minus the identity. -/
theorem negative (f : P.Index → K) : P.signed K P.marker f = -f := by
  have hm : P.marker⁻¹ = P.marker := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    exact Equiv.ext P.invol
  funext i
  change P.lift f ((P.marker⁻¹).val i.val) = -f i
  rw [hm]
  exact (P.lift_j f i.val).trans (congrArg Neg.neg (P.lift_val f i))

theorem lift_separates (hK : (2 : K) ≠ 0) (x y : Ω)
    (h : ∀ f : P.Index → K, P.lift f x = P.lift f y) : x = y := by
  have hi : P.idx x = P.idx y := by
    by_contra hn
    have he := h (fun i => if i = P.idx x then 1 else 0)
    simp [lift, Ne.symm hn] at he
    split at he <;> simp_all
  have hr : P.rep x = P.rep y := congrArg Subtype.val hi
  have hflip : y ≠ P.j x := by
    intro hy
    subst y
    have he := h (fun _ => 1)
    rw [P.lift_j] at he
    have hneq : (1 : K) ≠ -1 := by
      intro hc
      exact hK (one_add_one_eq_two.symm.trans (eq_neg_iff_add_eq_zero.mp hc))
    unfold lift at he
    split at he <;> simp [hneq, hneq.symm] at he
  rcases P.rep_cases x with hx | hx <;> rcases P.rep_cases y with hy | hy
  · exact hx.symm.trans (hr.trans hy)
  · have he : x = P.j y := hx.symm.trans (hr.trans hy)
    exact False.elim (hflip (by rw [he, P.invol]))
  · exact False.elim (hflip (hy.symm.trans (hr.symm.trans hx)))
  · exact P.j.injective (hx.symm.trans (hr.trans hy))

theorem signed_injective (hK : (2 : K) ≠ 0) : Injective (P.signed K) := by
  intro s t h
  apply inv_injective
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply P.lift_separates hK
  intro f
  rw [← P.lift_shift, ← P.lift_shift]
  exact congrArg (fun e : (P.Index → K) ≃ₗ[K] (P.Index → K) => P.lift (e f) x) h

end Pairing

section Joint
variable {A B C : Type*} [Group A] [Group B] [Group C]

/-- Glue the two given group injections and retain their central involution. -/
theorem central_images (f : C →* A) (g : C →* B) (hf : Injective f) (hg : Injective g)
    (j : C) (hj : j ≠ 1) (hj2 : j * j = 1)
    (hA : ∀ a, a * f j = f j * a) (hB : ∀ b, b * g j = g j * b) :
    ∃ (P : Pairing (A × B)) (u : A →* P.Central) (v : B →* P.Central),
      Injective u ∧ Injective v ∧ (∀ c, u (f c) = v (g c)) ∧ u (f j) = P.marker := by
  obtain ⟨L, R, hL, hR, h, hfree⟩ := amalgamate f g hf hg
  let P : Pairing (A × B) := {
    j := L (f j)
    invol := by
      intro x
      change (L (f j) * L (f j)) x = x
      rw [← map_mul, ← map_mul, hj2, map_one, map_one]
      rfl
    free := hfree j hj }
  have hL' : ∀ a, L a ∈ Subgroup.centralizer ({P.j} : Set (Perm (A × B))) := by
    intro a
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    change L a * L (f j) = L (f j) * L a
    rw [← map_mul, ← map_mul, hA]
  have hR' : ∀ b, R b ∈ Subgroup.centralizer ({P.j} : Set (Perm (A × B))) := by
    intro b
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    change R b * L (f j) = L (f j) * R b
    rw [h, ← map_mul, ← map_mul, hB]
  refine ⟨P, L.codRestrict _ hL', R.codRestrict _ hR', ?_, ?_, ?_, rfl⟩
  · exact fun _ _ he => hL (congrArg Subtype.val he)
  · exact fun _ _ he => hR (congrArg Subtype.val he)
  · exact fun c => Subtype.ext (h c)

/-- The common finite group and a faithful finite signed-permutation model.
The shared element acts as -I on a nonempty space. The subgroup injections
are inputs here; specializing them to the phase and SL₂ is a separate step. -/
theorem finite_marker [Fintype A] [Fintype B] {K : Type*} [Field K] (hK : (2 : K) ≠ 0)
    (f : C →* A) (g : C →* B) (hf : Injective f) (hg : Injective g)
    (j : C) (hj : j ≠ 1) (hj2 : j * j = 1)
    (hA : ∀ a, a * f j = f j * a) (hB : ∀ b, b * g j = g j * b) :
    ∃ (P : Pairing (A × B)) (u : A →* P.Central) (v : B →* P.Central),
      Finite P.Central ∧ Finite P.Index ∧ Nonempty P.Index ∧
      Injective ((P.signed K).comp u) ∧ Injective ((P.signed K).comp v) ∧
      (∀ c, u (f c) = v (g c)) ∧ (∀ x, P.signed K (u (f j)) x = -x) ∧
      ∀ s, ∃ e : Perm P.Index, ∀ i, ∃ c : K, (c = 1 ∨ c = -1) ∧
        ∀ w, P.signed K s w i = c * w (e i) := by
  classical
  obtain ⟨P,u,v,hu,hv,h,hj'⟩ := central_images f g hf hg j hj hj2 hA hB
  refine ⟨P,u,v, inferInstance, inferInstance, ⟨P.idx (1,1)⟩,
    (P.signed_injective hK).comp hu, (P.signed_injective hK).comp hv, h,
    ?_, P.signed_perm K⟩
  rw [hj']
  exact P.negative

end Joint


end
end LinearTest.Marker
