import LinearTest.Distance
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith

/-!
# The finite group of separated labels (P J.3)

The equivalence classes consist of low-defect elements at distance less
than one half. Products use improved representatives. The estimates for
changing representatives and for associativity are kept separate.
-/
noncomputable section
namespace LinearTest.LabelQuotient

variable {G : Type} [Group G] [Fintype G]

theorem build {d : G → G → ℝ} (hd : BiInvariant d)
    (Δ : G → ℝ) (hone : Δ 1 = 0) (hinv : ∀ x, Δ x⁻¹ = Δ x)
    (hmul : ∀ x y, Δ (x*y) ≤ Δ x + Δ y)
    {ε C ρ q r : ℝ} (he : 0 ≤ ε) (hc : 0 ≤ C)
    (hρ : 2 * ε ≤ ρ) (hr : r = (2*C + 1)*ε)
    (hsmall : 2*q + 2*r < 1/2) (hassoc : 4*r < 1/2)
    (hgap : ∀ x y, Δ x ≤ ε → Δ y ≤ ε → d x y ≤ q ∨ 1-q ≤ d x y)
    (himp : ∀ x, Δ x ≤ ρ → ∃ y, Δ y ≤ ε ∧ d x y ≤ C*Δ x + ε) :
    ∃ (H : Type) (_ : Group H) (_ : Fintype H) (u : H → G),
      u 1 = 1 ∧ (∀ a b, d (u (a*b)) (u a * u b) ≤ q+r) ∧
      (∀ a, Δ (u a) ≤ ε) ∧ (∀ a b, a ≠ b → 1-q ≤ d (u a) (u b)) ∧
      ∀ x, Δ x ≤ ρ → ∃ a, d (u a) x ≤ C*Δ x + ε + q := by
  classical
  have hr₀ : 0 ≤ r := by rw [hr]; exact mul_nonneg (by linarith) he
  let B := {x : G // Δ x ≤ ε}
  have near (x y : B) (h : d x.val y.val < 1/2) : d x.val y.val ≤ q := by
    rcases hgap x.val y.val x.property y.property with hl|hl
    · exact hl
    · linarith
  let s : Setoid B := {
    r := fun x y => d x.val y.val < 1/2
    iseqv := ⟨fun x => by rw [hd.self]; norm_num,
      fun {x y} h => by rw [hd.symm]; exact h,
      fun {x y z} h h' => by
        linarith only [hd.triangle x.val y.val z.val,near x y h,near y z h',hr₀,hsmall]⟩ }
  let H := Quotient s
  let cls : B → H := Quotient.mk s
  have same {x y : B} (h : d x.val y.val < 1/2) : cls x = cls y := Quotient.sound h
  let e : B := ⟨1, by rwa [hone]⟩
  let u (a : H) : B := if a = cls e then e else Quotient.out a
  have ucls (a : H) : cls (u a) = a := by
    unfold u
    split
    · exact (by assumption : a = cls e).symm
    · exact Quotient.out_eq _
  have uid : u (cls e) = e := if_pos rfl
  have choose_close (x : B) : d (u (cls x)).val x.val ≤ q :=
    near _ _ (Quotient.exact (ucls (cls x)))
  have improve (x y : B) : ∃ z : B, d z.val (x.val*y.val) ≤ r := by
    have hxy := (hmul x.val y.val).trans (add_le_add x.property y.property)
    obtain ⟨z,hz,hz'⟩ := himp (x.val*y.val) (by linarith only [hxy,hρ])
    refine ⟨⟨z,hz⟩,?_⟩
    rw [hd.symm,hr]
    exact hz'.trans (by linarith only [mul_le_mul_of_nonneg_left hxy hc])
  choose p hp using improve
  let mul (a b : H) := cls (p (u a) (u b))
  have prod_cls (x y : B) : cls (p x y) = mul (cls x) (cls y) := by
    apply same
    have hm := (hd.mul _ _ _ _).trans (add_le_add (choose_close x) (choose_close y))
    let X := u (cls x)
    let Y := u (cls y)
    rw [hd.symm]
    exact (hd.triangle _ (X.val*Y.val) _).trans_lt (by
      have ht := hd.triangle (X.val*Y.val) (x.val*y.val) (p x y).val
      rw [hd.symm (x.val*y.val) (p x y).val] at ht
      linarith only [ht,hm,hp x y,hp X Y,hsmall])
  have assoc (a b c : H) : mul (mul a b) c = mul a (mul b c) := by
    have left : cls (p (p (u a) (u b)) (u c)) = mul (mul a b) c := by
      rw [prod_cls,ucls]
    have right : cls (p (u a) (p (u b) (u c))) = mul a (mul b c) := by
      rw [prod_cls,ucls]
    rw [← left, ← right]
    apply same
    let x := u a
    let y := u b
    let z := u c
    have hl : d (p (p x y) z).val (x.val*y.val*z.val) ≤ r+r := by
      apply (hd.triangle _ ((p x y).val*z.val) _).trans
      rw [hd.right]
      exact add_le_add (hp _ _) (hp _ _)
    have ht : d (p x (p y z)).val (x.val*y.val*z.val) ≤ r+r := by
      rw [mul_assoc]
      apply (hd.triangle _ (x.val*(p y z).val) _).trans
      rw [hd.left]
      exact add_le_add (hp _ _) (hp _ _)
    refine (hd.triangle _ (x.val*y.val*z.val) _).trans_lt ?_
    rw [hd.symm (x.val*y.val*z.val)]
    exact (add_le_add hl ht).trans_lt (by linarith only [hassoc])
  let inverse (x : B) : B := ⟨x.val⁻¹, by rw [hinv]; exact x.property⟩
  have hunit (x y z : B) (h : x.val * y.val = z.val) : mul (cls x) (cls y) = cls z := by
    rw [← prod_cls]
    apply same
    rw [← h]
    exact (hp _ _).trans_lt (by linarith only [hassoc])
  letI : Group H := {
    mul := mul
    one := cls e
    inv := fun a => cls (inverse (u a))
    mul_assoc := assoc
    one_mul := fun a => by simpa only [ucls] using hunit e (u a) (u a) (one_mul _)
    mul_one := fun a => by simpa only [ucls] using hunit (u a) e (u a) (mul_one _)
    inv_mul_cancel := fun a => by
      simpa only [ucls] using hunit (inverse (u a)) (u a) e (inv_mul_cancel _) }
  letI : Fintype H := Fintype.ofSurjective cls (fun a => ⟨u a,ucls a⟩)
  refine ⟨H,inferInstance,inferInstance,fun a => (u a).val,
    congrArg Subtype.val uid,?_,fun a => (u a).property,?_,?_⟩
  · intro a b
    refine (hd.triangle _ (p (u a) (u b)).val _).trans ?_
    exact add_le_add (choose_close _) (hp _ _)
  · intro a b hab
    refine (hgap _ _ (u a).property (u b).property).resolve_left ?_
    intro h
    exact hab ((ucls a).symm.trans ((same (h.trans_lt (by linarith))).trans (ucls b)))
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := himp x hx
    let z : B := ⟨y,hy⟩
    refine ⟨cls z, (hd.triangle _ y _).trans ?_⟩
    rw [hd.symm y x, add_comm (C * Δ x + ε)]
    exact add_le_add (choose_close z) hxy

end LinearTest.LabelQuotient
