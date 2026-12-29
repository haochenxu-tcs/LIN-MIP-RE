import LinearTest.TestHonest

/-!
# Perfect strategies from a finite linear action (P §2.2)

The action group may be infinite. The phase tag uses the finite image on
the algebraic dual. Mark stabilizers, second differences and forbidden
masks can all be checked on the original vector space.
-/
noncomputable section
namespace LinearTest.Test
open Words Parity Equiv SemidirectProduct

variable {I G D V : Type} [Group G] [Fintype D] [DecidableEq D]
  {p : ℕ} [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V]
  (σ : G →* Module.End (ZMod p) V) (v : V) (g : I → Tag.Integral G D)

def DualHonest : Test I → Prop
  | .raw w => Tag.realize (Affine.dual σ) (Affine.signal (ZMod p) V v)
      (word (Atom.orient g) w) = 1
  | .mask l => (∀ a ∈ l, External g a.1) ∧ Character.mask σ (ports (projected g) l) v = 0
  | .second a b => External g a ∧ External g b ∧
      ((σ (word (Atom.orient (projected g)) a) - 1) *
        (σ (word (Atom.orient (projected g)) b) - 1)) v = 0

theorem dual_iff (t : Test I) :
    Honest (Affine.dual σ) (Affine.signal (ZMod p) V v) g t ↔ DualHonest σ v g t := by
  cases t with
  | raw => rfl
  | mask => rw [Honest,DualHonest,Affine.forbidden_signal_iff]
  | second => rw [Honest,DualHonest,Affine.affine_signal_iff]

theorem dual_attained [Finite V] (n L : ℕ) [Fintype I] {t : ℕ} (w : Bits t → Test I) (y : I)
    (hlen : ∀ z, Bounded n L (w z)) (hp : (2 : ZMod p) ≠ 0)
    (hv : v ≠ 0) (hy : g y = Tag.mark G D) (hw : ∀ z, DualHonest σ v g (w z)) :
    Game.attained (game p n L w y) := by
  letI : Finite (V →ₗ[ZMod p] ZMod p) :=
    Finite.of_injective (fun l : V →ₗ[ZMod p] ZMod p => (l : V → ZMod p))
      DFunLike.coe_injective
  exact tag_attained (Affine.dual σ) (Affine.signal (ZMod p) V v) g n L w y hlen hp
    (mt (Affine.signal_eq_zero_iff v).mp hv) hy (fun z => (dual_iff σ v g _).mpr (hw z))

theorem raw_identity (a : W I) (h : word (Atom.orient g) a = 1) :
    DualHonest σ v g (.raw a) := by rw [DualHonest,h,map_one]

def fixWord (y : I) (a : W I) : W I := a ++ [(y,true)] ++ inv a ++ [(y,false)]

theorem fixed (y : I) (hy : g y = Tag.mark G D) (a : W I)
    (ha : External g a) (hv : σ (word (Atom.orient (projected g)) a) v = v) :
    DualHonest σ v g (.raw (fixWord y a)) := by
  let ρ := Affine.dual σ
  let f := Affine.signal (ZMod p) V v
  let s := word (Atom.orient (projected g)) a
  have hfix : (fun x => f (ρ.range.subtype ((ρ.rangeRestrict s)⁻¹) x)) = f := by
    rw [← map_inv]
    exact Affine.signal_fixed σ s v hv
  change Tag.realize ρ f (word _ _) = 1
  unfold External at ha
  rw [fixWord,MarkerWord.append,MarkerWord.append,MarkerWord.append,inv_eval,ha,
    show word (Atom.orient g) [(y,true)] = g y by rw [word,word,mul_one]; rfl,
    show word (Atom.orient g) [(y,false)] = (g y)⁻¹ by rw [word,word,mul_one]; rfl,
    hy,map_mul,map_mul,map_mul,map_inv,map_inv,Tag.realize_external,
    Tag.realize_mark,Tag.phase_conj,hfix,mul_inv_cancel]

theorem order_word (y : I) (hy : g y = Tag.mark G D) (hv : v ≠ 0) :
    DualHonest σ v g (.raw (List.replicate p (y,true))) := by
  rw [DualHonest,pow_eval,hy,map_pow]
  have hn : Affine.signal (ZMod p) V v ≠ 0 := mt (Affine.signal_eq_zero_iff v).mp hv
  exact (orderOf_dvd_iff_pow_eq_one.mp
    (dvd_of_eq (Tag.realize_order (D := D) (Affine.dual σ) _ hn)))

end LinearTest.Test
