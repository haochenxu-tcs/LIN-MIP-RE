import LinearTest.DrawCommon

/-! A finite marking that separates all distinct chart elements in any
prescribed finite list. This allows different paths to one component
to be distinguished before choosing its partial transport. -/
noncomputable section
namespace LinearTest.Framing.Mark
open Filter Finset Chart Matrix Equiv
open scoped Classical Matrix
variable {d r M : ℕ}

def rep (d r M : ℕ) : Block d r →* Perm (Point d r M) where
  toFun g := Chart.perm g⁻¹
  map_one' := by apply Equiv.ext; intro x; change act x (1 : Block d r)⁻¹ = x; simp
  map_mul' g h := by
    apply Equiv.ext
    intro x
    change act x (g*h)⁻¹ = act (act x h⁻¹) g⁻¹
    rw [_root_.mul_inv_rev,act_mul]

theorem distinguish (x y : ℤ) :
    ∀ᶠ m : ℕ in atTop, ((x : ZMod m) = y → x = y) := by
  filter_upwards [eventually_gt_atTop (x-y).natAbs] with m hm
  intro h
  have hz : ((x-y : ℤ) : ZMod m) = 0 := by simp [h]
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  by_contra hn
  have hn' := Int.natAbs_pos.mpr (sub_ne_zero.mpr hn)
  have he : m ∣ (x-y).natAbs := by
    obtain ⟨a,ha⟩ := hd
    rw [ha,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_right _ _
  exact (not_le_of_gt hm) (Nat.le_of_dvd hn' he)

theorem row (a b : Fin r → ℤ) :
    ∀ᶠ m : ℕ in atTop, red m a = red m b → a = b := by
  have hh : ∀ᶠ m : ℕ in atTop, ∀ i, (a i : ZMod m) = b i → a i = b i :=
    eventually_all.mpr fun i => distinguish _ _
  filter_upwards [hh] with m hm h
  exact funext fun i => hm i (congrFun h i)

theorem matrix (a b : Matrix (Fin d) (Fin r) ℤ) :
    ∀ᶠ m : ℕ in atTop, redMat m a = redMat m b → a = b := by
  have hh : ∀ᶠ m : ℕ in atTop, ∀ i j, (a i j : ZMod m) = b i j → a i j = b i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => distinguish _ _
  filter_upwards [hh] with m hm h
  exact Matrix.ext fun i j => hm i j (congrFun (congrFun h i) j)

theorem recover (a b : Block d r) :
    ∀ᶠ m : ℕ in atTop, (∀ x : Point d r m, act x a = act x b) → a = b := by
  filter_upwards [row a.A b.A,row a.Z b.Z,matrix a.S.val b.S.val,matrix a.B b.B]
    with m ha hz hs hb h
  have h0 := h (0,0)
  simp only [act,zero_vecMul,add_zero,zero_add,Prod.mk.injEq] at h0
  have h1 (i : Fin d) := h (Pi.single i 1,0)
  simp only [act,single_one_vecMul,zero_add,Prod.mk.injEq,h0.1,h0.2,add_right_inj] at h1
  exact Block.ext (ha h0.1) (Subtype.ext (hs (Matrix.ext fun i j =>
    congrFun (h1 i).1 j))) (hb (Matrix.ext fun i j => congrFun (h1 i).2 j)) (hz h0.2)

theorem separate (D : Finset (Block d r)) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Nonempty Q) (φ : Block d r →* Perm Q),
      ∀ g ∈ D, ∀ h ∈ D, ∀ x, φ g x = φ h x → g = h := by
  have he : ∀ᶠ m : ℕ in atTop, ∀ g ∈ D, ∀ h ∈ D,
      (∀ x : Point d r m, act x g⁻¹ = act x h⁻¹) → g⁻¹ = h⁻¹ :=
    (eventually_all_finset _).mpr fun g _ => (eventually_all_finset _).mpr fun h _ =>
      recover g⁻¹ h⁻¹
  obtain ⟨m,hm,h⟩ := ((eventually_gt_atTop (0:ℕ)).and he).exists
  letI : NeZero m := ⟨hm.ne'⟩
  let Q := Perm (Point d r m)
  let φ : Block d r →* Perm Q := (MulAction.toPermHom Q Q).comp (rep d r m)
  refine ⟨Q,inferInstance,⟨1⟩,φ,?_⟩
  intro g hg k hk x hx
  have e : rep d r m g * x = rep d r m k * x := hx
  exact inv_injective (h g hg k hk (fun z => Equiv.congr_fun (mul_right_cancel e) z))

end LinearTest.Framing.Mark
