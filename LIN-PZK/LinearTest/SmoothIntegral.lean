import LinearTest.SmoothEuclid
import LinearTest.SmoothGenerators
import LinearTest.SmoothTag
/-! # Common elementary group input for all three parts of P K.5

Generation of the integral special linear group by unit elementary
matrices and an isomorphism with the elementary group. Generation,
unlike the analytic input for the elementary group, is unconditional.
-/
noncomputable section
namespace LinearTest.Levi
open Chart Tag Matrix
open scoped Matrix
variable {d r s : ℕ}

abbrev Roots (d : ℕ) := {p : Fin d × Fin d // p.1 ≠ p.2}
def unitShears (d : ℕ) (p : Roots d) : SL d := shear p.property 1

theorem shear_mem {i j : Fin d} (h : i ≠ j) (z : ℤ) :
    shear h z ∈ Subgroup.closure (Set.range (unitShears d)) := by
  let S := Subgroup.closure (Set.range (unitShears d))
  have h₁ : shear h 1 ∈ S := Subgroup.subset_closure ⟨⟨(i,j),h⟩,rfl⟩
  have hadd (x y : ℤ) : shear h x * shear h y = shear h (x+y) :=
    Subtype.ext (transvection_mul_transvection_same i j h x y)
  have hz : shear h 0 = 1 := Subtype.ext (transvection_zero i j)
  have hn (n : ℕ) : shear h n ∈ S := by
    induction n with
    | zero => rw [Nat.cast_zero,hz];exact S.one_mem
    | succ n ih => rw [Nat.cast_succ,←hadd];exact S.mul_mem ih h₁
  cases z with
  | ofNat n => exact hn n
  | negSucc n =>
    have he (x : ℤ) : (shear h x)⁻¹ = shear h (-x) :=
      inv_eq_of_mul_eq_one_right (by rw [hadd,add_neg_cancel,hz])
    rw [Int.negSucc_eq,← Nat.cast_succ,←he]
    exact S.inv_mem (hn _)

theorem unitShears_generate (d : ℕ) :
    Subgroup.closure (Set.range (unitShears d)) = ⊤ := by
  let H := Subgroup.closure (Set.range (unitShears d))
  let P := fun A : Integral.Mat d => ∃ x ∈ H, x.val = A
  have step (i j : Fin d) (h : i ≠ j) (c : ℤ)
      (M : Integral.Mat d) (hp : P (transvection i j c * M)) : P M := by
    obtain ⟨x,hx,he⟩ := hp
    refine ⟨shear h (-c) * x,H.mul_mem (shear_mem _ _) hx,?_⟩
    change transvection i j (-c) * x.val = _
    rw [he,← mul_assoc,transvection_mul_transvection_same _ _ h,neg_add_cancel,
      transvection_zero,one_mul]
  apply H.eq_top_iff'.mpr
  intro x
  obtain ⟨y,hy,he⟩ := Integral.eliminate P ⟨1,H.one_mem,rfl⟩ step x.val x.property
  exact (Subtype.ext he : y = x) ▸ hy

theorem chart_all (hd : 2 ≤ d) (r : ℕ) :
    Subgroup.closure (Set.range (chartGen (unitShears d) r)) = ⊤ :=
  chartGen_closure hd _ (unitShears_generate d) r

theorem stabilizer_all (hd : 2 ≤ d) (v : Matrix (Fin r) (Fin s) ℤ)
    (w : Matrix (Fin s) (Fin r) ℤ) (hw : w*v = 1) :
    Subgroup.closure (Set.range (stabilizerGen (unitShears d) v w hw)) = ⊤ :=
  stabilizerGen_closure hd _ (unitShears_generate d) v w hw

def emb (d : ℕ) : SL d →* (Integral.Mat d)ˣ := SpecialLinearGroup.toGL

theorem emb_shear {i j : Fin d} (h : i ≠ j) (z : ℤ) :
    emb d (shear h z) = root h z := Units.ext rfl

theorem emb_mem (g : SL d) : emb d g ∈ EL ℤ (Fin d) := by
  have he : Subgroup.closure (Set.range (unitShears d)) ≤ (EL ℤ (Fin d)).comap (emb d) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨p,rfl⟩
    change emb d (shear p.property 1) ∈ EL ℤ (Fin d)
    rw [emb_shear]
    exact root_mem _ _
  rw [unitShears_generate] at he
  exact he (Subgroup.mem_top g)

def identify (d : ℕ) : SL d ≃* EL ℤ (Fin d) :=
  MulEquiv.ofBijective ((emb d).codRestrict _ emb_mem) (by
    constructor
    · intro x y he
      exact Subtype.ext (congrArg (fun u : EL ℤ (Fin d) => u.val.val) he)
    · intro x
      have he : EL ℤ (Fin d) ≤ (emb d).range := by
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨i,j,h,z,rfl⟩
        exact ⟨_,emb_shear h z⟩
      obtain ⟨g,hg⟩ := he x.property
      exact ⟨g,Subtype.ext hg⟩)

theorem special (h : RelativeT.Property (EL ℤ (Fin d)) ⊤) :
    RelativeT.Property (SL d) ⊤ := by
  intro E _ _ _ π u hu hm
  obtain ⟨v,hv,hfix⟩ := h E (π.comp (identify d).symm.toMonoidHom) u hu
    (fun x => hm ((identify d).symm x))
  refine ⟨v,hv,fun g _ => ?_⟩
  simpa using hfix (identify d g) (Subgroup.mem_top _)

theorem chart_of_elementary (hd : 2 ≤ d)
    (h : RelativeT.Property (EL ℤ (Fin d)) ⊤) (r : ℕ) :
    RelativeT.Property (Chart.Block d r) ⊤ :=
  chart hd (special h) r

theorem stabilizer_of_elementary (hd : 2 ≤ d)
    (h : RelativeT.Property (EL ℤ (Fin d)) ⊤) (v : Matrix (Fin r) (Fin s) ℤ)
    (w : Matrix (Fin s) (Fin r) ℤ) (hw : w*v = 1) :
    RelativeT.Property (stabilizer d v) ⊤ :=
  chart_stabilizer hd (special h) v w hw

end LinearTest.Levi
