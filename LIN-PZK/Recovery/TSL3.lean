import Recovery.TMatrixData
import LinearTest.DrawGenerators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Recovery.TCertificate
import Recovery.TAnalytic

/-! # Signed permutations on SL₃(ℤ)

The action permutes all twelve generators, and the resulting
displacement sums are invariant under every signed permutation. -/
noncomputable section
namespace LinearTest.Kazhdan
open Draw Finset

theorem same_eq {x y : Raw} (h : same x y = true) : x = y := by
  unfold same at h
  rw [decide_eq_true_eq] at h
  rcases h with ⟨a,b,c,d,e,f,g,k,l⟩
  funext i j
  fin_cases i <;> fin_cases j <;> assumption

theorem allOf_eq {f : ℕ → Bool} {n : ℕ} (h : allOf f n = true)
    (i : Fin n) : f i.val = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [allOf,Bool.and_eq_true] at h
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact h.1
    · exact ih h.2 j

theorem bij {X : Type} [Fintype X] {f : X → X} (hf : Function.Injective f) :
    Function.Bijective f := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,rfl⟩

def perm (a : Sym) := Equiv.ofBijective a.val.1
    (bij (fun i j => a.property i j))

def bit (a : Sym) := a.val.2

def mix (x y : Bool) := if x then y else !y

theorem mix_cancel (x y z : Bool) : mix x z = mix y z → x = y := by
  cases x <;> cases y <;> cases z <;> decide

theorem mix_val (x y : Bool) : sgn (mix x y) = sgn x * sgn y := by
  cases x <;> cases y <;> decide

def combine (b a : Sym) : Sym :=
  ⟨(fun i => perm b (perm a i),fun i => mix (bit a i) (bit b (perm a i))),
    fun _ _ h => (perm a).injective ((perm b).injective h)⟩

theorem combine_bij (b : Sym) : Function.Bijective (combine b) := by
  classical
  apply bij
  intro a c h
  have hp (i : N) : perm a i = perm c i :=
    (perm b).injective (congrArg (fun v : Sym => v.val.1 i) h)
  apply Subtype.ext
  apply Prod.ext
  · exact funext hp
  · funext i
    have he : mix (bit a i) (bit b (perm a i)) = mix (bit c i) (bit b (perm c i)) :=
      congrArg (fun v : Sym => v.val.2 i) h
    rw [hp] at he
    exact mix_cancel _ _ _ he

def move (a : Sym) (c : Idx) : Idx :=
  let i := (perm a).symm c.1
  let j := (perm a).symm c.2.1
  (i,j,mix (mix c.2.2 (bit a i)) (bit a j))

theorem move_ne (a : Sym) (c : Idx) (h : c.1 ≠ c.2.1) :
    (move a c).1 ≠ (move a c).2.1 := (perm a).symm.injective.ne h

theorem move_inj (a : Sym) : Function.Injective (move a) := by
  rintro ⟨i,j,b⟩ ⟨k,l,d⟩ h
  simp only [move,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at h
  rcases h with ⟨rfl,rfl,h⟩
  have : b = d := mix_cancel _ _ _ (mix_cancel _ _ _ h)
  rw [this]

def rawMat (x : Raw) : Mat ℤ := Matrix.of x

theorem raw_one : rawMat delta = 1 := by
  ext i j
  rw [Matrix.one_apply]
  rfl

theorem raw_mul (x y : Raw) : rawMat (times x y) = rawMat x * rawMat y := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_three]
  rfl

theorem raw_basic (c : Idx) : rawMat (basic c) =
    Matrix.transvection c.1 c.2.1 (sgn c.2.2) := by
  ext i j
  simp [rawMat,basic,delta,Matrix.transvection,Matrix.one_apply,Matrix.stdBasisMatrix,eq_comm]

theorem raw_det (x : RawG) : (rawMat x.val).det = 1 := by
  rw [Matrix.det_fin_three]
  exact x.property

def lift (x : RawG) : Gamma := ⟨rawMat x.val,raw_det x⟩

theorem lift_unity : lift unity = 1 := Subtype.ext raw_one

theorem transform_one (a : Sym) : transform a delta = delta := by
  funext i j
  change sgn (bit a i) * sgn (bit a j) * delta (perm a i) (perm a j) = _
  simp only [delta,Equiv.apply_eq_iff_eq]
  split
  · subst j
    cases bit a i <;> decide
  · rw [mul_zero]

theorem transform_basic (a : Sym) (c : Idx) :
    transform a (basic c) = basic (move a c) := by
  funext i j
  have ht := congrFun (congrFun (transform_one a) i) j
  change sgn (bit a i) * sgn (bit a j) * delta (perm a i) (perm a j) = delta i j at ht
  change sgn (bit a i) * sgn (bit a j) * basic c (perm a i) (perm a j) = _
  simp only [basic,mul_add,ht,move,Equiv.symm_apply_eq,mix_val]
  split
  · rename_i h
    rw [h.1,h.2,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    ring
  · rw [mul_zero]

theorem transform_mul (a : Sym) (x y : Mat ℤ) :
    rawMat (transform a (x*y)) = rawMat (transform a x) * rawMat (transform a y) := by
  ext i j
  change sgn (bit a i) * sgn (bit a j) * (x*y) (perm a i) (perm a j) = _
  rw [Matrix.mul_apply,mul_sum,Matrix.mul_apply]
  symm
  refine Fintype.sum_bijective (perm a) (perm a).bijective _ _ ?_
  intro k
  change (sgn (bit a i) * sgn (bit a k) * x (perm a i) (perm a k)) *
    (sgn (bit a k) * sgn (bit a j) * y (perm a k) (perm a j)) = _
  cases bit a k <;> simp only [sgn,Bool.false_eq_true,if_false,if_true] <;> ring

theorem transform_id (a : Sym) : rawMat (transform a (1 : Mat ℤ)) = 1 := by
  rw [← raw_one]
  change rawMat (transform a delta) = _
  rw [transform_one]

theorem transform_det (a : Sym) (x : Gamma) : (rawMat (transform a x.val)).det = 1 := by
  have hx : x ∈ Subgroup.closure (Set.range Draw.choose) := by rw [choose_generates]; trivial
  induction hx using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨z,rfl⟩
    let k := Flat.bitsEquiv 4 z
    let c : Idx := ((indices k).1,(indices k).2,decide (k.val < 8))
    have he : (Draw.choose z).val = rawMat (basic c) := by rw [raw_basic]; rfl
    rw [he]
    change (rawMat (transform a (basic c))).det = 1
    rw [transform_basic,raw_basic]
    exact Matrix.det_transvection_of_ne _ _ (move_ne a c (indices_ne k)) _
  | one =>
    change (rawMat (transform a (1:Mat ℤ))).det = 1
    rw [transform_id,Matrix.det_one]
  | mul g h _ _ hg hh =>
    change (rawMat (transform a (g.val*h.val))).det = 1
    rw [transform_mul,Matrix.det_mul,hg,hh,one_mul]
  | inv g _ hg =>
    have he : g.val * (g⁻¹).val = 1 :=
      congrArg (fun y : Gamma => y.val) (mul_inv_cancel g)
    have e := congrArg (fun y : Mat ℤ => (rawMat (transform a y)).det) he
    dsimp only at e
    rwa [transform_mul,transform_id,Matrix.det_mul,Matrix.det_one,hg,one_mul] at e

def act (a : Sym) : Gamma →* Gamma where
  toFun x := ⟨rawMat (transform a x.val),transform_det a x⟩
  map_one' := Subtype.ext (transform_id a)
  map_mul' x y := Subtype.ext (transform_mul a x.val y.val)

theorem act_neutral (g : Gamma) : act neutral g = g := by
  apply Subtype.ext
  ext i j
  change (1 : ℤ) * 1 * g.val i j = _
  rw [one_mul,one_mul]

theorem act_combine (a b : Sym) (g : Gamma) :
    act a (act b g) = act (combine b a) g := by
  apply Subtype.ext
  ext i j
  change sgn (bit a i) * sgn (bit a j) *
    (sgn (bit b (perm a i)) * sgn (bit b (perm a j)) * g.val (perm b (perm a i)) (perm b (perm a j))) =
    sgn (mix (bit a i) (bit b (perm a i))) * sgn (mix (bit a j) (bit b (perm a j))) *
      g.val (perm b (perm a i)) (perm b (perm a j))
  rw [mix_val,mix_val]
  ring

end LinearTest.Kazhdan

end

/-! # The certificate uses exactly the signed elementary matrices -/
noncomputable section
namespace LinearTest.Kazhdan
open Draw

set_option maxHeartbeats 2000000 in
theorem surject_idx : ∀ i j : N, i ≠ j → ∀ b : Bool, ∃ k : Fin 12,
    index k.val = (i,j,b) := by decide +kernel

def S (i : Fin 12) := lift (refElt i.val)

def W (i : Fin 23) := lift (auxElt i.val)

theorem S_val (i : Fin 12) : (S i).val = rawMat (basic (index i.val)) :=
  congrArg rawMat (same_eq (allOf_eq ref_idx i))

theorem S_shear (i : Fin 12) :
    S i = shear (idx_ne i) (sgn (index i.val).2.2) := by
  apply Subtype.ext
  rw [S_val,raw_basic]
  rfl

theorem S_generates : Subgroup.closure (Set.range S) = ⊤ := by
  apply top_unique
  rw [← choose_generates]
  apply Subgroup.closure_mono
  rintro _ ⟨z,rfl⟩
  let k := Flat.bitsEquiv 4 z
  obtain ⟨i,hi⟩ := surject_idx _ _ (indices_ne k) (decide (k.val < 8))
  refine ⟨i,?_⟩
  apply Subtype.ext
  rw [S_val,hi,raw_basic]
  rfl

theorem S_sum_bij {F : Type} [AddCommMonoid F] (f : Gamma → F)
    (φ : Gamma → Gamma) (p : Idx → Idx)
    (hp : Function.Injective p)
    (hne : ∀ c, c.1 ≠ c.2.1 → (p c).1 ≠ (p c).2.1)
    (hφ : ∀ i : Fin 12, (φ (S i)).val = rawMat (basic (p (index i.val)))) :
    (∑ i, f (φ (S i))) = ∑ i, f (S i) := by
  have step (i : Fin 12) : ∃ j : Fin 12, index j.val = p (index i.val) :=
    surject_idx _ _ (hne _ (idx_ne i)) _
  choose g hg using step
  refine Fintype.sum_bijective g (bij ?_) _ _ ?_
  · intro i j h
    apply inject_idx
    apply hp
    rw [← hg,← hg,h]
  · intro i
    apply congrArg f
    apply Subtype.ext
    rw [hφ,S_val,hg]

theorem S_sum_act {F : Type} [AddCommMonoid F] (f : Gamma → F) (a : Sym) :
    (∑ i, f (act a (S i))) = ∑ i, f (S i) := by
  refine S_sum_bij f (act a) (move a) (move_inj a) (move_ne a) ?_
  intro i
  change rawMat (transform a (S i).val) = _
  rw [S_val]
  exact congrArg rawMat (transform_basic _ _)

theorem S_sum_inv {F : Type} [AddCommMonoid F] (f : Gamma → F) :
    (∑ i, f ((S i)⁻¹)) = ∑ i, f (S i) := by
  refine S_sum_bij f Inv.inv (fun c => (c.1,c.2.1,!c.2.2)) ?_ (fun _ h => h) ?_
  · rintro ⟨i,j,b⟩ ⟨k,l,c⟩
    simp
  · intro i
    rw [S_shear,shear_inv,raw_basic]
    have he (b : Bool) : sgn (!b) = -sgn b := by cases b <;> decide
    dsimp only
    rw [he]
    rfl

end LinearTest.Kazhdan

end

/-! # Evaluation of the orbit witnesses for invariant displacements -/
noncomputable section
namespace LinearTest.Kazhdan
open Draw

def Invariant (d : Gamma → ℝ) : Prop :=
  (∀ a g, d (act a g) = d g) ∧ (∀ g, d (g⁻¹) = d g)

theorem test_spec {d : Gamma → ℝ} (hd : Invariant d) {x y : RawG}
    {k : ℕ} {w : ℕ × Bool} (h : test x y k w = true) :
    d ((lift x)⁻¹ * lift y) = d (lift (rep k)) := by
  let a := symmetry w.1
  have key (p q : RawG) (e : times (transform a p.val) (rep k).val = transform a q.val) :
      d ((lift p)⁻¹ * lift q) = d (lift (rep k)) := by
    have h1 : act a (lift p) * lift (rep k) = act a (lift q) := by
      apply Subtype.ext
      exact (raw_mul _ _).symm.trans (congrArg rawMat e)
    rw [← hd.1 a,map_mul,map_inv,← h1,inv_mul_cancel_left]
  unfold test at h
  cases e : w.2 with
  | false =>
    simp only [e,Bool.false_eq_true,if_false] at h
    exact key _ _ (same_eq h)
  | true =>
    simp only [e,if_true] at h
    rw [← hd.2,mul_inv_rev,inv_inv]
    exact key _ _ (same_eq h)

theorem labels {d : Gamma → ℝ} (hd : Invariant d) {n : ℕ} (X : ℕ → RawG)
    (t : ℕ → ℕ) (b : ℕ → ℕ → ℕ) (u : ℕ → ℕ × Bool)
    (v : ℕ → List (ℕ × Bool))
    (init : allOf (fun i => test unity (X i) (t i) (u i)) n = true)
    (pairs : allOf (fun i => allOf (fun j =>
        test (X i) (X j) (b i j) ((v i).getD j (0,true))) n) n = true) :
    labelsOK d (fun i => d (lift (rep i))) (fun i : Fin n => lift (X i.val)) t b := by
  constructor
  · intro i
    have h := test_spec hd (allOf_eq init i)
    rwa [lift_unity,inv_one,one_mul] at h
  · intro i j
    exact test_spec hd (allOf_eq (allOf_eq pairs i) j)

theorem ref_ok {d : Gamma → ℝ} (hd : Invariant d) :
    labelsOK d (fun i => d (lift (rep i))) S refLabels refB :=
  labels hd refElt refLabels refB refInit refWitnesses ref_init ref_test

theorem aux_ok {d : Gamma → ℝ} (hd : Invariant d) :
    labelsOK d (fun i => d (lift (rep i))) W auxLabels auxB :=
  labels hd auxElt auxLabels auxB auxInit auxWitnesses aux_init aux_test

theorem orbit_bound {d : Gamma → ℝ} (hd : Invariant d) (hp : PSD d)
    (hn : ∀ g, 0 ≤ d g) (he : d 1 = 0) (i : Fin 12) :
    d (S i) ≤ 10000000000000000 * ∑ j, ∑ k, kernel d (S j) (S k) := by
  have h₀ : lift (rep 0) = 1 := by
    rw [← lift_unity]
    exact congrArg lift (Subtype.ext (same_eq rep_zero))
  have hi := (ref_ok hd).1 i
  rw [ref_labels] at hi
  rw [hi]
  exact certificate d hp (fun i => d (lift (rep i))) (fun _ => hn _) (by exact (congrArg d h₀).trans he) S W (ref_ok hd) (aux_ok hd)

end LinearTest.Kazhdan

end

/-! # Property (T) for SL₃(ℤ)

All numerical matrix and positivity checks take place in the kernel.
The proof works for every complex Hilbert space as in RelativeT.Property. -/
noncomputable section
namespace LinearTest.Kazhdan
open Draw Finset RelativeT Smooth
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (π : Gamma →* (E ≃ₗᵢ[ℂ] E)) (x : E)

def average (g : Gamma) : ℝ := ∑ a : Sym, distance (π.comp (act a)) x g

theorem average_nonneg (g : Gamma) : 0 ≤ average π x g :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem average_one : average π x 1 = 0 := by
  apply sum_eq_zero
  intro a _
  rw [distance,map_one]
  change ‖x - x‖^2 = 0
  rw [sub_self,norm_zero]
  norm_num

theorem distance_inv (g : Gamma) : distance π x (g⁻¹) = distance π x g := by
  unfold distance
  rw [← (π g).norm_map (π (g⁻¹) x - x),map_sub,← act_mul,mul_inv_cancel,map_one]
  exact congrArg (· ^ 2) (norm_sub_rev x (π g x))

theorem average_invariant : Invariant (average π x) := by
  constructor
  · intro b g
    unfold average
    refine Fintype.sum_bijective _ (combine_bij b) _ _ ?_
    intro a
    change distance π x (act a (act b g)) = distance π x (act (combine b a) g)
    rw [act_combine]
  · intro g
    exact sum_congr rfl fun a _ => distance_inv (π.comp (act a)) x g

theorem average_psd : PSD (average π x) :=
  psd_sum (fun a : Sym => distance (π.comp (act a)) x) fun _ => psd _ _

theorem average_dom (g : Gamma) : distance π x g ≤ average π x g := by
  have h : distance (π.comp (act neutral)) x g ≤ average π x g :=
    single_le_sum (f := fun a : Sym => distance (π.comp (act a)) x g)
      (fun _ _ => sq_nonneg _) (mem_univ neutral)
  change distance π x (act neutral g) ≤ _ at h
  rwa [act_neutral] at h

def drift := ∑ i, (π (S i) x - x)

theorem total_sym (a : Sym) :
    (∑ i, ∑ j, kernel (distance (π.comp (act a)) x) (S i) (S j)) =
    2 * ‖drift π x‖^2 := by
  have h := quad (π.comp (act a)) x S (fun _ => 1)
  simp only [mul_one,Int.cast_one,one_mul,one_smul,MonoidHom.comp_apply] at h
  rw [h, S_sum_act (fun g => π g x - x) a]
  rfl

theorem total_average :
    (∑ i, ∑ j, kernel (average π x) (S i) (S j)) =
    (Fintype.card Sym:ℝ) * (2 * ‖drift π x‖^2) := by
  have e (g h : Gamma) : kernel (average π x) g h =
      ∑ a, kernel (distance (π.comp (act a)) x) g h := by
    rw [kernel,average,average,average,← sum_add_distrib,← sum_sub_distrib]
    rfl
  simp only [e]
  simp_rw [show ∀ i, (∑ j, ∑ a, kernel (distance (π.comp (act a)) x) (S i) (S j)) =
      ∑ a, ∑ j, kernel (distance (π.comp (act a)) x) (S i) (S j) from
        fun _ => sum_comm]
  rw [sum_comm]
  simp only [total_sym,sum_const,card_univ,nsmul_eq_mul]

theorem lap_eq : lap (π ∘ S) x = -(drift π x + drift π x) := by
  have hx (i : Fin 12) : (π (S i)).symm (π (S i) x - x) = -(π ((S i)⁻¹) x - x) := by
    rw [map_sub,LinearIsometryEquiv.symm_apply_apply,map_inv,neg_sub]
    rfl
  simp only [lap,Function.comp_apply,hx]
  rw [sum_sub_distrib,sum_neg_distrib,S_sum_inv (fun g => π g x - x)]
  unfold drift
  abel

theorem lap_sq : ‖lap (π ∘ S) x‖^2 = 4 * ‖drift π x‖^2 := by
  rw [lap_eq,norm_neg,← two_smul ℂ (drift π x),norm_smul,mul_pow]
  norm_num

def constant : ℝ := 60000000000000000 * (Fintype.card Sym:ℝ)

theorem coercive : power (π ∘ S) x ≤ constant * ‖lap (π ∘ S) x‖^2 := by
  have h (i : Fin 12) : ‖(π ∘ S) i x - x‖^2 ≤
      10000000000000000 * ((Fintype.card Sym : ℝ) * (2 * ‖drift π x‖^2)) := by
    rw [← total_average]
    exact (average_dom π x (S i)).trans (orbit_bound (average_invariant π x)
      (average_psd π x) (average_nonneg π x) (average_one π x) i)
  unfold power
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,constant,lap_sq]
  norm_num
  exact le_of_eq (by ring)

theorem sl3_property : RelativeT.Property Draw.Gamma ⊤ := by
  haveI : Nonempty Sym := ⟨neutral⟩
  refine property S S_generates constant ?_ ?_
  · unfold constant
    exact mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)
  · intro F _ _ _ ρ v
    exact coercive ρ v

end LinearTest.Kazhdan

end
