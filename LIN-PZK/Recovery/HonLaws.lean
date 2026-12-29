import Recovery.HonChecks

/-! # Evaluation of the phase, chart and cyclic root laws -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 240000
namespace LinearTest.Hon
open Draw Test Words BitGame SemidirectProduct ChartsRecovery
open scoped Classical

variable {r k : ℕ} {O J H : Type} [Fintype J] [Fintype H]
  (B : Family r k O J) (i : ℕ) (V : O → Shape r)
  (M p : ℕ) [Fact p.Prime] (f : (B.plan i).HonestTable V M)
  (T : Three → H → Ent (B.plan i) M p)

def reduce (r m : ℕ) : ChartGroup r →* Motion r m where
  toFun g := (g.1,reduction m g.2)
  map_one' := Prod.ext rfl (map_one _)
  map_mul' _ _ := Prod.ext rfl (map_mul _ _ _)

theorem reduce_chart (m : ℕ) (g : Ground r) :
    reduce r m (motion (.inl g)) = (ground r g,1) := by
  change (ground r g,reduction m 1) = _
  rw [map_one]

theorem eval_mark : model B i V M p f T none =
    Tag.mark (Act (B.plan i) M p) Three := rfl

theorem eval_chart (g : Ground r) :
    model B i V M p f T (chartName g) = (B.plan i).embed V M p f (ground r g,1) :=
  rfl

theorem eval_ext (a : AnchorSet) : model B i V M p f T (extName a) =
    (B.plan i).embed V M p f (1,reduction (B.plan i).m a.val) :=
  rfl

theorem eval_control (a : Controls r) :
    model B i V M p f T (control a) =
      (B.plan i).embed V M p f (reduce r (B.plan i).m (motion a)) := by
  cases a with
  | inl g => rw [reduce_chart]; exact eval_chart _ _ _ _ _ _ _ _
  | inr a => exact eval_ext _ _ _ _ _ _ _ _

theorem eval_ground (w : W (Ground r)) :
    word (Atom.orient (model B i V M p f T)) (rename chartName w) =
      (B.plan i).embed V M p f (word (Atom.orient (ground r)) w,1) := by
  rw [rename_eval]
  simp only [eval_chart]
  exact word_hom (((B.plan i).embed V M p f).comp
    (MonoidHom.inl (Chart.Block 3 r) (GroupAt (B.plan i).m))) (ground r) w

theorem eval_root (a : Three) (h : H) :
    model B i V M p f T (rootName a h) =
      inr (shear p (action r (B.plan i).m M) a (T a h)) :=
  rfl

theorem eval_bit (j : J) :
    model B i V M p f T (bitName j) =
      inr (act p (action r (B.plan i).m M) ((B.plan i).paint V M f)
        (inl (Tag.Bits.originalMark (ZMod 2) _ Three (B.e i j)))) :=
  rfl

theorem ext_single {X G : Type} [Group G] (u : X → Tag.Integral G Three) (a : X)
    (g : G) (h : u a = inr g) : External u (single a) := by
  rw [External,eval_single,eval_single,projected,h]
  rfl

theorem order_valid : (order r k p J H).Valid B i V M p f T :=
  fun _ => order_word _ _ _ none (eval_mark B i V M p f T)
    (marked_ne p (action r (B.plan i).m M) (B.plan i).J)

theorem fixed_valid : (fixed r k J H).Valid B i V M p f T := by
  intro a
  apply Test.fixed _ _ _ none (eval_mark B i V M p f T) (single (control a))
  · exact ext_single _ _ _ (eval_control B i V M p f T a)
  · rw [eval_single,projected,eval_control]
    exact BitGame.fixed p (action r (B.plan i).m M) ((B.plan i).paint V M f) _

theorem colors_valid : (colors r k J H).Valid B i V M p f T := by
  intro a
  change DualHonest _ _ _ (if 1 ≤ k then colorGuard (single (control a)) else .raw [])
  split
  · refine ⟨?_,?_⟩
    · intro b hb
      obtain rfl := List.mem_singleton.mp hb
      exact ext_single _ _ _ (eval_control B i V M p f T a)
    · simp only [Test.ports,List.map_cons,List.map_nil,eval_single,projected,eval_control,
        Character.mask_cons]
      let ρ := action r (B.plan i).m M
      let b := (B.plan i).paint V M f
      let g := reduce r (B.plan i).m (motion a)
      let v := marked p ρ (B.plan i).J
      change (2 : ZMod p)⁻¹ • (v + Character.sign (ZMod p) true •
        lin p ρ (B.plan i).J (act p ρ b (inr g)) v) = 0
      rw [BitGame.fixed p ρ b g]
      simp [Character.sign,v]
  · exact raw_identity _ _ _ [] rfl

theorem split_valid : (splitChart r k J H).Valid B i V M p f T := by
  apply valid_raw
  rintro ⟨g,a⟩
  apply eval_commute
  rw [eval_single,eval_chart,eval_ext]
  apply Commute.map
  change (_, _) * (_, _) = _
  simp

theorem relators_valid (R : Relators r J H) : (relations k R).Valid B i V M p f T := by
  apply both_valid
  · apply valid_raw
    intro w
    rw [show model B i V M p f T = fun a => specialize (outer B i V M p f T) (value a) from
      funext fun a => evaluate_eq _ a]
    rw [word_hom,w.val.property,map_one]
  · apply valid_raw
    intro w
    rw [rename_eval]
    simp only [eval_control]
    rw [word_hom,word_hom,w.val.property,map_one,map_one]

theorem additions_valid [Add H] (hT : ∀ a h u, T a (h+u) = T a h + T a u) :
    (additions r k J H).Valid B i V M p f T := by
  apply valid_raw
  rintro ⟨a,h,u⟩
  simp only [rel,MarkerWord.append,inv_eval,eval_single,word,Atom.orient,if_true,mul_one,
    eval_root,← map_mul,shear_mul,hT,mul_inv_cancel]

theorem differences_valid : (differences r k J H).Valid B i V M p f T := by
  rintro ⟨a,h,u⟩
  refine ⟨ext_single _ _ _ (eval_root B i V M p f T a h),
    ext_single _ _ _ (eval_root B i V M p f T a u),?_⟩
  rw [eval_single,eval_single,projected,projected,eval_root,eval_root]
  change ((lin p (action r (B.plan i).m M) (B.plan i).J (shear _ _ a (T a h)) - 1) *
    (lin p (action r (B.plan i).m M) (B.plan i).J (shear _ _ a (T a u)) - 1)) _ = 0
  rw [shear_diff]
  rfl

end LinearTest.Hon
