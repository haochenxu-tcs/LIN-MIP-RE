import DummyFixed
import IndexedTagged

/-!
# The structural model on arbitrary indexed paint

The representation used here adapts the reference construction in
`Recovery.HonModel` and `Recovery.HonLaws`. The point coordinate of
the signal lies over the group identity. The phase-tag coordinate
is unrestricted. Thus every internal motion fixes the signal.
-/

noncomputable section
namespace LinearTest.Hon.Origin
open Draw Test Words BitGame SemidirectProduct ChartsRecovery
  PZK.IndexedTape.Signal PZK.IndexedTape.Structural
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000
set_option Elab.async false
set_option linter.unusedSectionVars false

variable {r m M p : ℕ} [Fact p.Prime] {J H X : Type} [Fintype J] [DecidableEq J]
  [Fintype H] (b : J → World r m M → Bool) (T : Three → H → Entry p (action r m M) J)

def outer : Outer r J H → Action p (action r m M) J
  | .inl g => act p (action r m M) b (inr (ground r g,1))
  | .inr (.inl j) => act p (action r m M) b
      (inl (Tag.Bits.originalMark (ZMod 2) _ Three j))
  | .inr (.inr (.inl (a,h))) => shear p (action r m M) a (T a h)
  | .inr (.inr (.inr a)) => act p (action r m M) b (inr (1,reduction m a.val))

def model := evaluate (outer b T)

def embed (p : ℕ) [Fact p.Prime] :
    Motion r m →* Tag.Integral (Action p (action r m M) J) Three :=
  inr.comp ((BitGame.act p (action r m M) b).comp inr)

def signal (r m M p : ℕ) [Fact p.Prime] (J : Type) :=
  vector p (action r m M) (fun x => x.2 = 1) J

def passes := DualHonest (lin p (action r m M) J) (signal r m M p J) (model b T)

def Valid (A : System r 0 J H) : Prop := ∀ x, passes b T (weaken (A.extra x))

theorem both_valid (A C : System r 0 J H) (ha : Valid b T A) (hc : Valid b T C) :
    Valid b T (both A C) := by
  rintro (a|c)
  · exact ha a
  · exact hc c

theorem weaken_pass (t : Test (Native r J H)) (h : passes b T t) : passes b T (weaken t) := by
  unfold weaken
  split
  · exact raw_identity _ _ _ [] rfl
  · exact h

theorem valid_raw [Fintype X] (w : X → W (Native r J H))
    (h : ∀ x, word (Atom.orient (model b T)) (w x) = 1) :
    Valid b T (rawList 0 w) := fun x => weaken_pass b T _ (raw_identity _ _ _ _ (h x))

theorem eval_mark : model b T none = Tag.mark (Action p (action r m M) J) Three := rfl

theorem eval_chart (g : Ground r) :
    model b T (chartName g) = embed b p (ground r g,1) := rfl

theorem eval_ext (a : AnchorSet) :
    model b T (extName a) = embed b p (1,reduction m a.val) := rfl

theorem eval_control (a : Controls r) :
    model b T (control a) = embed b p (reduce r m (motion a)) := by
  cases a with
  | inl g => rw [reduce_chart]; exact eval_chart _ _ _
  | inr a => exact eval_ext _ _ _

theorem eval_ground (w : W (Ground r)) :
    word (Atom.orient (model b T)) (rename chartName w) =
      embed b p (word (Atom.orient (ground r)) w,1) := by
  rw [rename_eval]
  simp only [eval_chart]
  exact word_hom ((embed b p).comp (MonoidHom.inl (Chart.Block 3 r) (GroupAt m))) (ground r) w

theorem eval_root (a : Three) (h : H) :
    model b T (rootName a h) = inr (shear p (action r m M) a (T a h)) := rfl

theorem eval_bit (j : J) :
    model b T (bitName j) = inr (act p (action r m M) b
      (inl (Tag.Bits.originalMark (ZMod 2) _ Three j))) := rfl

theorem order_valid : Valid b T (order r 0 p J H) :=
  fun _ => weaken_pass b T _ (order_word _ _ _ none (eval_mark b T)
    (nonzero p (action r m M) (fun x => x.2 = 1) J ⟨(0,1),rfl⟩))

theorem internal (p : ℕ) [Fact p.Prime] (g : Chart.Block 3 r) :
    lin p (action r m M) J (act p (action r m M) b (inr (g,1))) (signal r m M p J) =
      signal r m M p J := by
  apply PZK.IndexedTape.Signal.fixed
  intro x
  rw [map_inv]
  change (x.2 * 1 = 1 ↔ x.2 = 1)
  simp

theorem fixed_valid : Valid b T (Hon.fixed r 0 J H) := by
  rintro (g|a)
  · apply weaken_pass
    apply Test.fixed _ _ _ none (eval_mark b T) (single (chartName g))
    · exact ext_single _ _ _ (eval_chart b T g)
    · rw [eval_single,projected,eval_chart]
      exact internal b p _
  · change passes b T (weaken (.raw (fixWord none (single (extName a)))))
    rw [weaken,if_pos ⟨a,rfl⟩]
    exact raw_identity _ _ _ [] rfl

theorem guard_pass (g : Ground r) : passes b T (colorGuard (single (chartName g))) := by
  refine ⟨?_,?_⟩
  · intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact ext_single _ _ _ (eval_chart b T g)
  · simp only [Test.ports,List.map_cons,List.map_nil,eval_single,projected,eval_chart,
      Character.mask_cons]
    let v := signal r m M p J
    change (2 : ZMod p)⁻¹ • (v + Character.sign (ZMod p) true •
      lin p (action r m M) J (act p (action r m M) b (inr (ground r g,1))) v) = 0
    rw [internal b p]
    simp [Character.sign,v]

theorem colors_valid : Valid b T (colors r 0 J H) := by
  intro a
  apply weaken_pass
  exact raw_identity _ _ _ [] rfl

theorem split_valid : Valid b T (splitChart r 0 J H) := by
  apply valid_raw
  rintro ⟨g,a⟩
  apply eval_commute
  rw [eval_single,eval_chart,eval_ext]
  apply Commute.map
  change (_, _) * (_, _) = _
  simp

theorem relators_valid (R : Relators r J H) : Valid b T (relations 0 R) := by
  apply both_valid
  · apply valid_raw
    intro w
    rw [show model b T = fun a => specialize (outer b T) (value a) from
      funext fun a => evaluate_eq _ a]
    rw [word_hom,w.val.property,map_one]
  · apply valid_raw
    intro w
    rw [rename_eval]
    simp only [eval_control]
    rw [word_hom,word_hom,w.val.property,map_one,map_one]

theorem additions_valid [Add H] (hT : ∀ a h u, T a (h+u) = T a h + T a u) :
    Valid b T (additions r 0 J H) := by
  apply valid_raw
  rintro ⟨a,h,u⟩
  simp only [rel,MarkerWord.append,inv_eval,eval_single,word,Atom.orient,if_true,mul_one,
    eval_root,← map_mul,shear_mul,hT,mul_inv_cancel]

theorem differences_valid : Valid b T (differences r 0 J H) := by
  rintro ⟨a,h,u⟩
  apply weaken_pass
  refine ⟨ext_single _ _ _ (eval_root b T a h),ext_single _ _ _ (eval_root b T a u),?_⟩
  rw [eval_single,eval_single,projected,projected,eval_root,eval_root]
  change ((lin p (action r m M) J (shear _ _ a (T a h)) - 1) *
    (lin p (action r m M) J (shear _ _ a (T a u)) - 1)) _ = 0
  rw [shear_diff]
  rfl

end LinearTest.Hon.Origin
