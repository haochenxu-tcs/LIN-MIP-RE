import DummyFixed
import DummyPoints
import DummyReadout

/-!
# Recovering all structural tests from the weakened sampler

The erased relations are commutators with the phase marker. Their Hamming
loss is at most twice the marker's moved mass. Every other test and every
internal color guard occurs with a fixed positive probability.
-/

noncomputable section
open scoped Classical BigOperators Topology
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 420000

namespace PZK.IndexedTape.Structural
open LinearTest LinearTest.Test LinearTest.Atom LinearTest.Words

section Rename
variable {p : ℕ} [Fact p.Prime] {X Y A : Type} [Fintype A] [DecidableEq A]
    {r : A → ℕ} (V : Y → Equiv.Perm (Pt r)) (f : A → ZMod p) (e : X → Y)

omit [Fintype A] [DecidableEq A] in
private theorem observed_rename (l : List (Port X)) :
    Character.observed (liftColor r f) (queries V (l.map fun y => (rename e y.1,y.2))) =
      Character.observed (liftColor r f) (queries (V ∘ e) l) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    unfold queries at *
    simp only [List.map_cons,Character.observed,rename_eval,ih]
    rfl

theorem send_loss (t : Test X) :
    pointLoss (fun _ => true) V f (Hon.send e t) =
      pointLoss (fun _ => true) (V ∘ e) f t := by
  cases t with
  | raw w | second w u => simp only [Hon.send,pointLoss,rename_eval]; rfl
  | mask l =>
    rw [Hon.send,pointLoss,pointLoss,observed_rename]

theorem fix_loss (y : Y) (w : W Y) :
    pointLoss (fun _ => true) V f (.raw (fixWord y w)) ≤ 2 * ham (V y) := by
  rw [pointLoss,if_pos rfl,Draw.Plan.Roster.ham_d,Draw.Plan.Roster.ham_d,
    fixWord,MarkerWord.append,MarkerWord.append,MarkerWord.append,inv_eval]
  simp only [word,orient,if_true,Bool.false_eq_true,if_false,mul_one]
  rw [Hon.System.hamming_cancel,two_mul]
  let a := word (orient V) w
  apply (Hamming.invariant.triangle _ 1 _).trans
  rw [Hamming.invariant.symm 1 (V y),Hon.System.hamming_cancel]
  simpa only [mul_one] using
    (show Hamming.d (a * V y) (a * 1) + Hamming.d (V y) 1 ≤ _ by
      rw [Hamming.invariant.left])

end Rename

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {J H A : Type} [Fintype A] [DecidableEq A]
    {d : A → ℕ}

theorem weaken_loss (V : Hon.Native r J H → Equiv.Perm (Pt d)) (f : A → ZMod p)
    (t : Test (Hon.Native r J H)) :
    pointLoss (fun _ => true) V f t ≤ pointLoss (fun _ => true) V f (weaken t) +
      2 * ham (V none) := by
  unfold weaken
  split
  · rename_i he
    obtain ⟨x,rfl⟩ := he
    exact (fix_loss V f _ _).trans (le_add_of_nonneg_left (pointLoss_nn _ _ _ _))
  · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (ham_nonneg _))

end PZK.IndexedTape.Structural

namespace PZK.Input.Index.Dummy
open LinearTest LinearTest.Draw LinearTest.Parity LinearTest.Test LinearTest.Atom
  LinearTest.Time.Structural PZK.IndexedTape.Structural Finset Filter
local instance : Fintype template.Token := template.finite_token
attribute [local irreducible] Hon.System.time Hon.System.span

variable {p : ℕ} [Fact p.Prime] {H : Type} [Fintype H] (A : Hon.System 8 0 J H)

def fixedLoss (w : Instance) (S : (structural w A).Points p) :=
  𝔼 z, pointLoss (pts w A S).mask (pts w A S).point (pts w A S).f (tests A w z)

theorem fixed_eq (w : Instance) (S : (structural w A).Points p) (z : Bits (fixedTime A)) :
    pointLoss (pts w A S).mask (pts w A S).point (pts w A S).f (tests A w z) =
      pointLoss (fun _ => true) S.native S.f (fixedTape A z) := by
  unfold tests
  change pointLoss (fun _ => true) (S.read ∘ read w) S.f _ = _
  rw [send_loss]
  have hv : ((S.read ∘ read w) ∘ incl w) = S.native := by
    funext j
    rcases j with _|(_|_) <;> rfl
  rw [hv]
  rfl

theorem case_bound (w : Instance) (S : (structural w A).Points p) (x : Choice A) :
    pointLoss (fun _ => true) S.native S.f (fixedCase A x) ≤ 2^(fixedTime A) * fixedLoss A w S := by
  obtain ⟨z,hz⟩ := hit A x
  rw [← hz,← fixed_eq]
  exact tape_term _ (fun _ => pointLoss_nn _ _ _ _) z

variable (w : ℕ → Instance) (S : ∀ i, (A.pad (book w) i).Points p) {l : Filter ℕ}

theorem source_le (ℓ i : ℕ) (z : Bits (A.pad (book w) i).t) :
    pointLoss ((A.presentation (book w) ℓ).u i) (S i).read (S i).f
      ((A.presentation (book w) ℓ).v i z) ≤
    2^(fixedTime A) * fixedLoss A (w i) (S i) + 2 * ham ((S i).native none) := by
  rw [actual_source,Time.Probe.internal,sender,Hon.promote_send]
  let x : A.Index := Draw.pick (.inl none) (align A (book w) i z)
  change pointLoss (fun _ => true) (S i).read (S i).f
    (Hon.send (fun a => Sum.inl (Hon.translate ((book w).e i) a)) (source A x)) ≤ _
  rw [send_loss]
  have hv : ((S i).read ∘ fun a => Sum.inl (Hon.translate ((book w).e i) a)) =
      (S i).native := by
    funext j
    rcases j with _|(_|(_|_)) <;> rfl
  rw [hv]
  apply le_trans _ (add_le_add (case_bound A (w i) (S i) (.inl x)) le_rfl)
  change pointLoss (fun _ => true) (S i).native (S i).f (source A x) ≤
    pointLoss (fun _ => true) (S i).native (S i).f (fixedCase A (.inl x)) + _
  clear_value x
  rcases x with a | j | u
  · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (ham_nonneg _))
  · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (ham_nonneg _))
  · exact weaken_loss _ _ (A.extra u)

theorem base (ℓ : ℕ)
    (h : Tendsto (fun i => fixedLoss A (w i) (S i)) l (𝓝 0))
    (h0 : Tendsto (fun i => ham ((S i).native none)) l (𝓝 0)) :
    Tendsto (fun i => 𝔼 z, pointLoss ((A.presentation (book w) ℓ).u i) (S i).read (S i).f
      ((A.presentation (book w) ℓ).v i z)) l (𝓝 0) := by
  have hupper := (h.const_mul ((2 : ℝ)^fixedTime A)).add (h0.const_mul 2)
  rw [mul_zero,mul_zero,zero_add] at hupper
  refine squeeze_zero (fun _ => expect_nonneg fun _ _ => pointLoss_nn _ _ _ _) (fun i => ?_) hupper
  exact (expect_le_expect (s := univ) (fun z _ => source_le A w S ℓ i z)).trans (Fintype.expect_const _).le

theorem color_limit (h₂ : (2 : ZMod p) ≠ 0)
    (h : Tendsto (fun i => fixedLoss A (w i) (S i)) l (𝓝 0)) (g : Draw.Ground 8) :
    Tendsto (fun i => colorLoss (S i).native (S i).f (Hon.single (Hon.chartName g))) l (𝓝 0) := by
  have hupper := h.const_mul ((2 : ℝ)^fixedTime A)
  rw [mul_zero] at hupper
  refine squeeze_zero (fun _ => by unfold colorLoss; positivity) (fun i => ?_) hupper
  rw [← pointLoss_colorGuard h₂ (fun _ => true)]
  exact case_bound A (w i) (S i) (.inr g)

end PZK.Input.Index.Dummy
