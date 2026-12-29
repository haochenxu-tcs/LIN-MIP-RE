import IndexedSignal

/-!
# Identity-based chart semantics and perfect strategies

All external addresses are actual group elements, without any
compatibility requirement between a query and the group operation.
The common signal is supported on the identity external coordinate.
-/
noncomputable section
namespace PZK.IndexedTape

open LinearTest LinearTest.ChartsRecovery LinearTest.Chart LinearTest.Table8
  LinearTest.Parity LinearTest.BitGame LinearTest.BitGame.ExternalPorts
  LinearTest.Test LinearTest.Words Finset Equiv
open scoped BigOperators Classical Matrix

abbrev World (F : Type) (M : ℕ) := Point 3 8 M × F
abbrev Product (F : Type) := Block 3 8 × F

variable {F : Type} [Group F]

def action (F : Type) [Group F] (M : ℕ) : Product F →* Perm (World F M) where
  toFun g := {
    toFun x := (Chart.act x.1 g.1⁻¹,x.2 * g.2⁻¹)
    invFun x := (Chart.act x.1 g.1,x.2 * g.2)
    left_inv x := by simp [Chart.act_mul]
    right_inv x := by simp [Chart.act_mul] }
  map_one' := by ext x <;> simp
  map_mul' g h := by
    apply Equiv.ext
    intro x
    simp [Chart.act_mul,mul_assoc]

def motion (F : Type) [Group F] : Motion F → Product F :=
  Sum.elim (fun j => (Draw.ground 8 j,1)) (fun g => (1,g))

theorem motion_word (v : Fin 8 → ℤ) (h : F) :
    word (Atom.orient (motion F)) (rename Sum.inl (Draw.translate v) ++ [(.inr h,true)]) =
      (translation 3 v,h) := by
  rw [MarkerWord.append,rename_eval]
  have hi : word (Atom.orient (fun j => motion F (Sum.inl j))) (Draw.translate v) =
      (translation 3 v,1) := by
    refine (word_hom (MonoidHom.inl (Block 3 8) F) (Draw.ground 8) (Draw.translate v)).trans ?_
    rw [Draw.eval_translate]
    rfl
  rw [hi,word,word,mul_one]
  change (translation 3 v,(1:F)) * (1,h) = _
  simp

namespace Plan

variable {K H : Type} {n M : ℕ} (P : Plan K F n)

omit [Group F] in
theorem zero_at (f : Tape.Tables layout P.target M) [NeZero M]
    (hf : joint layout P.target M f = 0) (a : P.source.Ω) (z : Fin 8 → ZMod M) :
    P.target.accept a (fun i => f (P.target.name a i)
      (reduced M (layout (P.target.ty (P.target.name a i))).v (z + red M (P.target.off a i)))) := by
  let test := fun a z => P.target.accept a (fun i => f (P.target.name a i)
    (reduced M (layout (P.target.ty (P.target.name a i))).v (z + red M (P.target.off a i))))
  have hr : (𝔼 a, rate (test a)) = 0 := hf
  letI : Nonempty P.target.Ω := P.pop
  have he : rate (test a) = 0 :=
    congrFun ((Fintype.expect_eq_zero_iff_of_nonneg (show 0 ≤ (fun a => rate (test a)) from
      fun _ => rate_nonneg _)).mp hr) a
  rw [rate_expect] at he
  have h := congrFun ((Fintype.expect_eq_zero_iff_of_nonneg
    (show 0 ≤ (fun z => if test a z then (0:ℝ) else 1) from
      fun z => by change (0:ℝ) ≤ if test a z then 0 else 1; split <;> norm_num)).mp he) z
  simpa [test] using h

def paint (f : Tape.Tables layout P.target M) (j : Key K) (x : World F M) : Bool :=
  color (layout (P.ty j.1)).v (f (j,x.2)) x.1

theorem read_at (f : Tape.Tables layout P.target M) (a : P.source.Ω) (x : World F M)
    (hx : x.2 = 1) :
    bitsAt (action F M) (P.paint f) (motion F) (P.access a).native.u x =
    fun i => f (P.target.name a i)
      (reduced M (layout (P.target.ty (P.target.name a i))).v (x.1.2 + red M (P.target.off a i))) := by
  funext i
  dsimp only [bitsAt,access,via]
  rw [motion_word]
  have ha (x : World F M) (g : Product F) :
      (action F M g)⁻¹ x = (Chart.act x.1 g.1,x.2 * g.2) := rfl
  rw [map_inv,ha,paint]
  dsimp only
  rw [hx,one_mul,Chart.offset]
  rfl

variable [Fintype K] [DecidableEq K] (p : ℕ) [Fact p.Prime]

abbrev Entries (F K H : Type) [Group F] (p M : ℕ) [Fact p.Prime] :=
  Three → H → Entry p (action F M) (Key K)

def honest (f : Tape.Tables layout P.target M) (T : Entries F K H p M) :=
  BitGame.assign (names p (action F M) (P.paint f) (motion F) T)

def passes (f : Tape.Tables layout P.target M) (T : Entries F K H p M) :=
  DualHonest (lin p (action F M) (Key K))
    (Signal.vector p (action F M) (fun x => x.2 = 1) (Key K)) (P.honest p f T)

theorem honest_query [NeZero M] (f : Tape.Tables layout P.target M) (T : Entries F K H p M)
    (hf : joint layout P.target M f = 0) (a : P.source.Ω) (s : Bits (P.bit.ar a)) :
    P.passes p f T (emit p (P.check a s)) := by
  apply Signal.honest
  intro x hx
  rw [P.read_at f a x hx]
  exact P.zero_at f hf a x.1.2


/- All internal motions fix the restricted vector. -/
omit [DecidableEq K] in
theorem internal_fixed (f : Tape.Tables layout P.target M) (g : Block 3 8) :
    let ρ := action F M
    let v := Signal.vector p ρ (fun x => x.2 = 1) (Key K)
    lin p ρ (Key K) (BitGame.act p ρ (P.paint f) (SemidirectProduct.inr (g,1))) v = v := by
  apply Signal.fixed
  intro x
  rw [map_inv]
  change (x.2 * 1 = 1 ↔ x.2 = 1)
  simp

variable [Fintype F] [Fintype H]

/-- Feed the same assignment into the reference parity compilation.
Any further checks can be included provided the assignment satisfies
their dual identities on the common restricted vector. -/
theorem attained [NeZero M] (hp : (2 : ZMod p) ≠ 0)
    (f : Tape.Tables layout P.target M) (T : Entries F K H p M)
    {N L t : ℕ} (v : Bits t → Test (IndexedTape.Letter K F H))
    (hb : ∀ z, Test.Bounded N L (v z)) (hv : ∀ z, P.passes p f T (v z)) :
    Game.attained (Test.game p N L v none) := by
  letI : Finite (Base (action F M) (Key K)) := Tag.Bits.finite_sample _
  exact dual_attained _ _ (P.honest p f T) N L v none hb hp
    (Signal.nonzero p (action F M) (fun x => x.2 = 1) (Key K) ⟨(0,1),rfl⟩) rfl hv

def maskGame {t : ℕ} (e : Bits t ≃ P.source.Ω) (H : Type) [Fintype H] :=
  Test.game p (n*101) (BitGame.width p (Draw.width shifts + 1)) (P.fair e H p) none

omit [Group F] [DecidableEq K] in
theorem mask_arity {t : ℕ} (e : Bits t ≃ P.source.Ω) (H : Type) [Fintype H] :
    Game.ArityFour (P.maskGame p e H) := Test.arity _ _ _ _ _

theorem mask_attained [NeZero M] (hp : (2 : ZMod p) ≠ 0)
    (f : Tape.Tables layout P.target M) (hf : joint layout P.target M f = 0)
    {t : ℕ} (e : Bits t ≃ P.source.Ω) (H : Type) [Fintype H] :
    Game.attained (P.maskGame p e H) :=
  P.attained p hp f (fun _ _ => 0) _ (P.fair_bounded e H p)
    (fun _ => P.honest_query p _ _ hf _ _)

end Plan
end PZK.IndexedTape
