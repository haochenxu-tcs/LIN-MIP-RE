import Advance.ControlAnchor

/-!
# Recovering the structural point readout using a vacuous arithmetic plan

The arithmetic sampler always emits the empty relation. The old multiplication
sampler can be bounded on every tape using the uniform product estimate. Its
anchor branch only asks about the fixed finite generating set. No comparison
between a sparse and a full product distribution is needed here.
-/

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

namespace PZK.Dummy

open LinearTest LinearTest.Draw LinearTest.Test LinearTest.Parity
  LinearTest.Atom LinearTest.Words Finset Filter
open scoped Classical Topology BigOperators

section Finite
variable {p : ℕ} [Fact p.Prime] {A I : Type} [Fintype A] [DecidableEq A]
  {r : A → ℕ} (V : I → Equiv.Perm (Pt r)) (f : A → ZMod p)

theorem anchor_loss (a b : I) :
    pointLoss (fun _ => true) V f (.raw (anchorWord a b)) = disagreement (V a) (V b) := by
  rw [pointLoss,if_pos rfl,Plan.Roster.ham_d,disagreement_d]
  simp only [anchorWord,word,orient,if_true,Bool.false_eq_true,if_false,mul_one,
    Hon.System.hamming_cancel]

theorem product_loss {F : Type} [Mul F] (e : F → I) (a b : F) :
    pointLoss (fun _ => true) V f (.raw (mulWord e a b)) =
      disagreement (V (e a) * V (e b)) (V (e (a*b))) := by
  rw [pointLoss,if_pos rfl,Plan.Roster.ham_d,disagreement_d]
  simp only [mulWord,word,orient,if_true,Bool.false_eq_true,if_false,mul_one,
    ← mul_assoc,Hon.System.hamming_cancel]

theorem empty_loss (u : W I → Bool) :
    pointLoss u V f (.raw []) = 0 := by
  rw [pointLoss,word,Plan.Roster.ham_d,Hamming.invariant.self,ite_self]

theorem select_le (u : W I → Bool) (w : W I) :
    pointLoss u V f (.raw w) ≤ pointLoss (fun _ => true) V f (.raw w) := by
  rw [pointLoss,pointLoss,if_pos rfl]
  split
  · exact le_rfl
  · exact ham_nonneg _

end Finite

section Plan
variable {r k p : ℕ} [Fact p.Prime] {O : Type} {P : Plan r k O}
  (S : P.Points p) (u : W P.Alphabet → Bool) (v : P.Base)

theorem remaining_eq (ha : ∀ a z, P.accept a z = true) :
    S.error v u = (𝔼 z, pointLoss u S.read S.f (v z)) / 2 := by
  unfold Plan.Points.error Plan.remaining
  rw [sampler_mean]
  have h (a : Parameters P.m P.t × Bits k) :
      tableTrial P.E P.ports P.accept P.H p a = .raw [] := by
    unfold tableTrial BitGame.branch
    rw [BitGame.emit]
    exact if_pos (ha a.1 a.2)
  simp only [h, empty_loss, Fintype.expect_const, add_zero]

theorem remaining_used (ha : ∀ a z, P.accept a z = true) (j : P.Alphabet)
    (hu : used u (P.remaining v) j) : used u v j := by
  obtain ⟨z,w,hw,b,hb⟩ := hu
  simp only [Plan.remaining,sampler,joinTests,mix,Draw.run] at hw
  split at hw
  · exact ⟨_,w,hw,b,hb⟩
  · split at hw
    · rw [reads] at hw
      split at hw
      · obtain rfl := List.mem_singleton.mp hw
        contradiction
      · contradiction
    · rename_i hn
      exact False.elim (hn (ha _ _))

def anchorSum (name : Gamma → P.Native) :=
  ∑ z : Bits 4, disagreement (S.native (name (choose z))) (S.external (reduction P.m (choose z)))

theorem external_le (name : Gamma → P.Native) {d : ℝ}
    (hm : ∀ a b, disagreement (S.external a * S.external b) (S.external (a*b)) ≤ 45*d^2)
    (z : Bits (Draw.length P.m)) :
    pointLoss u S.read S.f (externalTests name P.m z) ≤ 45*d^2 + anchorSum S name := by
  have hn (a b : Equiv.Perm (Pt S.dim)) : 0 ≤ disagreement a b := by
    rw [disagreement_d]
    exact Hamming.invariant.nonneg _ _
  have hs : 0 ≤ anchorSum S name := sum_nonneg fun _ _ => hn _ _
  have he : pointLoss u S.read S.f (.raw []) ≤ 45*d^2 + anchorSum S name := by
    rw [empty_loss]
    positivity
  have hr (a : GroupAt P.m) (x : Bits (9*P.m)) :
      pointLoss u S.read S.f (right Sum.inr a x) ≤ 45*d^2 + anchorSum S name := by
    unfold right
    cases draw x with
    | none => exact he
    | some b =>
      apply (select_le _ _ _ _).trans
      rw [product_loss]
      exact (hm a b).trans (le_add_of_nonneg_right hs)
  unfold externalTests block
  simp only [mix,joinTests]
  split
  · split
    · unfold both
      cases draw _ with
      | none => exact he
      | some a => exact hr a _
    · exact hr _ _
  · split
    · exact hr _ _
    · apply (select_le _ _ _ _).trans
      rw [anchor_loss]
      apply le_add_of_nonneg_of_le (by positivity)
      exact single_le_sum (f := fun y => disagreement (S.native (name (choose y)))
        (S.external (reduction P.m (choose y)))) (fun _ _ => hn _ _) (mem_univ _)

end Plan

section Limits
variable {r k p L : ℕ} [Fact p.Prime] {O : Type}
    {P : ℕ → Plan r k O} (D : Plan.Presentation P L)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData P p}
    {S : ∀ i, (P i).Points p} {d : ℕ → ℝ}

theorem loss (ha : ∀ i a z, (P i).accept a z = true)
    (hbase : Tendsto (fun i => 𝔼 z, pointLoss (D.u i) (S i).read (S i).f (D.v i z)) l (𝓝 0)) :
    Tendsto (fun i => (S i).error (D.v i) (D.u i)) l (𝓝 0) := by
  simp only [remaining_eq _ _ _ (ha _)]
  simpa only [zero_div] using hbase.div_const 2

theorem allLoss (hd : Tendsto d l (𝓝 0))
    (hm : ∀ i a b, disagreement ((S i).external a * (S i).external b)
      ((S i).external (a*b)) ≤ 45 * (d i)^2)
    (hanchor : ∀ a : AnchorSet, Tendsto (fun i => disagreement
      ((S i).native (D.name i a.val)) ((S i).external (reduction (P i).m a.val))) l (𝓝 0))
    (hl : Tendsto (fun i => (S i).error (D.v i) (D.u i)) l (𝓝 0)) :
    Tendsto (fun i => 𝔼 z, pointLoss (D.u i) (S i).read (S i).f (D.tests i z)) l (𝓝 0) := by
  have hs : Tendsto (fun i => anchorSum (S i) (D.name i)) l (𝓝 0) := by
    let a (x : Bits 4) : AnchorSet := ⟨choose x,Set.mem_range_self x⟩
    simpa only [anchorSum,sum_const_zero] using
      tendsto_finset_sum (univ : Finset (Bits 4)) (fun x _ => hanchor (a x))
  have hu : Tendsto (fun i => 45 * (d i)^2 + anchorSum (S i) (D.name i)) l (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] using
      ((hd.pow 2).const_mul 45).add hs
  have hex : Tendsto (fun i => 𝔼 z, pointLoss (D.u i) (S i).read (S i).f
      (externalTests (D.name i) (P i).m z)) l (𝓝 0) := by
    refine squeeze_zero (fun i => expect_nonneg fun _ _ => pointLoss_nn _ _ _ _)
      (fun i => ?_) hu
    apply (expect_le_expect (s := univ) (fun z _ => external_le (S i) (D.u i) (D.name i) (hm i) z)).trans
    exact (Fintype.expect_const _).le
  simp only [Plan.Presentation.tests,Plan.full,anchored,adjoin,mix_eval]
  simpa only [zero_add,zero_div] using (hex.add hl).div_const 2

theorem readout (ha : ∀ i a z, (P i).accept a z = true)
    (hpos : ∀ i, 0 < N (S i).dim)
    (hdim : Tendsto (fun i => (N (S i).dim - Plan.Presentation.size R i) /
      Plan.Presentation.size R i) l (𝓝 0))
    (hd : Tendsto d l (𝓝 0))
    (hm : ∀ i a b, disagreement ((S i).external a * (S i).external b)
      ((S i).external (a*b)) ≤ 45 * (d i)^2)
    (hsig : ∀ b : ℝ, b < 1/36 → ∀ᶠ i in l, b < Atom.failure (liftColor (S i).dim (S i).f))
    (hbase : Tendsto (fun i => 𝔼 z, pointLoss (D.u i) (S i).read (S i).f (D.v i z)) l (𝓝 0))
    (hanchor : ∀ a : AnchorSet, Tendsto (fun i => disagreement
      ((S i).native (D.name i a.val)) ((S i).external (reduction (P i).m a.val))) l (𝓝 0))
    (hcomm : ∀ j : ∀ i, (P i).Native, (∀ i, used (D.u i) (D.v i) (.inl (j i))) →
      (∀ a ∈ Set.range choose,
        Commutes D.v (fun i => .inl (D.name i a)) (fun i => .inl (j i))) →
      ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ i s,
        disagreement ((S i).external s * (S i).native (j i))
          ((S i).native (j i) * (S i).external s) ≤ b i) :
    D.Readout R l S d := by
  have hl := loss D ha hbase
  refine ⟨hpos,hdim,hd,hm,?_,hsig,allLoss D hd hm hanchor hl,hl,?_⟩
  · intro i a b
    rw [← offset_mul]
    exact hm _ _ _
  · intro j hj
    exact hcomm j (fun i => remaining_used _ _ (ha i) _ (hj i))

end Limits
end PZK.Dummy
