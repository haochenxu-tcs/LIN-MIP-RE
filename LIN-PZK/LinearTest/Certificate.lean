import LinearTest.Witness
import LinearTest.FlatSemantics

/-!
# Completeness and soundness of finite rational witnesses (P §6)

The density argument is performed only after fixing both local dimensions.
The enumeration allows unbounded dimensions. The strict cut does not require
attainment of the quantum value or any lower bound on the slack.
-/

noncomputable section
namespace LinearTest.Flat
open Game RationalPR

variable {G : LCS} {T : Table}

theorem factors_onto (h : Fits G T) (d e : ℕ) : Function.Surjective (factors h d e) := by
  intro F
  let S (i j k l : ℕ) : ℂ :=
    if hi : i < d then if hj : j < e then if hk : k < d then if hl : l < e then
      F.state (⟨i,hi⟩,⟨j,hj⟩) (⟨k,hk⟩,⟨l,hl⟩)
    else 0 else 0 else 0 else 0
  let A (r a i j : ℕ) : ℂ :=
    if hr : r < G.rows then if ha : a < T.answers r then
      if hi : i < d then if hj : j < d then
        F.alice ⟨r,hr⟩ ((h.ans ⟨r,hr⟩).symm ⟨a,ha⟩) ⟨i,hi⟩ ⟨j,hj⟩
      else 0 else 0 else 0 else 0
  let B (v : ℕ) (b : Bool) (i j : ℕ) : ℂ :=
    if hv : v < G.vars then if hi : i < e then if hj : j < e then
      F.bob ⟨v,hv⟩ b ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0 else 0
  let D : Data := ⟨S,A,B⟩
  have hs : (factors h d e D).state = F.state := by
    ext i j
    simp [factors, D, S]
  have ha : (factors h d e D).alice = F.alice := by
    funext r a
    ext i j
    simp [factors, D, A]
  have hb : (factors h d e D).bob = F.bob := by
    funext v b
    ext i j
    simp [factors, D, B]
  refine ⟨D, ?_⟩
  let J := factors h d e D
  change J = F
  rw [← show GramGame.Factors.mk J.state J.alice J.bob = J from rfl]
  change GramGame.Factors.mk (factors h d e D).state (factors h d e D).alice
    (factors h d e D).bob = F
  rw [hs, ha, hb]

theorem pass_open (h : Fits G T) (q : ℝ) (d e : ℕ) :
    IsOpen {z : ℕ → ℂ | Pass T q d e (array z)} := by
  simp_rw [pass_iff h]
  exact GramGame.isOpen_pass q (fun z => factors h d e (array z))
    (fun _ _ => continuous_apply _) (fun _ _ _ _ => continuous_apply _)
    (fun _ _ _ _ => continuous_apply _)

theorem rational_witness (h : Fits G T) (q : ℝ) (d e : ℕ) :
    (∃ F : GramGame.Factors G d e, GramGame.Pass q F) ↔
      ∃ w : Tape, Pass T q d e (array (read w)) := by
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨D,rfl⟩ := factors_onto h d e F
    obtain ⟨z,rfl⟩ := array_onto D
    exact dense_read.exists_mem_open (pass_open h q d e) ⟨z, (pass_iff h q d e _).mpr hF⟩
  · rintro ⟨w,hw⟩
    exact ⟨_, (pass_iff h q d e _).mp hw⟩

/-- Strict acceptance over all finite tensor strategies is equivalent to
the existence of one natural tuple with an exact finite test. -/
theorem cert_iff (h : Fits G T) (q : ℝ) :
    q < Game.value G ↔ ∃ w, Cert T q w := by
  rw [GramGame.above_iff]
  constructor
  · rintro ⟨_ | d, _ | e, hd, he, hw⟩
    all_goals try omega
    obtain ⟨w,hw⟩ := (rational_witness h q (d+1) (e+1)).mp hw
    exact ⟨(d,e,w), hw⟩
  · rintro ⟨⟨d,e,w⟩,hw⟩
    exact ⟨d+1,e+1,Nat.succ_pos _,Nat.succ_pos _,(rational_witness h q _ _).mpr ⟨w,hw⟩⟩
end LinearTest.Flat
