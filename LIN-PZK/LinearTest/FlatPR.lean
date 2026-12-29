import LinearTest.Flat
import LinearTest.ComplexPR

/-!
# Primitive recursive evaluation of the flattened checker (P §6)

The semantics of each test use real and complex scalars. At every intermediate
stage we instead construct codes for the exact rational coordinates and derive
the comparisons directly from the primitive recursive order on those codes.
The natural bounds of all loops, including the two dimensions, are part of
the input. No bound on the size of a successful certificate is required.
-/

noncomputable section
namespace LinearTest.Flat

open Primrec RationalPR Finset
variable {X Y : Type} [Primcodable X] [Primcodable Y]

/-- Access to the individual complex entries of three factors. -/
structure Inputs (D : X → Data) : Prop where
  state : CpxPR fun p : X × ℕ × ℕ × ℕ × ℕ =>
    (D p.1).state p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  alice : CpxPR fun p : X × ℕ × ℕ × ℕ × ℕ =>
    (D p.1).alice p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  bob : CpxPR fun p : X × ℕ × Bool × ℕ × ℕ =>
    (D p.1).bob p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

theorem Inputs.comp {D : X → Data} {f : Y → X} (hD : Inputs D) (hf : Primrec f) :
    Inputs (fun y => D (f y)) :=
  ⟨hD.state.comp ((hf.comp fst).pair snd), hD.alice.comp ((hf.comp fst).pair snd),
    hD.bob.comp ((hf.comp fst).pair snd)⟩

theorem Access.comp {t : X → Table} {f : Y → X} (ht : Access t) (hf : Primrec f) :
    Access (fun y => t (f y)) :=
  ⟨ht.rows.comp hf, ht.vars.comp hf, ht.tapes.comp hf, ht.draw.comp ((hf.comp fst).pair snd),
    ht.arity.comp ((hf.comp fst).pair snd), ht.port.comp ((hf.comp fst).pair snd),
    ht.answers.comp ((hf.comp fst).pair snd), ht.accept.comp ((hf.comp fst).pair snd)⟩

/-- Primitive recursive boolean decision with its specification. -/
def Decides (p : X → Prop) : Prop :=
  ∃ b : X → Bool, Primrec b ∧ ∀ x, b x = true ↔ p x

namespace Decides

theorem of_pred {p : X → Prop} [DecidablePred p] (h : PrimrecPred p) : Decides p :=
  ⟨fun x => decide (p x), h, fun _ => decide_eq_true_iff⟩

theorem and {p q : X → Prop} (hp : Decides p) (hq : Decides q) :
    Decides (fun x => p x ∧ q x) := by
  obtain ⟨b, hb, eb⟩ := hp
  obtain ⟨c, hc, ec⟩ := hq
  exact ⟨_, Primrec.and.comp hb hc, fun x => by simp [eb, ec]⟩

theorem all_lt {n : X → ℕ} {p : X → ℕ → Prop} (hn : Primrec n)
    (hp : Decides (fun u : X × ℕ => p u.1 u.2)) :
    Decides (fun x => ∀ i < n x, p x i) := by
  obtain ⟨b, hb, eb⟩ := hp
  let step (x : X) (u : ℕ × Bool) : Bool := u.2 && b (x, u.1)
  have hstep : Primrec₂ step :=
    Primrec₂.mk (Primrec.and.comp (snd.comp snd) (hb.comp (fst.pair (fst.comp snd))))
  refine ⟨_, Primrec.nat_rec' hn (Primrec.const true) hstep, fun x => ?_⟩
  dsimp only
  induction n x with
  | zero => simp
  | succ m ih =>
    simp only [Nat.rec, step, Bool.and_eq_true, eb, Nat.forall_lt_succ_right, ih]
end Decides

private theorem csum {n : X → ℕ} {u : X → ℕ → ℂ} (hn : Primrec n)
    (hu : CpxPR fun p : X × ℕ => u p.1 p.2) :
    CpxPR fun x => ∑ i ∈ range (n x), u x i := hu.sum hn

private theorem rsum {n : X → ℕ} {u : X → ℕ → ℝ} (hn : Primrec n)
    (hu : RatPR fun p : X × ℕ => u p.1 p.2) :
    RatPR fun x => ∑ i ∈ range (n x), u x i := hu.sum hn

private theorem cbool {u : X → Bool → ℂ} (hu : ∀ b, CpxPR fun x => u x b) :
    CpxPR fun x => ∑ b : Bool, u x b :=
  ((hu true).add (hu false)).of_eq fun x => by simp [Fintype.univ_bool]

private theorem rbool {u : X → Bool → ℝ} (hu : ∀ b, RatPR fun x => u x b) :
    RatPR fun x => ∑ b : Bool, u x b :=
  ((hu true).add (hu false)).of_eq fun x => by simp [Fintype.univ_bool]

/-- Primitive recursive entries of a single block. -/
def BlockPR (A : X → Block) : Prop :=
  CpxPR fun p : X × ℕ × ℕ => A p.1 p.2.1 p.2.2

variable {t : X → Table} {d e i j k l : X → ℕ} {D : X → Data} {A B : X → Block}

theorem BlockPR.comp {f : Y → X} (hA : BlockPR A) (hf : Primrec f) :
    BlockPR (fun y => A (f y)) := CpxPR.comp hA ((hf.comp fst).pair snd)

theorem BlockPR.entry (hA : BlockPR A) (hi : Primrec i) (hj : Primrec j) :
    CpxPR fun x => A x (i x) (j x) := CpxPR.comp hA (Primrec.id.pair (hi.pair hj))

theorem Inputs.alicePR (hD : Inputs D) (hi : Primrec i) (hj : Primrec j) :
    BlockPR fun x => (D x).alice (i x) (j x) :=
  hD.alice.comp <| fst.pair <| (hi.comp fst).pair <| (hj.comp fst).pair snd

theorem Inputs.bobPR {b : X → Bool} (hD : Inputs D) (hi : Primrec i) (hb : Primrec b) :
    BlockPR fun x => (D x).bob (i x) (b x) :=
  hD.bob.comp <| fst.pair <| (hi.comp fst).pair <| (hb.comp fst).pair snd

theorem gram_pr (hd : Primrec d) (hA : BlockPR A) (hi : Primrec i) (hj : Primrec j) :
    CpxPR fun x => gram (d x) (A x) (i x) (j x) := by
  unfold gram
  apply csum hd
  exact ((hA.comp fst).entry snd (hi.comp fst)).star.mul
    ((hA.comp fst).entry snd (hj.comp fst))

theorem rho_pr (hd : Primrec d) (he : Primrec e) (hD : Inputs D)
    (hi : Primrec i) (hj : Primrec j) (hk : Primrec k) (hl : Primrec l) :
    CpxPR fun x => rho (d x) (e x) (D x) (i x) (j x) (k x) (l x) := by
  unfold rho
  apply csum hd
  apply csum (he.comp fst)
  have px : Primrec (fun p : (X × ℕ) × ℕ => p.1.1) := fst.comp fst
  exact (hD.state.comp (px.pair ((snd.comp fst).pair (snd.pair
    ((hi.comp px).pair (hj.comp px)))))).star.mul (hD.state.comp
      (px.pair ((snd.comp fst).pair (snd.pair ((hk.comp px).pair (hl.comp px))))))

theorem tr_pr (hd : Primrec d) (he : Primrec e) (hD : Inputs D) :
    RatPR fun x => tr (d x) (e x) (D x) := by
  unfold tr
  apply CpxPR.re
  apply csum hd
  apply csum (he.comp fst)
  have px : Primrec (fun p : (X × ℕ) × ℕ => p.1.1) := fst.comp fst
  exact rho_pr (hd.comp px) (he.comp px) (hD.comp px) (snd.comp fst) snd (snd.comp fst) snd

theorem born_pr (hd : Primrec d) (he : Primrec e) (hD : Inputs D)
    (hA : BlockPR A) (hB : BlockPR B) :
    RatPR fun x => born (d x) (e x) (D x) (A x) (B x) := by
  unfold born
  apply CpxPR.re
  apply csum hd
  apply csum (he.comp fst)
  apply csum (hd.comp (fst.comp fst))
  apply csum (he.comp (fst.comp (fst.comp fst)))
  have px : Primrec (fun p : (((X × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1) :=
    fst.comp (fst.comp (fst.comp fst))
  have pi : Primrec (fun p : (((X × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2) :=
    snd.comp (fst.comp (fst.comp fst))
  have pj : Primrec (fun p : (((X × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2) :=
    snd.comp (fst.comp fst)
  exact (rho_pr (hd.comp px) (he.comp px) (hD.comp px) pi pj (snd.comp fst) snd).mul
    ((gram_pr (hd.comp px) (hA.comp px) (snd.comp fst) pi).mul
      (gram_pr (he.comp px) (hB.comp px) snd pj))

theorem ar_pr {r : X → ℕ} (ht : Access t) (hd : Primrec d) (hD : Inputs D)
    (hr : Primrec r) : BlockPR fun x => ar (t x) (d x) (D x) (r x) := by
  unfold BlockPR ar
  apply CpxPR.sub
  · exact CpxPR.ite (Primrec.eq.comp (fst.comp snd) (snd.comp snd)) .one .zero
  apply csum (ht.answers.comp (fst.pair (hr.comp fst)))
  have px : Primrec (fun p : (X × ℕ × ℕ) × ℕ => p.1.1) := fst.comp fst
  exact gram_pr (hd.comp px) ((hD.comp px).alicePR (hr.comp px) snd)
    (fst.comp (snd.comp fst)) (snd.comp (snd.comp fst))

theorem br_pr {v : X → ℕ} (he : Primrec e) (hD : Inputs D) (hv : Primrec v) :
    BlockPR fun x => br (e x) (D x) (v x) := by
  unfold BlockPR br
  apply CpxPR.sub
  · exact CpxPR.ite (Primrec.eq.comp (fst.comp snd) (snd.comp snd)) .one .zero
  apply cbool
  intro b
  exact gram_pr (he.comp fst) ((hD.comp fst).bobPR (hv.comp fst) (Primrec.const b))
    (fst.comp snd) (snd.comp snd)

theorem good_pr (hd : Primrec d) (hA : BlockPR A) :
    Decides (fun x => good (d x) (A x)) := by
  unfold good
  apply Decides.all_lt hd
  apply Decides.of_pred
  apply RatPR.lt _ ((hA.comp fst).entry snd snd).re
  apply rsum (hd.comp fst)
  have px : Primrec (fun p : (X × ℕ) × ℕ => p.1.1) := fst.comp fst
  have h := (hA.comp px).entry (snd.comp fst) snd
  exact RatPR.ite (Primrec.eq.comp (snd.comp fst) snd) RatPR.zero (h.re.abs.add h.im.abs)

theorem incident_pr {r : X → ℕ} (ht : Access t) (hd : Primrec d) (he : Primrec e)
    (hD : Inputs D) (hr : Primrec r) (hi : Primrec i) :
    RatPR fun x => incident (t x) (d x) (e x) (D x) (r x) (i x) := by
  unfold incident
  apply rsum (ht.answers.comp (Primrec.id.pair hr))
  apply rbool
  intro b
  have hb : Primrec (fun _ : X × ℕ => b) := Primrec.const b
  have hacc := ht.accept.comp (fst.pair ((hr.comp fst).pair
    ((hi.comp fst).pair (snd.pair hb))))
  have hv := (ht.port.comp (Primrec.id.pair (hr.pair hi))).comp
    (fst : Primrec (Prod.fst : X × ℕ → X))
  exact RatPR.ite (Primrec.eq.comp hacc (Primrec.const true))
    (born_pr (hd.comp fst) (he.comp fst) (hD.comp fst)
      ((hD.comp fst).alicePR (hr.comp fst) snd) ((hD.comp fst).bobPR hv hb)) RatPR.zero

theorem row_pr {r : X → ℕ} (ht : Access t) (hd : Primrec d) (he : Primrec e)
    (hD : Inputs D) (hr : Primrec r) :
    RatPR fun x => row (t x) (d x) (e x) (D x) (r x) := by
  unfold row
  have hn := ht.arity.comp (Primrec.id.pair hr)
  apply RatPR.mul (RatPR.invNat hn)
  apply rsum hn
  exact incident_pr (ht.comp fst) (hd.comp fst) (he.comp fst) (hD.comp fst) (hr.comp fst) snd

theorem score_pr (ht : Access t) (hd : Primrec d) (he : Primrec e) (hD : Inputs D) :
    RatPR fun x => score (t x) (d x) (e x) (D x) := by
  unfold score
  apply RatPR.mul (RatPR.invNat ht.tapes)
  apply rsum ht.tapes
  exact row_pr (ht.comp fst) (hd.comp fst) (he.comp fst) (hD.comp fst) ht.draw

/-- The complete decision includes all strict diagonal dominance tests, the
strictly positive trace test, and the normalized score test. -/
theorem pass_decides {q : X → ℝ} (ht : Access t) (hd : Primrec d)
    (he : Primrec e) (hD : Inputs D) (hq : RatPR q) :
    Decides fun x => Pass (t x) (q x) (d x) (e x) (D x) := by
  unfold Pass
  apply Decides.and
  · apply Decides.all_lt ht.rows
    exact good_pr (hd.comp fst) (ar_pr (ht.comp fst) (hd.comp fst) (hD.comp fst) snd)
  apply Decides.and
  · apply Decides.all_lt ht.vars
    exact good_pr (he.comp fst) (br_pr (he.comp fst) (hD.comp fst) snd)
  have htr := tr_pr hd he hD
  exact (Decides.of_pred (RatPR.zero.lt htr)).and
    (Decides.of_pred ((hq.mul htr).lt (score_pr ht hd he hD)))

/-- Specialization to a fixed rational threshold. -/
theorem pass_pr (ht : Access t) (hd : Primrec d) (he : Primrec e) (hD : Inputs D) (q : ℚ) :
    ∃ b : X → Bool, Primrec b ∧ ∀ x, b x = true ↔ Pass (t x) (q : ℝ) (d x) (e x) (D x) :=
  pass_decides ht hd he hD (RatPR.const q)

end LinearTest.Flat
