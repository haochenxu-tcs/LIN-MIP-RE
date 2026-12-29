import Advance.ClockPrimrec
import Advance.ClockOutcome

/-! An input interface over a single binary random tape. The primitive
recursive decoder works on arbitrary input words and numeric tape digits,
and returns the actual message columns, not just their acceptance bit. -/
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
namespace LinearTest.Time.Clock
open Parity Primrec Encode
open scoped Classical
variable {t k m s b L : ℕ} {I : Type}

abbrev extra (t k s b : ℕ) := 2*t+k+s+b+18
abbrev count (m t k s b : ℕ) := extra t k s b + m*39

def ctlCode (t k s b : ℕ) : Bits (extra t k s b) ≃ Private t k s b :=
  Fintype.equivOfCardEq (by rw [bit_card,private_count])

def digitCode : Bits 39 ≃ Track :=
  Fintype.equivOfCardEq (by rw [bit_card,track_count])

def blocks (m : ℕ) : Bits (m*39) ≃ Bus Track m where
  toFun x j := digitCode (fun i => x (finProdFinEquiv (j,i)))
  invFun z i := digitCode.symm (z (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  left_inv x := by
    funext i
    simp only [Equiv.symm_apply_apply,Prod.mk.eta,Equiv.apply_symm_apply]
  right_inv z := by
    funext j
    simp

def random (m t k s b : ℕ) : Bits (count m t k s b) ≃ Random m t k s b :=
  cross (ctlCode t k s b) (blocks m)

def readPriv (t k s b : ℕ) (r : ℕ) :=
  ctlCode t k s b (fun i => Flat.bits r i.val)

def readTrack (a r j : ℕ) :=
  digitCode (fun i => Flat.bits r (a+(i.val+39*j)))

theorem random_ok (m t k s b r : ℕ) :
    random m t k s b (fun i => Flat.bits r i.val) =
    (readPriv t k s b r,fun i => readTrack (extra t k s b) r i.val) := rfl

theorem block_pr (a n : ℕ) :
    Primrec₂ (fun r j : ℕ => (fun i : Fin n => Flat.bits r (a+(i.val+39*j)))) := by
  apply Primrec₂.mk
  apply fin_curry.mpr
  exact (Flat.bits_pr.comp (fst.comp fst)
    (nat_add.comp (const a) (nat_add.comp (fin_val.comp snd)
      (nat_mul.comp (const 39) (snd.comp fst))))).to₂

theorem init_pr [Primcodable (Input t k s b)] :
    Primrec₂ (fun w : List Bool => fun r : ℕ =>
      List.ofFn (start (Time.unpack w) (random w.length t k s b (fun i => Flat.bits r i.val)))) := by
  let u := fun p : (List Bool × ℕ) × ℕ =>
    ((p.1.1.getD p.2 false,decide (p.2 = 0)),
      (fun i : Fin (extra t k s b) => Flat.bits p.1.2 i.val),
      (fun i : Fin 39 => Flat.bits p.1.2 (extra t k s b+(i.val+39*p.2))))
  have h1 : Primrec fun p : (List Bool × ℕ) × ℕ =>
      (fun i : Fin (extra t k s b) => Flat.bits p.1.2 i.val) := by
    apply fin_curry.mpr
    exact (Flat.bits_pr.comp (snd.comp (fst.comp fst)) (fin_val.comp snd)).to₂
  have hu : Primrec u := by
    have h0 : Primrec fun p : (List Bool × ℕ) × ℕ => decide (p.2 = 0) := by
      exact (Primrec.beq.comp snd (const 0)).of_eq (by intro p; apply Bool.eq_iff_iff.mpr; simp)
    exact (((list_getD false).comp (fst.comp fst) snd).pair h0).pair
      (h1.pair ((block_pr (extra t k s b) 39).comp (snd.comp fst) snd))
  let f := fun v : (Bool × Bool) × Bits (extra t k s b) × Bits 39 =>
    ((v.1.1,digitCode v.2.2,if v.1.2 then ctlCode t k s b v.2.1 else default) : Input t k s b)
  refine Primrec₂.mk ((list_map (list_range.comp (list_length.comp fst))
    ((dom_fintype f).comp hu).to₂).of_eq ?_)
  intro p
  rw [random_ok]
  apply List.ext_getElem (by simp)
  intro i hi _
  have h : i < p.1.length := by simpa using hi
  simp [u,f,start,List.getD,h,Time.unpack,readPriv,readTrack]

variable (p : ℕ) [Fact p.Prime]

theorem transcript_pr (q : Device p t k L b I) {Z : Type} [Primcodable Z]
    (u : OutCol p t k L b I → Z) :
    Primrec₂ (fun w : List Bool => fun r : ℕ =>
      List.ofFn (fun i => u (transcript p q (Time.unpack w)
        (random w.length t k (slots p) b (fun i => Flat.bits r i.val)) i))) := by
  letI := symbolCode (Input t k (slots p) b)
  obtain ⟨f,hf,he⟩ := universal q u
  refine Primrec₂.mk ((hf.comp ((init_pr (t:=t) (k:=k) (s:=slots p) (b:=b)).comp fst snd)).of_eq ?_)
  intro x
  simp only [Function.comp_apply,he,transcript,
    Program.execute_spec,Program.buffer_eq]

end LinearTest.Time.Clock
