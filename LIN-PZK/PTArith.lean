import PTCore

/-! Arithmetic on the varying input. The prime is found by bounded trial
division. The evaluation sum has a polynomial number of terms and all
exponents are bounded in value, not just in binary length. -/
noncomputable section
namespace Fast
open PZK PZK.Input PZK.Input.Transducer
open scoped BigOperators Classical
set_option maxHeartbeats 500000

abbrev inp (e : Env) (c : Nat.Partrec.Code) (x : e.X) := instanceOfCode c (e.word x)

namespace Small
variable (e : Env) (c : Nat.Partrec.Code)

theorem length : Small e (fun x => (inp e c x).m + 1) := by
  refine ⟨3*sizeOf c + 74,1,fun x => ?_⟩
  simp only [inp,instanceOfCode,pow_one]
  nlinarith

theorem level : Small e (fun x => Address.level (inp e c x).m) :=
  (length e c).below fun _ => level_upper _

theorem count : Small e (fun x => Address.count (inp e c x).m) :=
  ((Small.const 1024).mul (length e c)).below fun _ => Work.count_upper _

theorem side : Small e (fun x => (inp e c x).L) := by
  apply (count e c).below
  intro x
  rw [(inp e c x).count_eq]
  exact Nat.le_pow (by decide)

theorem modulus : Small e (fun x => 2^(Address.level (inp e c x).m+1)) :=
  ((side e c).mul (Small.const 2)).below fun _ => (pow_succ 2 _).le

theorem cut {e : Env} {f : e.X → ℕ} (h : Small e f) (p : e.X → Prop) :
    Small (e.restrict p) (fun x => f x.1) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,fun y => h y.1⟩
end Small

namespace PT
variable {e : Env}

theorem andP {p q : e.X → Prop} [∀ x, Decidable (p x)] [∀ x, Decidable (q x)]
    (hp : PT e (fun x => decide (p x))) (hq : PT e (fun x => decide (q x))) :
    PT e (fun x => decide (p x ∧ q x)) :=
  ((hp.pair hq).table (fun a => a.1 && a.2)).congr fun x => by simp

theorem le {f g : e.X → ℕ} (h : PT e f) (k : PT e g) :
    PT e (fun x => decide (f x ≤ g x)) :=
  ((k.lt h).table (!·)).congr fun x => by apply Bool.eq_iff_iff.mpr; simp

theorem prime {n : e.X → ℕ} (h : PT e n) (b : Small e n) :
    PT e (fun x => decide (n x).Prime) := by
  have trial : PT e (fun x => (Work.trial (n x) (n x)).out) := by
    simp only [Work.trial_eq]
    apply PT.greatest h b
    let m := fun x => n x + 1
    have hd := PT.index e m
    have hn := h.up m
    unfold Work.bad
    exact andP ((PT.const 2).le hd) (andP (hd.lt hn) ((hn.mod hd).eq (.const 0)))
  exact (andP ((PT.const 2).le h) (trial.eq (.const 0))).congr fun x => by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, Work.prime_iff]

theorem primeMod {n : e.X → ℕ} (h : PT e n) (b : Small e n) :
    PT e (fun x => Input.modulus (n x)) := by
  unfold Input.modulus
  have hb := (Small.const 2).mul b
  exact PT.greatest (p := fun _ => Nat.Prime) ((PT.const 2).mul h) hb
    ((PT.index e _).prime (hb.add (Small.const 1)).index)

theorem eval {n E j : e.X → ℕ} (hn : PT e n) (hb : Small e n)
    (hE : PT e E) (hj : PT e j) :
    PT e (fun x => Message.evalNat (n x) (Input.modulus (n x)) (n x/2) (E x) (j x)) := by
  let k := fun x => n x / 2
  have hb' : Small e k := hb.below (fun _ => Nat.div_le_self _ _)
  let term (x : e.X) (i : ℕ) := E x / n x ^ i % n x * j x ^ i
  refine (PT.sumRange (f := term) (hn.div (PT.const 2)) hb' ?_).mod (hn.primeMod hb)
  have hi := PT.index e k
  have hpow := (hn.up k).pow hi hb'.index
  exact (((hE.up k).div hpow).mod (hn.up k)).mul ((hj.up k).pow hi hb'.index)

variable (e : Env) (c : Nat.Partrec.Code)

theorem length : PT e (fun x => (inp e c x).m) := by
  obtain ⟨M,C,h⟩ := (linear_code c).length
  have t : PT e (fun x => M.run C 1 (e.word x) 0 0) :=
    PT.stack (f := M.run C 1) ⟨M,C,1,fun _ _ _ => rfl⟩
  exact t.len.congr (fun _ => h _ _ _)

theorem program : PT e (fun x => (inp e c x).E) := by
  obtain ⟨M,C,h⟩ := (linear_code c).program
  have t : PT e (fun x => M.run C 1 (e.word x) 0 0) :=
    PT.stack (f := M.run C 1) ⟨M,C,1,fun _ _ _ => rfl⟩
  exact t.num.congr (fun _ => h _ _ _)

theorem level : PT e (fun x => Address.level (inp e c x).m) := by
  simp only [← boundedLevel_eq,boundedLevel]
  let m := fun x => (inp e c x).m
  let q := fun x => m x + 1
  have h := length e c
  have b : Small e m := (Small.length e c).below fun _ => Nat.le_succ _
  have hi := (PT.const 8).mul (PT.index e q)
  have hb := (Small.const 8).mul (Small.length e c).index
  have hp := (((PT.const 2).pow hi hb).mul hi).lt ((PT.const 2).mul (h.up q))
  exact (PT.greatest (p := fun x k => 2^(8*k)*(8*k) < 2*m x) h b hp).add (.const 1)

theorem side : PT e (fun x => (inp e c x).L) :=
  (PT.const 2).pow (level e c) (Small.level e c)

theorem count : PT e (fun x => Address.count (inp e c x).m) :=
  (PT.const 2).pow ((PT.const 8).mul (level e c)) ((Small.const 8).mul (Small.level e c))

theorem modulus : PT e (fun x => 2^(Address.level (inp e c x).m+1)) :=
  (PT.const 2).pow ((level e c).add (.const 1)) ((Small.level e c).add (.const 1))

theorem symbol {j : e.X → ℕ} (hj : PT e j) :
    PT e (fun x => Input.symbol (inp e c x).L (inp e c x).E (j x)) :=
  ((count e c).eval (Small.count e c) (program e c) hj).congr fun x => by
    simp only [Input.symbol,(inp e c x).count_eq]

theorem actual {j : ∀ x, Fin ((inp e c x).L^8)}
    (hj : PT e (fun x => (j x).val)) (a : Fin 19) :
    PT e (fun x => Input.actual (inp e c x).E (j x) a) := by
  simp only [← actualNat_eq,actualNat,symbolDigitNat,Message.digit]
  by_cases ha : a.val = 0
  · simpa only [if_pos ha] using program e c
  simp only [if_neg ha]
  by_cases ha' : a.val = 1
  · simpa only [if_pos ha'] using side e c
  simp only [if_neg ha']
  have hd (k : ℕ) := (side e c).pow (PT.const k) (.const k)
  by_cases h : a.val < 10
  · simpa only [if_pos h] using (hj.div (hd (a.val - 2))).mod (side e c)
  · simpa only [if_neg h] using ((symbol e c hj).div (hd (a.val - 10))).mod (side e c)
end PT
end Fast
