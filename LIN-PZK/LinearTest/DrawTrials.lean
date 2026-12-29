import LinearTest.DrawPorts
import LinearTest.BitLimit

/-! # Independent pattern bits inside a sampled arithmetic branch
The first two blocks contain the addresses. The remainder chooses a
structural test or a query with independent parameter and pattern bits.
The literal trial table is usable as input to ExternalPorts.ranked. -/
noncomputable section
namespace LinearTest.Draw
open Finset Parity Test BitGame ExternalPorts Atom
open scoped BigOperators Classical

abbrev Parameters (m t : ℕ) := Bits m × Bits m × Bits t
abbrev suffix (t k : ℕ) := t + (t + k) + 1

variable {m t k : ℕ} {K J H : Type} (E : Residue m)
  (ports : Parameters m t → Fin k → W K × J × Option (Fin 5))
  (accept : Parameters m t → Bits k → Bool)

def tape (x : Bits m) (y : Bits m) (z : Bits t) (k : ℕ) : Bits (m+(m+suffix t k)) :=
  (divide m _).symm (x,(divide m _).symm
    (y,(flip _).symm (false,(divide t (t+k)).symm (z,fun _ => false))))

def query (a : Parameters m t) : Access (Label K m) K J (Residue m) :=
  access E (tape a.1 a.2.1 a.2.2 k) (ports a) (accept a)

def tableTrial (H : Type) (p : ℕ) (x : Parameters m t × Bits k) :
    Test (Name (Label K m) J H) :=
  branch p (fun a => (query E ports accept a).native) x.1 x.2

theorem table_dominates (H : Type) (p : ℕ) :
    Dominates p (fun a => (query E ports accept a).native)
      (tableTrial E ports accept H p) 1 := by
  intro w
  have he : (𝔼 x, if tableTrial E ports accept H p x = w then (1:ℝ) else 0) =
      𝔼 a, 𝔼 z, if branch p (fun b => (query E ports accept b).native) a z = w
        then (1:ℝ) else 0 := by
    rw [← univ_product_univ,expect_product]
    rfl
  rw [one_mul,he]

variable (v : Bits t → Test (Label (Name K J H) m))

def sampler : Bits (m+(m+suffix t k)) → Test (Label (Name K J H) m) :=
  joinTests fun x => joinTests fun y =>
    mix v (joinTests fun z s => run H (query E ports accept (x,y,z)).native s)

theorem sampler_bounded {L : ℕ} (hl : ∀ a i, (ports a i).1.length ≤ L)
    (hv : ∀ z, Test.Bounded k (2*L+3) (v z)) :
    ∀ z, Test.Bounded k (2*L+3) (sampler E ports accept v z) := by
  refine join_all fun x => join_all fun y => mix_all hv (join_all ?_)
  intro z s
  exact run_bounded _ _ _ _ _ _ (hl (x,y,z))

theorem sampler_sites
    (hv : ∀ z, ∀ w ∈ reads (fun _ => true) (v z), ∀ a ∈ w, parse a.1 = none) :
    UsesSites E (sampler E ports accept v) := by
  intro b w hw a ha h he
  let x := (divide m (m+suffix t k) b).1
  let y := (divide m (suffix t k) (divide m (m+suffix t k) b).2).1
  let r := (divide m (suffix t k) (divide m (m+suffix t k) b).2).2
  let d := flip (t + (t+k)) r
  let q := divide t (t+k) d.2
  let z := (divide t k q.2).1
  let s := (divide t k q.2).2
  change w ∈ reads (fun _ => true) (if d.1 then v q.1 else
    run H (query E ports accept (x,y,z)).native s) at hw
  split at hw
  · rw [hv _ w hw a ha] at he
    contradiction
  · obtain ⟨j,hj⟩ := run_sites H E (t := suffix t k) (fun _ => ports (x,y,z))
      (fun _ => accept (x,y,z)) (fun _ => s) (tape x y z k) w hw a ha h he
    refine ⟨j,?_⟩
    simpa only [pool,locate,tape,Equiv.apply_symm_apply,x,y] using hj

theorem join_eval {I : Type} {a b : ℕ} (u : Bits a → Bits b → Test I) (f : Test I → ℝ) :
    (𝔼 z, f (joinTests u z)) = 𝔼 x, 𝔼 y, f (u x y) :=
  divide_law (fun x y => f (u x y))

section
variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ} {p : ℕ} [Fact p.Prime]
  (S : Label (Name K J H) m → Equiv.Perm (Pt r)) (f : A → ZMod p)
  (u : W (Label (Name K J H) m) → Bool)

theorem sampler_mean :
    (𝔼 z, pointLoss u S f (sampler E ports accept v z)) =
    ((𝔼 z, pointLoss u S f (v z)) +
      (𝔼 a, pointLoss (fun _ => false) (S ∘ regroup) f (tableTrial E ports accept H p a))) / 2 := by
  unfold sampler
  simp only [join_eval,mix_eval,← expect_div,expect_add_distrib,Fintype.expect_const,run_trial]
  rw [← univ_product_univ,expect_product,← univ_product_univ,expect_product]
  simp only [← univ_product_univ,expect_product]
  rfl

theorem sampler_le :
    (𝔼 a, pointLoss (fun _ => false) (S ∘ regroup) f (tableTrial E ports accept H p a)) ≤
    2 * (𝔼 z, pointLoss u S f (sampler E ports accept v z)) := by
  rw [sampler_mean]
  linarith only [expect_nonneg (s := univ) (f := fun z => pointLoss u S f (v z))
    (fun z _ => pointLoss_nn _ _ _ _)]

end
end LinearTest.Draw
