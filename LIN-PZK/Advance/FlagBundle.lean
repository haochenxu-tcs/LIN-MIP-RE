import Advance.FlagMeasure
import Recovery.MassScalar

/-! A local finite code independent of the received word. The coordinate link
lands on the actual expander (or its edited version), with both sampling
directions. The selected vector is added only when a word is corrected. -/
noncomputable section
namespace LinearTest.PanelRepair
open Finset BitGame Character Equiv Repair Filter ExpanderMass
open scoped BigOperators Classical Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 420000
attribute [local instance] Atlas.sourceF

structure Slice (Y B : Type) [CommGroup B] (p : ℕ) [Fact p.Prime] where
  size : ℕ
  link : Fin size → Y
  τ : B →* Perm (Fin size)
  code : Submodule (ZMod p) (Fin size → ZMod p)
  d : ℕ
  retained : ℝ

namespace Slice
variable {Y B Ω : Type} [CommGroup B] {p : ℕ} [Fact p.Prime] (S : Slice Y B p)

def decode (v : Y → Ω) (g : Fin S.size → ZMod p) : Patch Ω B p :=
  ⟨S.size,v ∘ S.link,S.τ,g,S.code,S.d⟩

structure Valid [Fintype Y] (A : Free B Y) (c : ℝ) : Prop where
  size : 0 < S.retained → 0 < S.size
  bound : S.retained ≤ 1
  distance : c*S.size ≤ (S.d : ℝ)
  inv : Invariant (pull _ S.τ) S.code
  min : Minimum S.code S.d
  equiv : ∀ b i, S.link (S.τ b i) = A.act b (S.link i)
  upper : ∀ f : Y → ℝ, (∀ y, 0 ≤ f y) → S.retained * (𝔼 i, f (S.link i)) ≤ 𝔼 y, f y
  lower : ∀ f : Y → ℝ, (∀ y, f y ≤ 1) → 0 < S.retained →
    (𝔼 y, f y) - (1-S.retained) ≤ S.retained * (𝔼 i, f (S.link i))

theorem valid_decode [Fintype Y] {A : Free B Y} {c : ℝ} (h : S.Valid A c)
    (v : Y → Ω) (g : Fin S.size → ZMod p) (hg : g ∈ S.code) (hn : g ≠ 0) (hp : 0 < S.retained) :
    let P := S.decode v g
    0 < P.size ∧ c * P.size ≤ (P.d:ℝ) ∧ Invariant (pull _ P.τ) P.code ∧
      Minimum P.code P.d ∧ P.g ∈ P.code ∧ P.g ≠ 0 :=
  ⟨h.size hp,h.distance,h.inv,h.min,hg,hn⟩

theorem valid_signal [Fintype Y] {A : Free B Y} {c : ℝ} (h : S.Valid A c)
    (f : Y → ZMod p) (g : Fin S.size → ZMod p) (hp : 0 < S.retained)
    (hf : 1 - S.retained + repair (S.decode id g) f < 𝔼 y, ind (f y ≠ 0)) : g ≠ 0 := by
  rintro rfl
  have he : repair (S.decode id 0) f = 𝔼 i, ind (f (S.link i) ≠ 0) :=
    Repair.Cover.ham_avg (f ∘ S.link) (0 : Fin S.size → ZMod p)
  rw [he] at hf
  have hn : 0 ≤ 𝔼 i, ind (f (S.link i) ≠ 0) := expect_nonneg fun _ _ => (ind_mem _).1
  have hu := mul_le_of_le_one_left hn h.bound
  have hl := h.lower (fun y => ind (f y ≠ 0)) (fun y => (ind_mem _).2) hp
  linarith

end Slice

namespace Atlas
variable {p M : ℕ} [Fact p.Prime] {δ η : ℝ} {B Y Q : Type} [CommGroup B]
    [Fintype Y] [Nonempty Y] [Fintype Q] [Nonempty Q] [MulAction B (Y × Q)]
    (P : Atlas p B (Y × Q)) (C : Cover P.source M δ η) (q : ℕ)
    (ha : C.Acts q B) (c : ℝ)

def slice : Slice Y B p :=
  ⟨C.count q,project C q,C.shifts q ha,C.flagCode q,⌈c * C.count q⌉₊,C.density q⟩

theorem valid (A : Free B Y) (hb : ∀ (a : B) (x : Y × Q), a • x = (A.act a x.1,x.2))
    (hc : ∀ f ∈ C.code q, f ≠ 0 → c ≤ C.relativeWeight q f) :
    (P.slice C q ha c).Valid A c := by
  refine ⟨C.count_pos q,C.density_le_one q,Nat.le_ceil _,C.flag_invariant q ha,
    C.flag_min q hc,?_,sample_upper C q,sample_lower C q⟩
  intro b i
  change (C.event q (C.shifts q ha b i)).1.1 = A.act b (C.event q i).1.1
  rw [C.event_shift q ha]
  exact congrArg Prod.fst (hb b (C.event q i).1)

theorem correct (f : Y → ZMod p) (g : C.Word q) (hg : g ∈ C.code q) :
    C.encode q g ∈ (P.slice C q ha c).code ∧
    repair ((P.slice C q ha c).decode id (C.encode q g)) f =
      C.relativeError q (P.lift (f ∘ Prod.fst)) g := by
  refine ⟨⟨g,hg,rfl⟩,?_⟩
  rw [← C.encoded_error q]
  have hv : P.source.value (P.lift (f ∘ Prod.fst)) = fun z => f z.1.1 :=
    funext fun z => P.read_lift _ z.1 z.2
  rw [hv]
  rfl

end Atlas
end LinearTest.PanelRepair
