import Advance.LocalSignal
/-! One component sequence, common colors, genuine bit action and
the same repaired code. No signal is required on the zero-color cells. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 360000
namespace LinearTest.Hon.FiniteImage
open Filter ExpanderMass Expand Equiv Decomp ChartsRecovery Atom
open Generate Draw Test Words BitGame Parity
open scoped Classical Topology BigOperators
attribute [local irreducible] System.time System.span

variable {r k p : ℕ} [Fact p.Prime] {J O : Type} [Fintype J]
    (σ : J → Shape r) (P : Relators r J (H r p J)) (C : Lift.Laws (directionMap r p J))
    (B : Family r k O J) (ℓ : ℕ) {l : Filter ℕ}
    {R : Plan.Presentation.MatrixData ((concrete k p σ P C).pad B) p}
    {S : ∀ i, ((concrete k p σ P C).pad B i).Points p} {d : ℕ → ℝ}
    (hs : ((concrete k p σ P C).presentation B ℓ).Readout R l S d)
    (hc : phiC r p J ⊆ C)
    {h : ℝ} {T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    (hT : Accurate σ P C B S T) {f : ℕ → ℕ}
    {δ η : ℝ} (hp : Repair.Flags.Sufficient (exponent r J) p δ η)


def HasSignal (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    {T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    {f : ℕ → ℕ} (A : ∀ n, (T.S (f n)).Cell) :=
  ∀ᶠ i in atTop, 1/72 ≤ density {x : Cell T f A i |
    liftColor (S (f i)).dim (S (f i)).f x.val ≠ 0}

def Repaired (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    {T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l}
    {f : ℕ → ℕ} (A : ∀ n, (T.S (f n)).Cell)
    {ε : ℕ → ℝ} {M : ∀ n, Marks J (Source r p J) (Cell T f A n)
        (onCell T f A n ∘ phiMark r p J) (ε n)}
    {q : ℕ} (D : Ready M h q) (η : ℝ) : Prop :=
  ∃ (F : ∀ n, D.Z n → ZMod p) (E : ∀ n, PanelRepair.Slice ↥(D.Y n) (M (n+q)).A p)
    (g : ∀ n, Fin (E n).size → ZMod p),
    (∀ n x, F n (D.e n x) = liftColor (S (f (n+q))).dim (S (f (n+q))).f x.val) ∧
    (∀ n, (E n).Valid (D.act n) (distance r p J η)) ∧
    Tendsto (fun n => (E n).retained) atTop (𝓝 1) ∧
    (∀ n, g n ∈ (E n).code) ∧
    Tendsto (fun n => repair ((E n).decode (D.z n) (g n)) (F n)) atTop (𝓝 0) ∧
    (HasSignal σ P C B S A → ∀ᶠ n in atTop, 0 < (E n).size ∧ g n ≠ 0)

/-- The finite elementary abelian group with actual sampled bit labels is
the group used on the very code correcting the actual sampled field. -/
def ComponentCode (S : ∀ i, ((concrete k p σ P C).pad B i).Points p)
    (T : Tower (phiMark r p J) h (fun i => Pt (S i).dim) l)
    (f : ℕ → ℕ) (A : ∀ n, (T.S (f n)).Cell) (η : ℝ) : Prop :=
  ∃ (ε : ℕ → ℝ) (M : ∀ n, Marks J (Source r p J) (Cell T f A n)
      (onCell T f A n ∘ phiMark r p J) (ε n)) (q : ℕ) (D : Ready M h q),
    (∀ i, 0 ≤ ε i) ∧ Tendsto ε atTop (𝓝 0) ∧
    (∀ j, Tendsto (fun n => density {x : Cell T f A (n+q) |
      ¬∃ (hx : D.e n x ∈ D.Y n) (y : Cell T f A (n+q)),
        onBit σ P C B S (f (n+q)) j x.val = y.val ∧
          ((D.act n).act ((M (n+q)).z j) ⟨D.e n x,hx⟩).val = D.e n y}) atTop (𝓝 0)) ∧
    D.Coded (fixed r p J) (fun i n => onPair (r:=r) (p:=p) (J:=J) T f A i (n+q))
      (distance r p J η) ∧
    Repaired σ P C B S A D η

include hs hc hT hp in
theorem component_code (hh : 0 < h) (hcol : ColorTests σ P C B S T)
    (hf : Tendsto f atTop l) (A : ∀ n, (T.S (f n)).Cell) :
    ComponentCode σ P C B S T f A η := by
  obtain ⟨ε,M,q,D,hε,ht,hbit⟩ := bitReady σ P C B ℓ hs hc hT hh hf A
  have hcode := core_code σ P C B ℓ hs hc hT hp hh hf A D
  obtain ⟨F,E,g,he,hv,hd,hg,hr,ha⟩ := core_color σ P C B ℓ hs hc hT hp hh hf A D hcol
  refine ⟨ε,M,q,D,hε,ht,hbit,hcode,F,E,g,he,hv,hd,hg,hr,?_⟩
  intro hsg
  have hl := D.signal_core F
    (fun n x => liftColor (S (f n)).dim (S (f n)).f x.val) he hsg
  filter_upwards [ha (1/144) (by norm_num),hl] with n hn hn'
  exact hn hn'

end LinearTest.Hon.FiniteImage
