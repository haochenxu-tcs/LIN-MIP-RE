import Advance.PathCharacteristic

/-! # Exact transfer of all fixed conjugation rules between marked bits -/
noncomputable section
set_option maxHeartbeats 280000
namespace LinearTest.Path
open Filter Equiv Hamming Finset Expand Decomp ExpanderMass Hon.FiniteImage Test Atom
open Words (word)
open scoped Classical Topology

section
variable {X Y Z : ℕ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]
    {e : ∀ i, X i ↪ Z i} {f : ∀ i, Y i ↪ Z i}
    {U V W : ∀ i, Perm (Z i)} {p : ∀ i, Perm (X i)} {q : ∀ i, Perm (Y i)}

theorem Link.ambient (h : Link e f U)
    (hp : Typical (fun i x => V i (e i x) = e i (p i x)))
    (hq : Typical (fun i y => W i (f i y) = f i (q i y)))
    (hc : Typical (fun i x => U i (V i (e i x)) = W i (U i (e i x)))) :
    Square e f U p q := by
  refine ⟨h,((hp.conj hc).conj (h.pull hq)).mono ?_⟩
  rintro i x ⟨⟨h₁,h₂⟩,y,h₃,h₄⟩
  exact ⟨y,h₃,by rw [← h₁,h₂,h₃,h₄]⟩

end

variable {Γ I D J : Type} [Group Γ] [Fintype I] {a : I → Γ} {h : ℝ}
    {X : ℕ → Type} [∀ i, Fintype (X i)] {l : Filter ℕ}
    {T : Tower a h X l} {δ : ℕ → ℝ} {U : ∀ i, D → Perm (X i)}
    {u : ∀ i, J → Perm (X i)}

def Rule (l : Filter ℕ) (U : ∀ i, D → Perm (X i)) (u : ∀ i, J → Perm (X i))
    (w : W D) (j k : J) : Prop :=
  Near l (fun i => execute U w i * u i j) (fun i => u i k * execute U w i)

def Remembers (T : Tower a h X l) (U : ∀ i, D → Perm (X i)) (u : ∀ i, J → Perm (X i)) : Prop :=
  ∀ w j k, Rule l U u w j k → T.Tracks
    (fun i => mismatch (execute U w i * u i j) (u i k * execute U w i))

def Represents (G : Atlas T) (u : ∀ i, J → Perm (X i)) : Prop :=
  ∀ r : ℕ → ℕ, Tendsto r atTop l → ∀ (A : ∀ n, (T.S (r n)).Cell) (j : J),
    Typical (fun n (x : Cell T r A n) => u (r n) j x.val =
      ((G.L (r n) (A n)).u (G.mark u (r n) (A n) j).val x).val)

namespace Network
variable (N : Network T U δ) {w : W D} {j k : J}

theorem bits (hm : Remembers T U u) (hg : Represents N.G u) (he : Rule l U u w j k)
    {r : ℕ → ℕ} (hr : Tendsto r atTop l) {A B : ∀ n, (T.S (r n)).Cell}
    (hp : ∀ᶠ n in atTop, (T.S (r n)).Chain (U (r n)) (δ (r n)) w (A n) (B n)) :
    ∀ᶠ i in atTop, N.theta (r i) w (A i) (B i) (N.G.mark u (r i) (A i) j) =
      N.G.mark u (r i) (B i) k := by
  let x : Labels (N.fiber r A) := fun i => (N.G.mark u (r i) (A i) j).val
  let y : Labels (N.fiber r B) := fun i => (N.G.mark u (r i) (B i) k).val
  have ha := N.transported hr hp
  have hs : Square (incl T r A) (incl T r B) (along (execute U w) r)
      (maps (N.fiber r A) x) (maps (N.fiber r B) y) :=
    (N.link hr hp).ambient (V:=fun n => u (r n) j) (W:=fun n => u (r n) k)
      (hg r hr A j) (hg r hr B k)
      (compared (A:=A) (s:=fun i => execute U w i * u i j)
        (t:=fun i => u i k * execute U w i) hr (hm w j k he))
  have hv := (N.G.sound r hr B).sep _ _ ((ha.forward x).unique hs)
  filter_upwards [ha.iso,hv] with i hi hi'
  exact Subtype.ext ((hi.val (N.G.mark u (r i) (A i) j)).trans hi')

theorem all_bits [l.IsCountablyGenerated] (hm : Remembers T U u)
    (hg : Represents N.G u) (he : Rule l U u w j k) :
    ∀ᶠ i in l, ∀ A B, (T.S i).Chain (U i) (δ i) w A B →
      N.theta i w A B (N.G.mark u i A j) = N.G.mark u i B k := by
  apply all_pairs
  intro r hr A B hp
  exact N.bits hm hg he hr hp

end Network
end LinearTest.Path
