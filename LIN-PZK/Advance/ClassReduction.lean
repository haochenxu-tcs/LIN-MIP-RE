import Advance.ClassScan
import Advance.PacketMain
import Advance.ExposeFamily
import Advance.CanonFamily

/-! A simultaneous reduction on program strings, individual partial
recursive codes, and all recursively enumerable languages. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 620000
set_option Elab.async false
namespace LinearTest.Language
attribute [local irreducible] Hon.System.time Hon.System.span
open Table8 Recovery Time Time.Clock Hon.Generate
open scoped Classical
variable {s : ℝ}

theorem lower_of_compiler {p t k L b : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (q : Device p t k L b I) (G : ℕ → Game.LCS)
    (hq : ∀ i, Canonical i (number i) →
      ∃ h : ValidScanner q i, Nonempty (Canon.Models (scanner q i h) (G i)))
    (hc : Compiles G s) : RE ⊆ Recognizes Narrow s := by
  intro A hA
  obtain ⟨e,M,T,K,_,_,hx⟩ := hc A hA
  have hcan (x) := (hx x).2.1
  choose hv hm using fun x => hq _ (hcan x)
  have hlen (x) : (e x).log2+1 ≤ K+60*x.length := by
    obtain ⟨_,_,_,_,hw,hn,_⟩ := hx x
    rw [hw,Nat.log2_two_pow] at hn
    exact hn
  have hgood (x) := (hx x).2.2.2.2.2.2
  refine ⟨G ∘ e,⟨fun x => (hgood x).1,⟨?_⟩⟩,fun x => (hgood x).2.1,fun x => (hgood x).2.2⟩
  exact ⟨p,inferInstance,t,k,L,b,I,inferInstance,q,T,K,e,M,fun x => (hx x).1,
    hcan,hlen,hv,hm⟩

variable {W : Universal} {p : ℕ} [Fact p.Prime]
    {R : Lists W p} {C : OuterLists W p} {Z : Relations W p}

theorem scanned_lower (h : ReductionAt W p R C Z s) : RE ⊆ Recognizes Narrow s := by
  obtain ⟨p₀,hp,t,k,L,b,I,hI,q,hq⟩ := family_scanner W p R C Z
  exact lower_of_compiler q _ hq h.compile

def OnStrings (G : ℕ → Game.LCS) (s : ℝ) : Prop :=
  (∀ w : Word, let i := Reduction.payload w
    Game.ArityFour (G i) ∧ (halts i → Game.attained (G i)) ∧
      (¬ halts i → Game.value (G i) ≤ s)) ∧
  ∀ c : Nat.Partrec.Code, let i := Reduction.payload (Reduction.serialize c)
    ((c.eval 0).Dom ↔ Game.attained (G i)) ∧
    ((c.eval 0).Dom ↔ Game.value (G i) = 1) ∧
    (¬ (c.eval 0).Dom → Game.value (G i) ≤ s)

theorem strings (h : ReductionAt W p R C Z s) (hs : s < 1) :
    OnStrings (family W p R C Z) s := by
  refine ⟨fun w => ⟨h.arity _,h.perfect _,h.sound _⟩,?_⟩
  intro c i
  have hy (hc : (c.eval 0).Dom) := h.perfect i ((serialize_iff c).mpr hc)
  have hn (hc : ¬ (c.eval 0).Dom) := h.sound i (mt (serialize_iff c).mp hc)
  have hr (he : Game.value (family W p R C Z i) = 1) : (c.eval 0).Dom :=
    by_contra fun hno => (ne_of_lt ((hn hno).trans_lt hs)) he
  exact ⟨⟨hy,fun h' => hr (Game.attained_value h')⟩,
    ⟨fun hc => Game.attained_value (hy hc),hr⟩,hn⟩

theorem sandwich (h : ReductionAt W p R C Z s) (hs : s < 1)
    {V : Family → Prop} (h₁ : ∀ G, Narrow G → V G) (h₂ : ∀ G, V G → Canon.Renumbered G) :
    Recognizes V s = RE := by
  apply Set.Subset.antisymm (upper hs h₂)
  intro A ha
  obtain ⟨G,hg,hw⟩ := scanned_lower h ha
  exact ⟨G,h₁ G hg,hw⟩

end LinearTest.Language
