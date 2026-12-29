import LinearTest.BitGame
import LinearTest.TestPresentation

/-! # Perfect realizations under relabeling of the complete test alphabet -/
noncomputable section
namespace LinearTest.Hon
open Test Words BitGame
open scoped Classical

section
variable {A B : Type}

def send (e : A → B) : Test A → Test B
  | .raw w => .raw (rename e w)
  | .mask l => .mask (l.map fun y => (rename e y.1,y.2))
  | .second a b => .second (rename e a) (rename e b)

theorem send_bounded {n L : ℕ} (e : A → B) (a : Test A) (h : Test.Bounded n L a) :
    Test.Bounded n L (send e a) := by
  cases a with
  | mask l =>
    obtain ⟨hl,hw⟩ := h
    refine ⟨by simp [hl],?_⟩
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    simpa [rename] using hw b hb
  | _ => simpa [send,Test.Bounded,rename] using h

theorem send_honest {G V : Type} [Group G] {p : ℕ} [Fact p.Prime]
    [AddCommGroup V] [Module (ZMod p) V]
    (σ : G →* Module.End (ZMod p) V) (v : V)
    (Y : B → Tag.Integral G Three) (Z : A → Tag.Integral G Three)
    (e : A → B) (he : ∀ a, Y (e a) = Z a)
    (a : Test A) (h : DualHonest σ v Z a) : DualHonest σ v Y (send e a) := by
  have hz : (fun a => Y (e a)) = Z := funext he
  have ht : (fun a => projected Y (e a)) = projected Z :=
    funext fun a => congrArg (fun b => b.right) (he a)
  cases a with
  | raw w | second w u =>
    simp only [send,DualHonest,External,rename_eval,hz,ht]
    exact h
  | mask l =>
    rw [DualHonest] at h
    refine ⟨?_,?_⟩
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      simp only [External,rename_eval,hz,ht]
      exact h.1 x hx
    · simp only [Test.ports,List.map_map,Function.comp_def,rename_eval,ht]
      exact h.2

end
end LinearTest.Hon
