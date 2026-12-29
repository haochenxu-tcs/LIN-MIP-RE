import LinearTest.DrawModel

/-! # Perfect evaluation of all arithmetic branches on the actual tape
Internal auxiliary names may be assigned freely except for the chart and
bit letters occurring in the arithmetic ports. The proof uses the exact
pointwise predicate on every translated tuple and every external origin. -/
noncomputable section
namespace LinearTest.Draw
open Finset Parity Test BitGame ChartsRecovery Atom Equiv Words
open scoped BigOperators Classical Matrix

section
variable {G D V I K J H : Type} [Group G] [Fintype D] [DecidableEq D]
  {p m : ℕ} [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V]

theorem word_agree {A : Type} [Group A] (Y Z : I → A) (w : W I)
    (h : ∀ a ∈ w, Y a.1 = Z a.1) :
    word (orient Y) w = word (orient Z) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [word,word,ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    simp only [orient,h a List.mem_cons_self]

theorem port_agree (Y : Label (Name K J H) m → G) (Z : Name (Label K m) J H → G)
    (hu : ∀ i, Y (regroup (some (.inl i))) = Z (some (.inl i)))
    (hb : ∀ j, Y (regroup (some (.inr (.inl j)))) = Z (some (.inr (.inl j))))
    (w : W (Label K m)) (j : J) :
    word (orient Y) (rename regroup (up (port H w j))) =
      word (orient Z) (up (port H w j)) := by
  rw [rename_eval]
  apply word_agree
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  rcases List.mem_append.mp hx with hx|hx
  · rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
      exact hu d.1
    · obtain rfl := List.mem_singleton.mp hx
      exact hb j
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hd)
    exact hu e.1

theorem run_dual (σ : G →* Module.End (ZMod p) V) (v : V)
    (Y : Label (Name K J H) m → Tag.Integral G D) (Z : Name (Label K m) J H → Tag.Integral G D)
    (hu : ∀ i, Y (regroup (some (.inl i))) = Z (some (.inl i)))
    (hb : ∀ j, Y (regroup (some (.inr (.inl j)))) = Z (some (.inr (.inl j))))
    (q : BitGame.Probe (Label K m) J) (s : Bits q.k)
    (hz : DualHonest σ v Z (emit p (.query q.u q.accept s))) :
    DualHonest σ v Y (run H q s) := by
  rw [emit] at hz
  rw [run]
  split
  · exact raw_identity σ v Y [] rfl
  next h =>
    rw [if_neg h,DualHonest] at hz
    have hproj := port_agree (projected Y) (projected Z)
      (fun i => congrArg (fun a => a.right) (hu i))
      (fun j => congrArg (fun a => a.right) (hb j))
    refine ⟨?_,?_⟩
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      have hx' := hz.1 x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      simp only [External,port_agree Y Z hu hb,hproj]
      exact hx'
    · have he : Test.ports (projected Y) (switchPorts (portsOf H q.u s)) =
          Test.ports (projected Z) (portsOf H q.u s) := by
        simp only [Test.ports,switchPorts,portsOf,List.map_ofFn,Function.comp_def,hproj]
      rw [he]
      exact hz.2

end
end LinearTest.Draw
