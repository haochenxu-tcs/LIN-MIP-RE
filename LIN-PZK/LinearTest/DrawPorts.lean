import LinearTest.DrawAddresses
import LinearTest.ExternalPorts

/-! # Concrete external offsets in the bit-query compiler
The native word uses an external letter at every nonzero offset, and
the chart keeps this same address while dropping the external letter.
Reassociating the alphabet preserves the actual mask loss on points. -/
noncomputable section
namespace LinearTest.Draw
open Parity Test BitGame ExternalPorts Words Atom
open scoped BigOperators Classical

variable {m t k : ℕ} {K J H : Type}

/-- Move the external labels out of the internal letter type. -/
def regroup : Name (Label K m) J H ≃ Label (Name K J H) m where
  toFun
    | none => .inl none
    | some (.inl (.inl a)) => .inl (some (.inl a))
    | some (.inl (.inr h)) => .inr h
    | some (.inr b) => .inl (some (.inr b))
  invFun
    | .inl none => none
    | .inl (some (.inl a)) => some (.inl (.inl a))
    | .inl (some (.inr b)) => some (.inr b)
    | .inr h => some (.inl (.inr h))
  left_inv := by rintro (_|((_|_)|_)) <;> rfl
  right_inv := by rintro ((_ | (_|_)) | _) <;> rfl

def siteAt (E : Residue m) (z : Bits (m+(m+t))) (a : Option (Fin 5)) : Residue m :=
  a.elim 0 (fun j => locate E j z)

def access (E : Residue m) (z : Bits (m+(m+t)))
    (ports : Fin k → W K × J × Option (Fin 5)) (accept : Bits k → Bool) :
    Access (Label K m) K J (Residue m) :=
  via (fun i => ((ports i).1,(ports i).2.1,siteAt E z (ports i).2.2))
    accept (rename Sum.inl) offsetWord

theorem access_chart (E : Residue m) (z : Bits (m+(m+t)))
    (ports : Fin k → W K × J × Option (Fin 5)) (accept : Bits k → Bool) :
    chart (access E z ports accept) =
      ⟨k,fun i => ((ports i).1,(ports i).2.1,siteAt E z (ports i).2.2),accept⟩ :=
  rfl

def switchPorts (u : List (Port (Name (Label K m) J H))) : List (Port (Label (Name K J H) m)) :=
  u.map (fun a => (rename regroup a.1,a.2))

def run (H : Type) (q : Probe (Label K m) J) (s : Bits q.k) : Test (Label (Name K J H) m) :=
  if q.accept s then .raw [] else .mask (switchPorts (portsOf H q.u s))

theorem move_letter (w : W (Label K m)) (a : Name (Label K m) J H × Bool) (j : J)
    (ha : a ∈ up (port H w j)) (h : GroupAt m) (he : parse (regroup a.1) = some h) :
    ∃ b : Bool, (Sum.inr h,b) ∈ w := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  have hh (d : Label K m × Bool) (hd : d ∈ w)
      (he' : parse (regroup (J := J) (H := H) (some (.inl d.1))) = some h) :
      ∃ b : Bool, (Sum.inr h,b) ∈ w := by
    rcases d with ⟨a|g,b⟩
    · exact False.elim (by contradiction)
    · have hg : g = h := Option.some.inj he'
      exact ⟨b,hg ▸ hd⟩
  rcases List.mem_append.mp hx with hx|hx
  · rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
      exact hh d hd he
    · obtain rfl := List.mem_singleton.mp hx
      contradiction
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    obtain ⟨e,he',rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hd)
    exact hh e he' he

theorem access_letter (E : Residue m) (z : Bits (m+(m+t)))
    (ports : Fin k → W K × J × Option (Fin 5)) (accept : Bits k → Bool)
    (i : Fin k) (b : Bool) (h : GroupAt m)
    (ha : (Sum.inr h,b) ∈ ((access E z ports accept).native.u i).1) :
    ∃ j, pool E j z = some h := by
  rcases List.mem_append.mp ha with ha|ha
  · obtain ⟨d,_,he⟩ := List.mem_map.mp ha
    simp at he
  · change (Sum.inr h,b) ∈ offsetWord (I := K) (siteAt E z (ports i).2.2) at ha
    cases hj : (ports i).2.2 with
    | none => simp [hj,siteAt,offsetWord] at ha
    | some j =>
      refine ⟨j,?_⟩
      by_cases hh : locate E j z = 0
      · simp [hj,siteAt,offsetWord,hh] at ha
      · simp [hj,siteAt,offsetWord,hh] at ha
        simp [pool,hh,ha.1]

theorem run_sites (H : Type) (E : Residue m)
    (ports : Bits (m+(m+t)) → Fin k → W K × J × Option (Fin 5))
    (accept : Bits (m+(m+t)) → Bits k → Bool) (s : Bits (m+(m+t)) → Bits k) :
    UsesSites E (fun z => run H (access E z (ports z) (accept z)).native (s z)) := by
  intro z w hw a ha h he
  dsimp only [run] at hw
  split at hw
  · simp [reads] at hw
    subst w
    simp at ha
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,hb⟩ := move_letter _ _ _ ha' h he
    exact access_letter E z (ports z) (accept z) i b h hb

theorem run_bounded (H : Type) (E : Residue m) (z : Bits (m+(m+t)))
    (ports : Fin k → W K × J × Option (Fin 5)) (accept : Bits k → Bool)
    (s : Bits k) {L : ℕ} (hl : ∀ i, (ports i).1.length ≤ L) :
    Test.Bounded k (2*L+3) (run H (access E z ports accept).native s) := by
  unfold run
  split
  · exact Nat.zero_le _
  refine ⟨by simp [switchPorts,portsOf,access,via],?_⟩
  intro a ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  have hi := hl i
  simp only [access,via,rename,up,port,moves,Test.inv,List.length_map,List.length_append,
    List.length_reverse,List.length_cons,List.length_nil]
  unfold offsetWord
  split <;> simp only [List.length_cons,List.length_nil] <;> omega

section
variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ} {p : ℕ} [Fact p.Prime]
  (S : Label (Name K J H) m → Equiv.Perm (Pt r)) (f : A → ZMod p)

theorem switch_loss (u : W (Label (Name K J H) m) → Bool)
    (v : W (Name (Label K m) J H) → Bool) (l : List (Port (Name (Label K m) J H))) :
    pointLoss u S f (.mask (switchPorts l)) =
      pointLoss v (S ∘ regroup) f (.mask l) := by
  rw [pointLoss,pointLoss,← Tag.observed_mask,← Tag.observed_mask]
  simp [Tag.occurrence,queries,switchPorts,Function.comp_def,rename_eval]

theorem run_trial (u : W (Label (Name K J H) m) → Bool)
    (q : Probe (Label K m) J) (s : Bits q.k) :
    pointLoss u S f (run H q s) = trial (S ∘ regroup) f (fun _ => false) q s := by
  unfold trial
  rw [run,emit]
  split
  · simp [pointLoss,word,Atom.ham,Atom.moved]
  · exact switch_loss _ _ _ _ _

end
end LinearTest.Draw
