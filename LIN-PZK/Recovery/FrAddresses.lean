import Recovery.FrChecks

/-! The native offset uses the same point letters as the actual parity
sampler. Conjugation by the internal translation cancels exactly, even
before imposing any group relations on the point assignment. -/
noncomputable section
namespace LinearTest.Framing
open Draw Test Words BitGame BitGame.ExternalPorts Equiv ChartsRecovery
open scoped Classical BigOperators
variable {r k p : ℕ} {O : Type}
    {P : Plan r k O} (S : P.Points p)

def motion : W (Ground r) → Perm (Atom.Pt S.dim) :=
  ChartsRecovery.read (fun t => S.native (some (.inl t)))

abbrev assignment : Name (Label (Ground r) P.m) P.J P.H → Perm (Atom.Pt S.dim) :=
  S.read ∘ regroup

def atSite (b : P.J × Residue P.m) : Perm (Atom.Pt S.dim) :=
  (word (Atom.orient (assignment S)) (up (port P.H (offsetWord (I := Ground r) b.2) b.1)))⁻¹

theorem run_moves (w : W (Ground r)) :
    word (Atom.orient (fun i => assignment S (some i)))
      (moves P.J P.H (rename Sum.inl w)) = (motion S w)⁻¹ := by
  unfold motion ChartsRecovery.read
  rw [inv_inv]
  induction w with
  | nil => rfl
  | cons z w ih =>
    simp only [rename,moves,List.map_cons,word] at ih ⊢
    rw [ih]
    rfl

theorem translate_site (w : W (Ground r)) (b : P.J × Residue P.m) :
    motion S w *
      (word (Atom.orient (assignment S))
        (up (port P.H (rename Sum.inl w ++ offsetWord (I := Ground r) b.2) b.1)))⁻¹ =
      atSite S b * motion S w := by
  rw [atSite,up_eval,up_eval,port,port,MarkerWord.append,MarkerWord.append,
    inv_eval, MarkerWord.append,MarkerWord.append,inv_eval]
  have h : moves P.J P.H (rename (Sum.inl : Ground r → Label (Ground r) P.m) w ++
      offsetWord b.2) = moves P.J P.H (rename Sum.inl w) ++ moves P.J P.H (offsetWord b.2) := by
    simp [moves]
  rw [h,MarkerWord.append,run_moves]
  group

theorem sampler_motion (z : Parameters P.m P.t) (i : Fin k) :
    motion S ((P.probe z).internal i) * shift (assignment S) (P.probe z).native.u i =
      atSite S ((P.key z i),P.addressAt z i) * motion S ((P.probe z).internal i) :=
  translate_site S (translate (P.step z i)) (P.key z i,P.addressAt z i)

end LinearTest.Framing
