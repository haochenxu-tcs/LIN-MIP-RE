import Recovery.FrAmbient
import Recovery.FrAddresses
import Recovery.HonReadout

/-! Uniform commutation at every address of a table, obtained from
the literal fixed tests of the roster and its external anchor checks. -/
noncomputable section
namespace LinearTest.Framing
set_option synthInstance.maxSize 4096
open Draw Test Words BitGame BitGame.ExternalPorts Equiv ChartsRecovery Filter Hon
open scoped Classical Topology
set_option maxHeartbeats 1600000
variable {r k p : ℕ} {O J H : Type} [Fact p.Prime]

section
variable {P : Plan r k O} (S : P.Points p)

def nativeBit (j : P.J) := S.native (some (.inr (.inl j)))
def nativeMove (g : Ground r) := S.native (some (.inl g))
def outside (s : Residue P.m) : Perm (Atom.Pt S.dim) :=
  if s = 0 then 1 else S.external (offset s)

theorem site_formula (j : P.J) (s : Residue P.m) :
    atSite S (j,s) = (outside S s * nativeBit S j * (outside S s)⁻¹)⁻¹ := by
  rw [atSite,up_eval,port,MarkerWord.append,inv_eval,MarkerWord.append]
  have h : word (Atom.orient (fun i => assignment S (some i)))
      (moves P.J P.H (offsetWord (I := Ground r) s)) = outside S s := by
    unfold offsetWord outside
    split
    · rfl
    · rw [moves,List.map_cons,List.map_nil,word,word,mul_one]
      rfl
  rw [h,word,word,mul_one]
  rfl

theorem site_gap (j : P.J) (s : Residue P.m) (w : W (Ground r)) :
    gap (Framing.motion S w) (atSite S (j,s)) ≤
    gap (word (Atom.orient (nativeMove S)) w) (nativeBit S j) +
      2 * gap (outside S s) (word (Atom.orient (nativeMove S)) w) := by
  rw [site_formula]
  change gap (word (Atom.orient (nativeMove S)) w)⁻¹ _ ≤ _
  rw [gap_inv, gap_reverse (word _ _) (nativeBit S j)]
  exact gap_conj .. 

end

theorem comm_measure {X I : Type} [Fintype X] (u : I → Perm X) (x : I) (w : W I) :
    Hamming.d (word (Atom.orient u) (commuteWord w x)) 1 =
      gap (word (Atom.orient u) w) (u x) := by
  rw [commuteWord,rel,MarkerWord.append,inv_eval,MarkerWord.append,MarkerWord.append,
    eval_single,gap,← Hamming.invariant.right (u x * word (Atom.orient u) w) _ 1,
    inv_mul_cancel_right,one_mul]

variable [Fintype J] [Fintype H] (A : Hon.System r k J H) (B : Family r k O J) (ℓ : ℕ)
    {l : Filter ℕ} {R : Plan.Presentation.MatrixData (A.pad B) p}
    {S : ∀ i, (A.pad B i).Points p} {d : ℕ → ℝ}
    (hs : (A.presentation B ℓ).Readout R l S d)

include hs in
theorem uniform_gap (h : A.ExternalSplit) (j : J) (w : W (Ground r))
    (hw : A.Has (.raw (commuteWord (rename chartName w) (bitName j)))) :
    ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ i s,
      gap (Framing.motion (S i) w) (atSite (S i) (B.e i j,s)) ≤ b i := by
  have he : ∀ g, ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧
      ∀ i s, gap (outside (S i) s) (nativeMove (S i) g) ≤ b i := by
    intro g
    obtain ⟨b,hb,hb'⟩ := A.external_uniform B ℓ hs h g
    refine ⟨b,hb,fun i s => ?_⟩
    have hh := hb' i (offset s)
    rw [Atom.disagreement_ham,Plan.Roster.ham_d,
      ← Hamming.invariant.left ((S i).native (some (.inl g)) * (S i).external (offset s)) _ 1,
      mul_inv_cancel_left,mul_one] at hh
    have ha : gap ((S i).external (offset s)) (nativeMove (S i) g) ≤ b i := hh
    unfold outside
    split
    · rw [gap_one]
      exact (gap_nonneg ..).trans ha
    · exact ha
  obtain ⟨b,hb,hb'⟩ := gap_word (fun i => nativeMove (S i)) (fun i => outside (S i)) he w
  have hg : Tendsto (fun i => gap (word (Atom.orient (nativeMove (S i))) w)
      (nativeBit (S i) (B.e i j))) l (𝓝 0) := by
    have hh := A.word_limit B ℓ hs hw
    simp only [comm_measure,rename_eval] at hh
    exact hh
  refine ⟨fun i => gap (word (Atom.orient (nativeMove (S i))) w) (nativeBit (S i) (B.e i j)) + 2 * b i,?_,fun i s => (site_gap (S i) (B.e i j) s w).trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hb' i s) (by norm_num)))⟩
  simpa using hg.add (hb.const_mul 2)

theorem has_guard (σ : J → Shape r) (R : Relators r J (Generate.H r p J))
    (C : Lift.Laws (Generate.directionMap r p J)) (j : J) (t : Ground r) :
    (Generate.concrete k p σ R C).Has
      (.raw (commuteWord (rename chartName (guardWord (σ j) t)) (bitName j))) :=
  ⟨.inl (.inl (.inl (.inl (.inr (.inr (j,t)))))),rfl⟩

end LinearTest.Framing
