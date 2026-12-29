import Recovery.TimeLayout
import Recovery.TimeNative
import LinearTest.DrawTrials

/-! # Projecting a native arithmetic test onto a fixed alphabet

A nonzero address contributes the plane of the corresponding cyclic
matrix. At zero, the letter is omitted. The same optional letter controls
both occurrences in the conjugated bit, even on random collisions.
-/
noncomputable section
namespace LinearTest.Time.Probe
open Test BitGame Parity
open Encode (entry word annotate translate)

variable {m t k : ℕ} {K J H : Type}

abbrev Site := Option (Fin 5)
abbrev PortData (K J : Type) := W K × J × Site
abbrev Label (K J H : Type) := BitGame.Name K J H ⊕ Cell

def symbol (d : ℕ) (x : Draw.GroupAt m) := plane x.val d
def lamp (K : Type) (d : ℕ) : Draw.Label K m → K ⊕ Cell := Sum.map id (symbol d)
def step (x : K) : Label K J H := .inl (some (.inl x))
def read (j : J) : Label K J H := .inl (some (.inr (.inl j)))
def place (J H : Type) (d : ℕ) : Draw.Label K m → Label K J H :=
  Sum.elim step (fun g => .inr (symbol d g))

def conjugate (j : J) (v : W (Label K J H)) : W (Label K J H) :=
  v ++ [(read j,true)] ++ Test.inv v

theorem place_port (H : Type) (d : ℕ) (v : W (Draw.Label K m)) (j : J) :
    word (lamp _ d) (Test.rename Draw.regroup (up (port H v j))) =
      conjugate j (word (place J H d) v) := by
  have h (a : Draw.Label K m) :
      lamp (BitGame.Name K J H) d (Draw.regroup (some (.inl a))) = place J H d a := by
    cases a <;> rfl
  simp [word,entry,Test.rename,up,port,moves,Test.inv,List.map_map,
    Function.comp_def,conjugate,h]
  rfl

def letter (a : Draw.Residue m) (d : ℕ) : Option Cell :=
  if a = 0 then none else some (symbol d (Draw.offset a))

def movement (v : W K) (s : Option Cell) : W (Label K J H) :=
  word step v ++ s.toList.map (fun g => (.inr g,true))

theorem place_motion (J H : Type) (d : ℕ) (v : W K) (a : Draw.Residue m) :
    word (place J H d) (Test.rename Sum.inl v ++ Draw.offsetWord a) =
      movement v (letter a d) := by
  by_cases h : a = 0 <;>
    simp [word,Test.rename,Draw.offsetWord,letter,movement,entry,h,Function.comp_def,place]

def render (H : Type) (ports : Fin k → PortData K J) (s : Bits k)
    (pass : Bool) (cells : Site → Option Cell) : Test (Label K J H) :=
  if pass then .raw [] else .mask (List.ofFn fun i =>
    (conjugate (ports i).2.1 (movement (ports i).1 (cells (ports i).2.2)),s i))

theorem projected (H : Type) (d : ℕ) (E : Draw.Residue m)
    (z : Bits (m+(m+t))) (ports : Fin k → PortData K J) (accept : Bits k → Bool)
    (s : Bits k) :
    translate (lamp _ d) (Draw.run H (Draw.access E z ports accept).native s) =
      render H ports s (accept s) (fun u => letter (Draw.siteAt E z u) d) := by
  unfold Draw.run Draw.access ExternalPorts.via render
  dsimp only
  split
  · rfl
  · simp only [translate,Draw.switchPorts,portsOf,List.map_ofFn,Function.comp_def,
      annotate,place_port,place_motion]

end LinearTest.Time.Probe
