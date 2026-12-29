import LinearTest.BitModule

/-!
# Chart words and repeated translated bit predicates (P §2.1)

The sampler chooses the proposed pattern. Accepted patterns emit an
empty word. Rejected patterns emit a mask with the chosen translations
in their input order. The predicate, sample and lengths are independent
of the honest representation.
-/
noncomputable section
namespace LinearTest.BitGame
open Test Parity Words

inductive Check (M J E : Type)
  | relation (w : W M)
  | stabilizer (w : W M)
  | order
  | addition (i : Three) (a b c : E)
  | difference (i : Three) (a b : E)
  | query {k : ℕ} (u : Fin k → W M × J) (accept : Bits k → Bool) (s : Bits k)

abbrev Letter (M J E : Type) := M ⊕ J ⊕ Three × E
abbrev Name (M J E : Type) := Option (Letter M J E)
variable {M J E : Type}

def up (w : W (Letter M J E)) : W (Name M J E) := w.map fun z => (some z.1,z.2)

def moves (J E : Type) (w : W M) : W (Letter M J E) :=
  w.map fun z => (.inl z.1,z.2)

def port (E : Type) (w : W M) (j : J) : W (Letter M J E) :=
  moves J E w ++ [(.inr (.inl j),true)] ++ Test.inv (moves J E w)

def root (M J : Type) (i : Three) (a : E) : W (Letter M J E) :=
  [(.inr (.inr (i,a)),true)]

def addWord (M J : Type) (i : Three) (a b c : E) : W (Letter M J E) :=
  root M J i a ++ root M J i b ++ Test.inv (root M J i c)

def portsOf (E : Type) {k : ℕ} (u : Fin k → W M × J) (s : Bits k) :
    List (Port (Name M J E)) :=
  List.ofFn fun i => (up (port E (u i).1 (u i).2),s i)

def emit (p : ℕ) : Check M J E → Test (Name M J E)
  | .relation w => .raw (up (moves J E w))
  | .stabilizer w => .raw (fixWord none (up (moves J E w)))
  | .order => .raw (List.replicate p (none,true))
  | .addition i a b c => .raw (up (addWord M J i a b c))
  | .difference i a b => .second (up (root M J i a)) (up (root M J i b))
  | .query u accept s => if accept s then .raw [] else .mask (portsOf E u s)

def Bounded (n L : ℕ) : Check M J E → Prop
  | .relation w | .stabilizer w => w.length ≤ L
  | .addition .. | .difference .. | .order => True
  | @Check.query _ _ _ k u _ _ => k ≤ n ∧ ∀ i, (u i).1.length ≤ L

def width (p L : ℕ) := max p (2*L + 3)

theorem emit_bounded (p n L : ℕ) (v : Check M J E) (h : Bounded n L v) :
    Test.Bounded n (width p L) (emit p v) := by
  cases v with
  | relation w | stabilizer w =>
    simp only [emit,Test.Bounded,fixWord,up,moves,Test.inv,List.length_map,List.length_append,
      List.length_reverse,List.length_cons,List.length_nil,width]
    change w.length ≤ L at h
    omega
  | order => simp [emit,Test.Bounded,width]
  | addition i a b c =>
    simp only [emit,Test.Bounded,up,addWord,root,Test.inv,List.length_map,List.length_append,
      List.length_reverse,List.length_cons,List.length_nil,width]
    omega
  | difference i a b =>
    simp only [emit,Test.Bounded,up,root,List.length_map,List.length_cons,List.length_nil,width]
    omega
  | query u acc s =>
    obtain ⟨hk,hu⟩ := h
    rw [emit]
    split
    · exact Nat.zero_le _
    refine ⟨by simpa [portsOf] using hk, ?_⟩
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    simp only [up,port,moves,Test.inv,List.length_map,List.length_append,
      List.length_reverse,List.length_cons,List.length_nil,width]
    have := hu i
    omega

variable (p : ℕ) [Fact p.Prime] (n L : ℕ)
  [Fintype M] [Fintype J] [Fintype E] {t : ℕ} (w : Bits t → Check M J E)

def game := Test.game p n (width p L) (fun z => emit p (w z)) none

theorem arity : Game.ArityFour (game p n L w) := Test.arity _ _ _ _ _

end LinearTest.BitGame
