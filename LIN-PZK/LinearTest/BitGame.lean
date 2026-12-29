import LinearTest.BitSyntax

/-!
# From pointwise chart acceptance to a perfect parity strategy

The hypothesis for a predicate is acceptance on the actual translated
bit tuple at every point. It neither mentions field masks nor requires
the ports to be distinct. The same strategy also satisfies chart laws,
mark invariance, prime order, cyclic root additions and second differences.
-/
noncomputable section
namespace LinearTest.BitGame
open Test Parity Words Equiv SemidirectProduct

variable {M J E G X : Type} [Group G]

section Lift
variable (f : Letter M J E → G)

def assign : Name M J E → Tag.Integral G Three
  | none => Tag.mark G Three
  | some i => inr (f i)

theorem up_eval {H : Type} [Group H] (r : Name M J E → H) (w : W (Letter M J E)) :
    word (Atom.orient r) (up w) = word (Atom.orient (fun i => r (some i))) w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rw [up,List.map_cons,word,word,← ih]
    rfl

theorem up_tag (w : W (Letter M J E)) :
    word (Atom.orient (assign f)) (up w) = inr (word (Atom.orient f) w) := by
  rw [up_eval]
  exact word_hom inr f w

theorem up_proj (w : W (Letter M J E)) :
    word (Atom.orient (projected (assign f))) (up w) = word (Atom.orient f) w := by
  rw [up_eval]
  rfl

theorem up_external (w : W (Letter M J E)) : External (assign f) (up w) := by
  rw [External,up_tag,up_proj]

end Lift

variable (p : ℕ) [Fact p.Prime] (ρ : G →* Perm X) [Fintype J] [DecidableEq J]
  (b : J → X → Bool) (g : M → G) (T : Three → E → Entry p ρ J)

def names : Letter M J E → Action p ρ J
  | .inl m => act p ρ b (inr (g m))
  | .inr (.inl j) => act p ρ b (inl (Tag.Bits.originalMark (ZMod 2) G Three j))
  | .inr (.inr (i,a)) => shear p ρ i (T i a)

theorem moves_eval (w : W M) :
    word (Atom.orient (names p ρ b g T)) (moves J E w) =
      act p ρ b (inr (word (Atom.orient g) w)) := by
  rw [← word_hom inr,← word_hom (act p ρ b)]
  induction w with
  | nil => rfl
  | cons z w ih =>
    rw [moves,List.map_cons,word,word,← ih]
    rfl

theorem port_eval (w : W M) (j : J) :
    word (Atom.orient (names p ρ b g T)) (port E w j) =
      translated p ρ b (word (Atom.orient g) w) j := by
  rw [port, MarkerWord.append,MarkerWord.append,inv_eval,moves_eval,
    word,word,mul_one,translated,Tag.Bits.originalPort,map_mul,map_mul,map_inv,map_inv]
  rfl

theorem root_eval (i : Three) (a : E) :
    word (Atom.orient (names p ρ b g T)) (root M J i a) = shear p ρ i (T i a) := by
  rw [root,word,word,mul_one]
  rfl

def bitsAt {k : ℕ} (u : Fin k → W M × J) (x : X) : Bits k :=
  fun i => b (u i).2 (ρ (word (Atom.orient g) (u i).1)⁻¹ x)

def Valid : Check M J E → Prop
  | .relation w => word (Atom.orient g) w = 1
  | .stabilizer _ | .order | .difference .. => True
  | .addition i a b c => T i a + T i b = T i c
  | .query u accept _ => ∀ x, accept (bitsAt ρ b g u x) = true

theorem query_mask {k : ℕ} (u : Fin k → W M × J) (accept : Bits k → Bool) (s : Bits k)
    (hs : ¬ accept s = true) (ha : ∀ x, accept (bitsAt ρ b g u x) = true) :
    DualHonest (lin p ρ J) (marked p ρ J) (assign (names p ρ b g T))
      (.mask (portsOf E u s)) := by
  let q : List (G × J × Bool) :=
    List.ofFn fun i => (word (Atom.orient g) (u i).1,(u i).2,s i)
  have hx (x : X) : ∃ a ∈ q, a.2.2 ≠ b a.2.1 (ρ a.1⁻¹ x) := by
    by_contra! h
    apply hs
    have he : s = bitsAt ρ b g u x := funext fun i => h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rw [he,ha]
  have he : Test.ports (projected (assign (names p ρ b g T))) (portsOf E u s) =
      q.map fun a => (translated p ρ b a.1 a.2.1,a.2.2) := by
    simp only [Test.ports,portsOf,q,List.map_ofFn,Function.comp_def,up_proj,port_eval]
  refine ⟨?_,?_⟩
  · intro a hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    exact up_external _ _
  · rw [he]
    exact forbidden p ρ b q hx _

theorem honest [Nonempty X] (v : Check M J E) (h : Valid p ρ b g T v) :
    DualHonest (lin p ρ J) (marked p ρ J) (assign (names p ρ b g T)) (emit p v) := by
  cases v with
  | relation w =>
    apply raw_identity
    change word (Atom.orient g) w = 1 at h
    rw [up_tag,moves_eval,h,map_one,map_one,map_one]
  | stabilizer w =>
    apply Test.fixed _ _ _ none rfl _ (up_external _ _)
    rw [up_proj,moves_eval]
    exact fixed p ρ b _
  | order => exact order_word _ _ _ none rfl (marked_ne p ρ J)
  | addition i a c d =>
    apply raw_identity
    change T i a + T i c = T i d at h
    rw [up_tag,addWord,MarkerWord.append,MarkerWord.append,inv_eval,root_eval,root_eval,
      root_eval,shear_mul,h,mul_inv_cancel,map_one]
  | difference i a c =>
    refine ⟨up_external _ _,up_external _ _,?_⟩
    rw [up_proj,up_proj,root_eval,root_eval,shear_diff]
    rfl
  | query u accept s =>
    rw [emit]
    split
    · exact raw_identity _ _ _ [] rfl
    · exact query_mask p ρ b g T u accept s (by assumption) h

theorem attained [Finite X] [Nonempty X] [Fintype M] [Fintype E] (n L : ℕ)
    {t : ℕ} (w : Bits t → Check M J E) (hp : (2 : ZMod p) ≠ 0)
    (hlen : ∀ z, Bounded n L (w z)) (hw : ∀ z, Valid p ρ b g T (w z)) :
    Game.attained (game p n L w) := by
  letI : Finite (Base ρ J) := Tag.Bits.finite_sample ρ
  exact dual_attained (lin p ρ J) (marked p ρ J) (assign (names p ρ b g T))
    n (width p L) (fun z => emit p (w z)) none
    (fun z => emit_bounded p n L _ (hlen z)) hp (marked_ne p ρ J) rfl
    (fun z => honest p ρ b g T (w z) (hw z))

end LinearTest.BitGame
