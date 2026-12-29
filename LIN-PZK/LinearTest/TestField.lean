import LinearTest.Test
import LinearTest.AtomPolynomial

/-! # Point semantics of the actual emitted phase words (P (2.1), (2.2))

The product group below records two evaluations of a free word. Its two
coordinates need not obey any relations with each other. -/
noncomputable section
namespace LinearTest.Test
open Atom Words
open scoped Classical
variable {I G H : Type} [Group G] [Group H] {p : ℕ}

theorem word_map (φ : G →* H) (g : I → G) (w : W I) :
    φ (word (orient g) w) = word (orient (fun i => φ (g i))) w := by
  induction w with
  | nil => exact map_one _
  | cons z w ih =>
    rw [word,word,map_mul,ih]
    rcases z with ⟨i,_|_⟩ <;> simp [orient]

theorem terms_polynomial (φ : G →* H) (g : I → G) (y : H) (l : List (W I × ZMod p)) :
    Tag.polynomial φ y (terms g l) =
    Tag.polynomial (MonoidHom.id H) y (terms (fun i => φ (g i)) l) := by
  simp [Tag.polynomial,terms,Function.comp_def,word_map]

theorem terms_eval {X : Type} (ρ : G →* Equiv.Perm X) (g : I → G)
    (f : X → ZMod p) (l : List (W I × ZMod p)) :
    Tag.eval ρ f (terms g l) =
    Tag.eval (MonoidHom.id _) f (terms (fun i => ρ (g i)) l) := by
  funext x
  simp [Tag.eval,terms,Function.comp_def,word_map]

variable {A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ} [Nonempty (Pt r)]
  {Y : I → U r} {S : I → Equiv.Perm (Pt r)} {e δ : ℝ} {y : I}
  [Fact p.Prime] {f : A → ZMod p}

def wordOK (Y : I → U r) (S : I → Equiv.Perm (Pt r)) (e : ℝ) (w : W I) :=
  Carries (word (orient Y) w) (word (orient S) w) e

omit [Nonempty (Pt r)] in
theorem wordOK.append {a b : W I} {d : ℝ} (ha : wordOK Y S e a) (hb : wordOK Y S d b) :
    wordOK Y S (e+d) (a++b) := by
  unfold wordOK
  rw [MarkerWord.append, MarkerWord.append]
  exact Carries.mul ha hb

omit [Nonempty (Pt r)] in
theorem wordOK.subsets (p : ℕ) [Fact p.Prime] (l : List (Port I)) (he : 0 ≤ e)
    (h : ∀ a ∈ l, wordOK Y S e a.1) :
    ∀ a ∈ subsets p l, wordOK Y S (l.length * e) a.1 := by
  induction l with
  | nil =>
    intro a ha
    simp [Test.subsets] at ha
    subst a
    simpa only [List.length_nil,Nat.cast_zero,zero_mul] using
      (show wordOK Y S 0 [] from Carries.one r)
  | cons z l ih =>
    rcases z with ⟨v,b⟩
    specialize ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    intro a ha
    rw [Test.subsets,List.mem_append] at ha
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    rcases ha with hu|hu
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hu
      exact Carries.mono (V := word (orient Y) c.1) (σ := word (orient S) c.1) (ih c hc)
        (le_add_of_nonneg_left he)
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hu
      exact (h _ List.mem_cons_self).append (ih c hc)

theorem poly_transfer (hy : HS.dist₂ (Y y) (phase (liftColor r f)) ≤ δ)
    (l : List (W I × ZMod p)) (h : ∀ a ∈ l, wordOK Y S e a.1) :
    sep p * failure (Tag.eval (MonoidHom.id _) (liftColor r f) (terms S l)) ≤
      (HS.dist₂ (word (orient Y) (poly y l)) 1 + l.length * (p * (δ + 2*e)))^2 := by
  let g := fun i => (Y i, S i)
  let φ := MonoidHom.fst (U r) (Equiv.Perm (Pt r))
  let ρ := MonoidHom.snd (U r) (Equiv.Perm (Pt r))
  have hh : ∀ a ∈ terms g l, Carries (φ a.1) (ρ a.1) e := by
    intro a ha
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    simp only [word_map]
    exact h c hc
  have hb := polynomial_bound φ ρ hy (terms g l) hh
  rw [terms_eval,terms_polynomial,show (terms g l).length = l.length from List.length_map _] at hb
  rw [poly_eval]
  exact hb

def queries {X : Type} (S : I → Equiv.Perm X) (l : List (Port I)) : Character.Query (W I) X :=
  l.map fun a => (a.1,a.2,(word (orient S) a.1)⁻¹)

theorem mask_transfer (hy : HS.dist₂ (Y y) (phase (liftColor r f)) ≤ δ)
    (he : 0 ≤ e) (l : List (Port I)) (h : ∀ a ∈ l, wordOK Y S e a.1) :
    sep p * failure (Character.observed (liftColor r f) (queries S l)) ≤
      (HS.dist₂ (word (orient Y) (compile p y (.mask l))) 1 +
        (2:ℝ)^l.length * (p * (δ + 2*(l.length*e))))^2 := by
  have hh := poly_transfer hy _ (wordOK.subsets p l he h)
  have hq : Tag.occurrence (queries S l) = ports S l := by
    simp [queries,Tag.occurrence,ports,Function.comp_def]
  rw [terms_subsets,← hq,Tag.eval_expand,Tag.observed_mask,subsets_length,
    Nat.cast_pow,Nat.cast_ofNat] at hh
  exact hh

theorem second_transfer (hy : HS.dist₂ (Y y) (phase (liftColor r f)) ≤ δ)
    (he : 0 ≤ e) (a b : W I) (ha : wordOK Y S e a) (hb : wordOK Y S e b) :
    sep p * failure (Affine.delta (MonoidHom.id _) (word (orient S) a)
      (Affine.delta (MonoidHom.id _) (word (orient S) b) (liftColor r f))) ≤
      (HS.dist₂ (word (orient Y) (compile p y (.second a b))) 1 +
        4 * (p * (δ + 2*(e+e))))^2 := by
  let l : List (W I × ZMod p) := [(a++b,1),(a,-1),(b,-1),([],1)]
  have hm : ∀ z ∈ l, wordOK Y S (e+e) z.1 := by
    simp only [l,List.mem_cons,List.not_mem_nil,or_false]
    rintro z (rfl|rfl|rfl|rfl)
    · exact ha.append hb
    · exact Carries.mono ha (le_add_of_nonneg_left he)
    · exact Carries.mono hb (le_add_of_nonneg_left he)
    · exact Carries.mono (Carries.one r) (add_nonneg he he)
  have hh := poly_transfer hy l hm
  have heq : terms S l = Tag.second p (word (orient S) a) (word (orient S) b) := by
    simp [l,terms,Tag.second,MarkerWord.append,word]
  rw [heq,Tag.eval_second,show (l.length : ℝ) = 4 by norm_num [l]] at hh
  exact hh

end LinearTest.Test
