import LinearTest.Test
import LinearTest.TagReduction

/-!
# Honest finite strategies for the three test families

The tag assignment lives in the integral semidirect product. Ordinary
relators only need to vanish after reduction. Every translation in a
mask or second difference must represent an external group element.
The chart equations use the original permutation action.
-/
noncomputable section
namespace LinearTest.Test
open Words Parity Equiv SemidirectProduct

variable {I G F : Type} [Group G] [Group F] {t : ℕ} (p : ℕ) [Fact p.Prime]

theorem attained (n L : ℕ) [Fintype I] (w : Bits t → Test I) (y : I)
    [Finite G] (hlen : ∀ z, Bounded n L (w z)) (hp : (2 : ZMod p) ≠ 0)
    (g : I → G) (hy : orderOf (g y) = p) (hw : ∀ z, eval p g y (w z) = 1) :
    Game.attained (game p n L w y) :=
  ReflectSL.attained p (bound p n L) (fun z => compile p y (w z)) y
    (fun z => compile_length p y _ (hlen z)) hp g hy
    (fun z => (word_eval p g y (w z)).trans (hw z))

omit [Fact p.Prime] in
theorem poly_reindex (u : F →* G) (y : G) (l : List (F × ZMod p)) :
    Tag.polynomial (MonoidHom.id G) y (l.map (Prod.map u id)) = Tag.polynomial u y l := by
  simp [Tag.polynomial,Function.comp_def]

omit [Fact p.Prime] in
theorem scale_reindex (u : F →* G) (x : F) (c : ZMod p) (l : List (F × ZMod p)) :
    (Tag.scaleTerms x c l).map (Prod.map u id) =
      Tag.scaleTerms (u x) c (l.map (Prod.map u id)) := by
  simp [Tag.scaleTerms,Function.comp_def,Prod.map]

theorem expand_reindex (u : F →* G) (l : List (F × Bool)) :
    (Tag.expand p l).map (Prod.map u id) = Tag.expand p (l.map (Prod.map u id)) := by
  induction l with
  | nil => simp [Tag.expand,Prod.map]
  | cons a l ih =>
    rcases a with ⟨x,b⟩
    rw [Tag.expand, List.map_append,scale_reindex,scale_reindex,ih,map_one]
    rfl

theorem poly_expand (u : F →* G) (y : G) (l : List (F × Bool)) :
    Tag.polynomial (MonoidHom.id G) y (Tag.expand p (l.map (Prod.map u id))) =
      Tag.polynomial u y (Tag.expand p l) := by
  rw [← expand_reindex,poly_reindex]

omit [Fact p.Prime] in
theorem poly_second (u : F →* G) (y : G) (a b : F) :
    Tag.polynomial (MonoidHom.id G) y (Tag.second p (u a) (u b)) =
      Tag.polynomial u y (Tag.second p a b) := by
  rw [← poly_reindex p u y (Tag.second p a b)]
  simp [Tag.second,Prod.map]

theorem word_hom (u : G →* F) (g : I → G) (w : W I) :
    word (Atom.orient (fun i => u (g i))) w = u (word (Atom.orient g) w) := by
  have h : Atom.orient (fun i => u (g i)) = fun z => u (Atom.orient g z) := by
    funext z
    rcases z with ⟨i,_|_⟩
    · exact (map_inv u (g i)).symm
    · rfl
  rw [h,word_map]

section Honest
variable {X D : Type} [Fintype D] [DecidableEq D] {p : ℕ} [Fact p.Prime]
  (ρ : G →* Perm X) (f : X → ZMod p) (g : I → Tag.Integral G D)

def projected (i : I) : G := (g i).right

def External (a : W I) : Prop :=
  word (Atom.orient g) a = inr (word (Atom.orient (projected g)) a)

def Honest : Test I → Prop
  | .raw w => Tag.realize ρ f (word (Atom.orient g) w) = 1
  | .mask l => (∀ a ∈ l, External g a.1) ∧
      Character.mask (Character.pull (ZMod p) ρ) (ports (projected g) l) f = 0
  | .second a b => External g a ∧ External g b ∧
      Affine.delta ρ (word (Atom.orient (projected g)) a)
        (Affine.delta ρ (word (Atom.orient (projected g)) b) f) = 0

theorem ports_external (l : List (Port I)) (h : ∀ a ∈ l, External g a.1) :
    ports g l = (ports (projected g) l).map (Prod.map inr id) := by
  rw [ports,ports,List.map_map]
  apply List.map_congr_left
  intro a ha
  exact Prod.ext (h a ha) rfl

theorem honest_eval (y : I) (hy : g y = Tag.mark G D) (v : Test I) (h : Honest ρ f g v) :
    eval p (fun i => Tag.realize ρ f (g i)) y v = 1 := by
  rw [← word_eval,word_hom,word_eval]
  cases v with
  | raw => exact h
  | mask l =>
    obtain ⟨ha,hl⟩ := h
    rw [eval,hy,ports_external g l ha,poly_expand,Tag.realize_iff,Tag.eval_expand]
    exact hl
  | second a b =>
    obtain ⟨ha,hb,hab⟩ := h
    unfold External at ha hb
    rw [eval,hy,ha,hb,poly_second,Tag.realize_iff,Tag.eval_second]
    exact hab

theorem tag_attained [Finite X] (n L : ℕ) [Fintype I] (w : Bits t → Test I) (y : I)
    (hlen : ∀ z, Bounded n L (w z)) (hp : (2 : ZMod p) ≠ 0)
    (hf : f ≠ 0) (hy : g y = Tag.mark G D) (hw : ∀ z, Honest ρ f g (w z)) :
    Game.attained (game p n L w y) := by
  letI : Finite (Tag.Model ρ p D) := Tag.finite_model ρ
  apply attained p n L w y hlen hp (fun i => Tag.realize ρ f (g i))
  · rw [hy, Tag.realize_order ρ f hf]
  · exact fun z => honest_eval ρ f g y hy (w z) (hw z)

end Honest
end LinearTest.Test
