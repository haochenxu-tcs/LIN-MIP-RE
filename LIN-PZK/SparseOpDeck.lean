import SparseOpTests

/-!
# Fair sampling of the sparse product and anchor words

The index types B and J are fixed. A group of order 168 · 2^m permits
a sampler with m + O(1) fair bits. Unused slots accept with the empty
word. The embedding below is arbitrary, so this result concerns the
finite distribution and word lengths, independently of lookup costs.
-/
noncomputable section
namespace PZK.SparseOp.Deck

open LinearTest LinearTest.Test LinearTest.Atom LinearTest.Words Finset Filter
  LinearTest.Parity LinearTest.Correction
open scoped BigOperators Topology Classical

section Finite
variable {I A B J F : Type} [Fintype B] [Fintype J] [Group F] [Fintype F] {m : ℕ}

abbrev Slot (F B J : Type) (m : ℕ) :=
  (B × F) ⊕ ((B ⊕ J) × Fin (2^m))

def extra (B J : Type) [Fintype B] [Fintype J] :=
  Nat.clog 2 (169 * Fintype.card B + Fintype.card J)

omit [Group F] in
theorem slot_embedding (B J : Type) [Fintype B] [Fintype J] (hc : Fintype.card F = 168 * 2^m) :
    Nonempty (Slot F B J m ↪ Bits (extra B J + m)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [bit_card,pow_add]
  simp only [Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hc]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right (2^m)
    (Nat.le_pow_clog (by decide : 1 < (2:ℕ)) (169 * Fintype.card B + Fintype.card J)))
  ring

def entry (ext : F → I) (gen : B → F) (anchor : B → I)
    (h k : J → Fin (2^m) → F) : Slot F B J m → W I
  | .inl (s,t) => mulWord ext (gen s) t
  | .inr (.inl s,_) => anchorWord (anchor s) (ext (gen s))
  | .inr (.inr j,z) => mulWord ext (h j z) (k j z)

def tape (ι : Slot F B J m ↪ Bits (extra B J + m)) (w : Slot F B J m → W I)
    (x : Bits (extra B J + m)) : Test I :=
  if p : ∃ a, ι a = x then .raw (w p.choose) else .raw []

omit [Group F] in
theorem tape_slot (ι : Slot F B J m ↪ Bits (extra B J + m)) (w : Slot F B J m → W I)
    (a : Slot F B J m) : tape ι w (ι a) = .raw (w a) := by
  have p : ∃ x, ι x = ι a := ⟨a,rfl⟩
  rw [tape,dif_pos p,ι.injective p.choose_spec]

theorem bounded (ι : Slot F B J m ↪ Bits (extra B J + m))
    (ext : F → I) (gen : B → F) (anchor : B → I) (h k : J → Fin (2^m) → F)
    (x : Bits (extra B J + m)) : Bounded 0 3 (tape ι (entry ext gen anchor h k) x) := by
  unfold tape
  split
  · rename_i p
    rcases p.choose with ⟨s,t⟩ | ⟨s|j,z⟩ <;> simp [entry,Bounded,mulWord,anchorWord]
  · simp [Bounded]

omit [Group F] in
theorem branch {Ω : Type} [Fintype Ω] (ι : Slot F B J m ↪ Bits (extra B J + m))
    (w : Slot F B J m → W I) (f : W I → ℝ) (hf : ∀ a, 0 ≤ f a)
    (e : Ω ↪ Slot F B J m) (hs : 2^m ≤ Fintype.card Ω) :
    (𝔼 z, f (w (e z))) ≤ (2:ℝ)^extra B J * rawMean (tape ι w) f := by
  let cost := fun x => rawValue f (tape ι w x)
  have nneg (x) : 0 ≤ cost x := by
    unfold cost tape
    split <;> exact hf _
  have H : (∑ z, f (w (e z))) ≤ ∑ x, cost x := by
    have he : (∑ z, f (w (e z))) = ∑ z, cost ((ι ∘ e) z) := by
      simp only [cost,Function.comp_apply,tape_slot,rawValue]
    rw [he,← sum_image (f := cost) (ι.injective.comp e.injective).injOn]
    exact sum_le_univ_sum_of_nonneg nneg
  rw [← Fintype.card_mul_expect,← Fintype.card_mul_expect,bit_card,pow_add,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,mul_comm ((2:ℝ)^extra B J),mul_assoc] at H
  refine le_of_mul_le_mul_left (le_trans ?_ H) (by positivity)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (expect_nonneg fun _ _ => hf _)


variable [Fintype A] [DecidableEq A] {r : A → ℕ}

/-- Each generator, anchor, and address marginal has a fixed lower
sampling weight, independent of the dimension and the input length. -/
theorem estimates (ι : Slot F B J m ↪ Bits (extra B J + m))
    (ext : F → I) (gen : B → F) (anchor : B → I) (h k : J → Fin (2^m) → F)
    (hc : Fintype.card F = 168 * 2^m) (Y : I → U r) (p : ℕ) [Fact p.Prime] (y : I) :
    let X := fun g => Y (ext g)
    let D := (2:ℝ)^extra B J * average Y p y (tape ι (entry ext gen anchor h k))
    (∀ s, etaAt X (gen s) ≤ D) ∧
    (∀ s, HS.dist₂ (Y (anchor s)) (X (gen s)) ^ 2 ≤ D) ∧
    ∀ j, test X (h j) (k j) ≤ D := by
  intro X D
  let w := entry ext gen anchor h k
  have H {Ω : Type} [Fintype Ω] (e : Ω ↪ Slot F B J m) (hs : 2^m ≤ Fintype.card Ω) :
      (𝔼 z, rawError Y (w (e z))) ≤ D :=
    (branch ι w _ (rawError_nonneg Y) e hs).trans (mul_le_mul_of_nonneg_left
      (rawMean_le Y p y _) (by positivity))
  have hs : 2^m ≤ Fintype.card (Fin (2^m)) := by simp
  refine ⟨?_,?_,?_⟩
  · intro s
    let e : F ↪ Slot F B J m := ⟨fun t => .inl (s,t),by intro t u he; simpa using he⟩
    rw [show X = fun g => Y (ext g) from rfl,fixed_error]
    exact H e (by rw [hc]; omega)
  · intro s
    let e : Fin (2^m) ↪ Slot F B J m :=
      ⟨fun z => .inr (.inl s,z),by intro t u he; simpa using he⟩
    have hb : (𝔼 _z : Fin (2^m), rawError Y (anchorWord (anchor s) (ext (gen s)))) ≤ D :=
      H e hs
    rw [Fintype.expect_const,anchor_error] at hb
    exact hb
  · intro j
    let e : Fin (2^m) ↪ Slot F B J m :=
      ⟨fun z => .inr (.inr j,z),by intro t u he; simpa using he⟩
    have hb : (𝔼 z, rawError Y (mulWord ext (h j z) (k j z))) ≤ D := H e hs
    simp only [multiplication_error] at hb
    simp only [test,hs_sq_div]
    exact hb


end Finite

section Sequences
variable {I A F : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {r : ∀ i, A i → ℕ} [∀ i, Nonempty (Pt (r i))]
    [∀ i, Group (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {l : Filter ℕ}
    {Γ : Type} [Group Γ] [Countable Γ] {S : Set Γ} [Fintype S]
    {J : Type} [Fintype J] {p : ℕ} [Fact p.Prime] {t : ℕ → ℕ} {n L : ℕ}

/-- Point extraction from two vanishing compiled word averages.
The first contains the retained tests and the second contains the
fairly sampled multiplications and anchors. No full table is assumed. -/
theorem extraction (h : RelativeT.Property Γ ⊤) (hS : Subgroup.closure S = ⊤)
    (q : ∀ i, Γ →* F i) (hq : ∀ i, Function.Surjective (q i))
    (σ : ∀ i, I i → Option (F i)) (Y : ∀ i, I i → U (r i))
    (ext : ∀ i, F i → I i) (anchor : Γ → ∀ i, I i)
    (hσ : ∀ i j g, σ i j = some g → ext i g = j)
    (y : ∀ i, I i) (u : ∀ i, W (I i) → Bool) (v : ∀ i, Bits (t i) → Test (I i))
    (f : ∀ i, A i → ZMod p) (e : ℕ → ℝ)
    (hn : ∀ i z, Bounded n L (v i z)) (hsig : ∀ i, σ i (y i) = none)
    (ha : Tendsto (fun i => average (Y i) p (y i) (v i)) l (𝓝 0))
    (hy : Tendsto (fun i => HS.dist₂ (Y i (y i)) (phase (liftColor (r i) (f i)))) l (𝓝 0))
    (hm : ∀ b : ℝ, b < 1/36 → ∀ᶠ i in l, b < Atom.failure (liftColor (r i) (f i)))
    (he : Tendsto e l (𝓝 0))
    (hf : ∀ i j, used (u i) (v i) j → σ i j = none → NearSigns (Y i j) (e i^2 * N (r i)))
    (hb : ∀ i j, used (u i) (v i) j → σ i j = none → NearSigns (Y i j)⁻¹ (e i^2 * N (r i)))
    (hzf : ∀ a ∈ S, NormalizesSigns l (fun i => Y i (anchor a i)))
    (hzb : ∀ a ∈ S, NormalizesSigns l (fun i => (Y i (anchor a i))⁻¹))
    (C : ℝ) (m : ℕ → ℕ) (a : J → ∀ i, Fin (2^m i) → F i)
    (hc : ∀ i, Fintype.card (F i) = 168 * 2^m i)
    (enum : ∀ i, List (F i)) (hall : ∀ i g, g ∈ enum i)
    (ι : ∀ i, Slot (F i) S J (m i) ↪ Bits (extra S J + m i))
    (hdom : ∀ i g, occurrence (σ i) p (y i) (v i) g ≤
      C * ((∑ s : S, pointLaw (q i s) g) + ∑ j, frequency (a j i) g))
    (hdeck : Tendsto (fun i => average (Y i) p (y i)
      (tape (ι i) (entry (ext i) (fun s : S => q i s) (fun s : S => anchor s i)
        (fun j => a j i) (fun j => SparseMatch.factor (enum i) (a j i))))) l (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (R : ∀ i, I i → Equiv.Perm (Pt (extend (r i) (k i))))
      (T : ∀ i, F i → Equiv.Perm (Pt (extend (r i) (k i)))) (d : ℕ → ℝ),
      Tendsto (fun i => (k i : ℝ) / N (r i)) l (𝓝 0) ∧ Tendsto d l (𝓝 0) ∧
      (∀ i g a, disagreement (T i g * T i a) (T i (g*a)) ≤ 45 * (d i)^2) ∧
      (∀ b : ℝ, b < 1/36 → ∀ᶠ i in l,
        b < Atom.failure (liftColor (extend (r i) (k i)) (fun a => Option.elim a 0 (f i)))) ∧
      Tendsto (fun i => 𝔼 z, pointLoss (u i) (assignPerm (σ i) (R i) (T i))
        (fun a => Option.elim a 0 (f i)) (v i z)) l (𝓝 0) ∧
      Tendsto (fun i => ham (R i (y i))) l (𝓝 0) ∧
      (∀ a ∈ S, (∀ i, used (u i) (v i) (anchor a i) ∧ σ i (anchor a i) = none) →
        Tendsto (fun i => disagreement (R i (anchor a i)) (T i (q i a))) l (𝓝 0)) ∧
      ∀ j : ∀ i, I i, (∀ i, used (u i) (v i) (j i) ∧ σ i (j i) = none) →
        (∀ a ∈ S, Tendsto (fun i =>
          HS.dist₂ (Y i (anchor a i) * Y i (j i)) (Y i (j i) * Y i (anchor a i))) l (𝓝 0)) →
        ∃ b : ℕ → ℝ, Tendsto b l (𝓝 0) ∧ ∀ i g,
          disagreement (T i g * R i (j i)) (R i (j i) * T i g) ≤ b i := by
  let X := fun i g => Y i (ext i g)
  let k := fun j i => SparseMatch.factor (enum i) (a j i)
  have hmatch (j i) := SparseMatch.matched (enum i) (a j i) (hall i) (hc i)
  have H (i) := estimates (ι i) (ext i) (fun s : S => q i s) (fun s : S => anchor s i)
    (fun j => a j i) (fun j => k j i) (hc i) (Y i) p (y i)
  have bound := hdeck.const_mul ((2:ℝ)^extra S J)
  rw [mul_zero] at bound
  refine sparse_tests h hS q hq σ Y X (fun g i => Y i (anchor g i)) y u v f e hn hsig
    ?_ hy hm he hf hb ?_ ?_ hzf hzb C (fun i => 2^m i) a k
    (fun j i => (hmatch j i).1) (fun j i => (hmatch j i).2) hc hdom ?_ |> fun result => ?_
  · obtain ⟨k',R,T,d,hk,hd,hprod,hmass,hpoint,hphase,hanchor,hcomm⟩ := result
    exact ⟨k',R,T,d,hk,hd,hprod,hmass,hpoint,hphase,
      fun a ha hu => hanchor a ha (anchor a) hu (fun i => rfl),hcomm⟩

  · have heq (i) : assign (σ i) (Y i) (X i) = Y i := by
      funext j
      cases hj : σ i j with
      | none => simp [assign,hj]
      | some g => simp [assign,hj,X,hσ i j g hj]
    simpa only [heq] using ha
  · intro g hg
    exact squeeze_zero (fun _ => div_nonneg (expect_nonneg fun _ _ => sq_nonneg _)
      (Nat.cast_nonneg _)) (fun i => (H i).1 ⟨g,hg⟩) bound
  · intro g hg
    have e' := squeeze_zero (fun _ => sq_nonneg _) (fun i => (H i).2.1 ⟨g,hg⟩) bound
    simpa only [Real.sqrt_sq (HS.invariant.nonneg _ _),Real.sqrt_zero] using e'.sqrt
  · intro j
    exact squeeze_zero (fun _ => expect_nonneg fun _ _ => sq_nonneg _)
      (fun i => (H i).2.2 j) bound

end Sequences
end PZK.SparseOp.Deck
