import LinearTest.BitGame
import LinearTest.TestPoints

/-!
# Transport of occurrence-wise point checks to repaired components (P §5)

The local comparison map need not be bijective, injective or equivariant.
Its failure to intertwine a particular port is counted on the local domain.
This covers pullbacks to an auxiliary finite quotient. All observed test
words still use a single assignment on the original point set.
-/
noncomputable section
namespace LinearTest.BitGame
open Character Equiv Parity Words Finset
open scoped BigOperators Classical

variable {B Ω U L L' : Type} [CommGroup B] [Fintype U] {p : ℕ} [Fact p.Prime]

theorem observed_labels (f : Ω → ZMod p) (q : Query L Ω) (q' : Query L' Ω)
    (h : q.map Prod.snd = q'.map Prod.snd) : observed f q = observed f q' := by
  induction q generalizing q' with
  | nil =>
    cases q' with
    | nil => rfl
    | cons => simp at h
  | cons z q ih =>
    cases q' with
    | nil => simp at h
    | cons w q' =>
      rcases z with ⟨a,b,s⟩
      rcases w with ⟨c,d,t⟩
      simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨rfl,rfl⟩,hh⟩ := h
      rw [observed,observed,ih q' hh]

omit [Fact p.Prime] in
theorem shift_bound (j : U → Ω) (f : Ω → ZMod p) (g : U → ZMod p)
    (s : Perm Ω) (t : Perm U) :
    ham ((f ∘ s) ∘ j) (g ∘ t) ≤ ham (f ∘ j) g + ham (s ∘ j) (j ∘ t) := by
  apply le_trans _ (Nat.add_le_add_right (ham_perm (f ∘ j) g t) _)
  apply ham_union
  intro x hx hy
  change f (j (t x)) = g (t x) at hx
  change s (j x) = j (t x) at hy
  exact (congrArg f hy).trans hx

theorem pullback_bound (j : U → Ω) (f : Ω → ZMod p) (g : U → ZMod p)
    (τ : B →* Perm U) (q : Query B Ω) (δ : ℕ)
    (hc : ∀ z ∈ q, ham (z.2.2 ∘ j) (j ∘ τ (z.1⁻¹)) ≤ δ) :
    ham (observed f q ∘ j) (mask (pull _ τ) (pattern q) g) + δ ≤
      2 ^ q.length * (ham (f ∘ j) g + δ) := by
  induction q with
  | nil => simp [observed,pattern,mask]
  | cons z q ih =>
    rcases z with ⟨a,b,s⟩
    let u := observed f q
    let v := mask (pull (ZMod p) τ) (pattern q) g
    have hm : ham ((u ∘ s) ∘ j) (v ∘ τ a⁻¹) ≤ ham (u ∘ j) v + δ :=
      (shift_bound _ _ _ _ _).trans (Nat.add_le_add_left (hc _ List.mem_cons_self) _)
    have hle : ham (observed f ((a,b,s)::q) ∘ j)
        (mask (pull _ τ) (pattern ((a,b,s)::q)) g) ≤
        ham (u ∘ j) v + ham ((u ∘ s) ∘ j) (v ∘ τ a⁻¹) := by
      apply ham_union
      intro x hx hy
      change (2 : ZMod p)⁻¹ * ((u ∘ j) x + sign _ b * ((u ∘ s) ∘ j) x) =
        (2 : ZMod p)⁻¹ * (v x + sign _ b * (v ∘ τ a⁻¹) x)
      rw [hx,hy]
    specialize ih (fun z hz => hc z (List.mem_cons_of_mem _ hz))
    change ham (u ∘ j) v + δ ≤ _ at ih
    rw [List.length_cons,pow_succ,mul_comm _ 2,mul_assoc,two_mul]
    omega

variable {k : ℕ}

def charge (j : U → Ω) (f : Ω → ZMod p) (a : Fin k → B) (s : Fin k → Perm Ω)
    (accept : Bits k → Bool) (z : Bits k) : ℕ :=
  if accept z then 0 else ham (observed f (query a s z) ∘ j) 0

theorem predicate_pullback (h2 : (2 : ZMod p) ≠ 0)
    {τ : B →* Perm U} {g : U → ZMod p} {C : Submodule (ZMod p) (U → ZMod p)}
    {d n : ℕ} (hC : Invariant (pull _ τ) C) (hmin : Minimum C d) (hg : g ∈ C)
    (χ : B →* ZMod p) (hχ : Compatible (profile (pull _ τ) g n) χ)
    (hk : k ≤ n) (j : U → Ω) (f : Ω → ZMod p)
    (a : Fin k → B) (s : Fin k → Perm Ω) (accept : Bits k → Bool) (δ : ℕ)
    (hδ : ∀ i, ham (s i ∘ j) (j ∘ τ ((a i)⁻¹)) ≤ δ) :
    (if accept (readBit χ ∘ a) then 0 else d) ≤
      (∑ z, charge j f a s accept z) + 2 ^ k * (ham (f ∘ j) g + δ) := by
  let z := readBit χ ∘ a
  let q := query a s z
  have hl : q.length = k := by simp [q, query]
  change (if accept z then 0 else d) ≤ _
  split
  · exact Nat.zero_le _
  next hr =>
    have hc : ham (observed f q ∘ j) 0 ≤ ∑ v, charge j f a s accept v := by
      have h := single_le_sum (f := charge j f a s accept) (fun _ _ => Nat.zero_le _) (mem_univ z)
      simpa only [charge,if_neg hr,q] using h
    have hm := pullback_bound j f g τ q δ (fun t ht => by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      exact hδ i)
    rw [hl] at hm
    have ht := ham_triangle (mask (pull _ τ) (pattern q) g) (observed f q ∘ j) 0
    rw [ham_symm (mask (pull _ τ) (pattern q) g) (observed f q ∘ j)] at ht
    by_contra! h
    have hz : profile (pull _ τ) g n (pattern q) :=
      ⟨by simpa [pattern,hl] using hk,zero_of_small hC hmin hg (by omega)⟩
    obtain ⟨t,ht,hne⟩ := excluded h2 hχ hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact hne (readBit_sign hχ.1 (a i))

variable {M J E A : Type} [Fintype A] [DecidableEq A] {r : A → ℕ}
  (S : Name M J E → Perm (Atom.Pt r)) (u : Fin k → Test.W M × J)

def shift (i : Fin k) := (word (Atom.orient S) (up (port E (u i).1 (u i).2)))⁻¹

omit [CommGroup B] [Fintype A] [DecidableEq A] in
theorem observed_eq (a : Fin k → B) (f : Atom.Pt r → ZMod p) (z : Bits k) :
    observed f (query a (shift S u) z) =
      observed f (Test.queries S (portsOf E u z)) := by
  apply observed_labels
  simp [query,Test.queries,portsOf,shift,Function.comp_def]

omit [CommGroup B] in
theorem point_loss (useRaw : Test.W (Name M J E) → Bool) (f : A → ZMod p)
    (a : Fin k → B) (accept : Bits k → Bool) (z : Bits k) :
    Test.pointLoss useRaw S f (emit p (.query u accept z)) =
      (cost (Atom.liftColor r f) a (shift S u) accept z : ℝ) / Fintype.card (Atom.Pt r) := by
  by_cases ha : accept z = true
  · simp [emit,ha,Test.pointLoss,Character.cost,Atom.ham,Atom.moved,word]
  · rw [emit,if_neg ha,Test.pointLoss,Character.cost,if_neg ha,observed_eq]
    unfold Atom.failure ham
    congr 1
    apply congrArg (Nat.cast : ℕ → ℝ)
    apply congrArg Finset.card
    ext i
    simp

end LinearTest.BitGame
