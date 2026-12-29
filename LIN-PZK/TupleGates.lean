import LinearTest.DiophGate

/-!
# Diophantine predicates with any fixed number of exposed inputs

The finite support and polynomial translation below adapt the corresponding
private lemmas in `LinearTest.DiophGate`. The evaluation and four-square
proofs adapt `LinearTest.PolyGate` to retain the entire tuple of wire values.
Both legacy external wires are set to zero. Every exposed coordinate is a
witness wire with its own four-square check, exactly as for the hidden
Diophantine witnesses. Thus integrality of the wires suffices for soundness,
without requiring positivity of the proposed inputs.
-/

namespace PZK.Tuple
open LinearTest LinearTest.PolyGate
open LinearTest.Registers (Gate Solves Holds)

private lemma finite_use {α β : Type} {f : (α ⊕ β → ℕ) → ℤ}
    (hf : IsPoly f) :
    ∃ s : Finset β, ∀ (v : α → ℕ) (t t' : β → ℕ),
      (∀ i ∈ s, t i = t' i) → f (Sum.elim v t) = f (Sum.elim v t') := by
  classical
  induction hf with
  | proj i =>
    cases i with
    | inl a => exact ⟨∅, fun _ _ _ _ => rfl⟩
    | inr b =>
      refine ⟨{b}, fun _ t t' h => ?_⟩
      exact congrArg (Nat.cast : ℕ → ℤ) (h b (Finset.mem_singleton_self _))
  | const n => exact ⟨∅, fun _ _ _ _ => rfl⟩
  | sub _ _ ih jh | mul _ _ ih jh =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨u,hu⟩ := jh
    refine ⟨s ∪ u, fun v t t' h => ?_⟩
    dsimp only
    rw [hs v t t' (fun i hi => h i (Finset.mem_union_left _ hi)),
      hu v t t' (fun i hi => h i (Finset.mem_union_right _ hi))]

/-- Every integer coefficient can be expressed with the literal constants 0 and 1. -/
private lemma coefficient (k : ℕ) (z : ℤ) :
    ∃ H : Poly k, ∀ E m y, eval H E m y = z := by
  have hn (n : ℕ) : ∃ H : Poly k, ∀ E m y, eval H E m y = (n : ℤ) := by
    induction n with
    | zero => exact ⟨.zero, fun _ _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨H,h⟩ := ih
      exact ⟨.add H .one, fun E m y => by simp [eval, h]⟩
  cases z with
  | ofNat n => exact hn n
  | negSucc n =>
    obtain ⟨H,h⟩ := hn (n+1)
    exact ⟨.neg H, fun E m y => by rw [eval, h]; rfl⟩

/-- Substitution of natural-valued expressions into an integer polynomial. -/
private lemma translate {k : ℕ} {α : Type} {f : (α → ℕ) → ℤ}
    (hf : IsPoly f) (v : ℕ → ℕ → (Fin k → ℕ) → α → ℕ)
    (hv : ∀ i, ∃ H : Poly k, ∀ E m y, eval H E m y = v E m y i) :
    ∃ H : Poly k, ∀ E m y, eval H E m y = f (v E m y) := by
  induction hf with
  | proj i => exact hv i
  | const z => exact coefficient k z
  | sub _ _ ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    exact ⟨.add p (.neg q), fun E m y => by simp only [eval, hp, hq, sub_eq_add_neg]⟩
  | mul _ _ ih jh =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := jh
    exact ⟨.mul p q, fun E m y => by rw [eval, hp, hq]⟩

variable {k : ℕ}

private lemma self_node (p : Poly k) : p ∈ nodes p := by cases p <;> simp [nodes]

private lemma input_mem (H : Poly k) (i : Option (Fin k)) : input i ∈ support H := by
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))

private lemma loc_code (H : Poly k) : loc H .code = code H := by
  simp [loc, support, code]

section Emit
variable {α : Type}

private lemma solves_cons (g : Gate α) (L : List (Gate α)) (x : α → ℚ) :
    Solves (g :: L) x ↔ Holds x g ∧ Solves L x := by
  simp [Solves]

private lemma solves_append (L R : List (Gate α)) (x : α → ℚ) :
    Solves (L ++ R) x ↔ Solves L x ∧ Solves R x := by
  simp [Solves, or_imp, forall_and]

private lemma emit_complete (w : Poly k → α) (x : α → ℚ)
    (E m : ℕ) (y : Fin k → ℕ) (hz : x (w .zero) = 0) (p : Poly k)
    (hx : ∀ q ∈ nodes p, x (w q) = (eval q E m y : ℚ)) :
    Solves (emit w p) x := by
  induction p with
  | add p q ih jh | mul p q ih jh =>
    have hp (s) (hs : s ∈ nodes p) := hx s (by simp [nodes, hs])
    have hq (s) (hs : s ∈ nodes q) := hx s (by simp [nodes, hs])
    rw [emit, solves_cons, solves_append]
    refine ⟨?_, ih hp, jh hq⟩
    simp only [Holds, hp _ (self_node p), hq _ (self_node q), hx _ (self_node _),
      eval, Int.cast_add, Int.cast_mul]
  | neg p ih =>
    have hp (s) (hs : s ∈ nodes p) := hx s (by simp [nodes, hs])
    rw [emit, solves_cons]
    refine ⟨?_, ih hp⟩
    simp [Holds, hp _ (self_node p), hx _ (self_node _), hz, eval]
  | one => simp [emit, Solves, Holds, hx _ (self_node .one), eval]
  | _ => simp [emit, Solves]

private lemma emit_sound (w : Poly k → α) (x : α → ℚ)
    (E m : ℕ) (y : Fin k → ℕ) (hz : x (w .zero) = 0)
    (hE : x (w .code) = E) (hm : x (w .endpoint) = m)
    (hy : ∀ i, x (w (.var i)) = y i) (p : Poly k) (hx : Solves (emit w p) x) :
    x (w p) = (eval p E m y : ℚ) := by
  induction p with
  | add p q ih jh | mul p q ih jh =>
    rw [emit, solves_cons, solves_append] at hx
    obtain ⟨he, hp, hq⟩ := hx
    simp only [Holds, ih hp, jh hq] at he
    simpa only [eval, Int.cast_add, Int.cast_mul] using he.symm
  | neg p ih =>
    rw [emit, solves_cons] at hx
    obtain ⟨he,hp⟩ := hx
    simp only [Holds, ih hp, hz] at he
    rw [eval, Int.cast_neg]
    exact eq_neg_of_add_eq_zero_right he
  | one => simpa [emit, Solves, Holds, eval] using hx
  | _ => simp [eval, hE, hm, hy, hz]

end Emit

private def squareEqs (z : ℚ) (v : Fin 10 → ℚ) : Prop :=
  v 0 * v 0 = v 4 ∧ v 1 * v 1 = v 5 ∧ v 2 * v 2 = v 6 ∧ v 3 * v 3 = v 7 ∧
  v 4 + v 5 = v 8 ∧ v 6 + v 7 = v 9 ∧ v 8 + v 9 = z

private lemma squareGates_iff {α : Type} (x : α → ℚ) (w : α) (u : Fin 10 → α) :
    Solves (squareGates w u) x ↔ squareEqs (x w) (fun i => x (u i)) := by
  simp [squareGates, solves_cons, Holds, squareEqs, show Solves [] x by simp [Solves]]

private lemma squareEqs_int (z : ℤ) :
    (∃ v : Fin 10 → ℤ, squareEqs (z : ℚ) (fun i => (v i : ℚ))) ↔ 0 ≤ z := by
  rw [Reduction.four_squares]
  constructor
  · rintro ⟨v, ha, hb, hc, hd, he, hf, hg⟩
    refine ⟨v 0, v 1, v 2, v 3, ?_⟩
    have h : (v 0 : ℚ)^2 + (v 1 : ℚ)^2 + (v 2 : ℚ)^2 + (v 3 : ℚ)^2 = (z : ℚ) := by
      rw [sq, sq, sq, sq, ha, hb, hc, hd, he, add_assoc, hf, hg]
    exact_mod_cast h
  · rintro ⟨a,b,c,d,rfl⟩
    refine ⟨![a,b,c,d,a*a,b*b,c*c,d*d,a*a+b*b,c*c+d*d], ?_⟩
    simp [squareEqs, sq, add_assoc]

private lemma mem_indices (i : Option (Fin k)) : i ∈ indices k := by
  cases i <;> simp [indices, List.mem_finRange]

private lemma solves_gates (H : Poly k) (x : Wire H → ℚ) :
    Solves (gates H) x ↔ x (loc H .zero) = 0 ∧ x (loc H H) = 0 ∧
      Solves (emit (loc H) H) x ∧ ∀ i, squareEqs (x (loc H (input i)))
        (fun a => x (.inr (i,a))) := by
  simp only [gates, solves_cons, Holds, solves_append]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h i
    rw [← squareGates_iff]
    exact fun g hg => h g (List.mem_flatMap.mpr ⟨i, mem_indices i, hg⟩)
  · intro h g hg
    obtain ⟨i, _, hgi⟩ := List.mem_flatMap.mp hg
    exact (squareGates_iff x _ _).mpr (h i) g hgi

private def fixed (H : Poly k) : List (Gate (Wire H)) :=
  .zero (code H) :: zeroGates H

private theorem fixed_iff (H : Poly k) (x : Wire H → ℚ) :
    Solves (fixed H) x ↔ x (code H) = 0 ∧ x (endpoint H) = 0 ∧ Solves (gates H) x := by
  rw [fixed,zeroGates,solves_cons,solves_cons]
  rfl

/-- Keep all coordinates of the polynomial witness on named wires. -/
private theorem exposed (H : Poly k) (y : Fin k → ℕ) :
    eval H 0 0 y = 0 ↔
    ∃ x : Wire H → ℚ, Solves (fixed H) x ∧ (∀ i, x (loc H (.var i)) = y i) ∧
      ∀ j, ∃ z : ℤ, x j = ↑z := by
  let E : ℕ := 0
  let m : ℕ := 0
  constructor
  · intro hy
    have hp (i : Option (Fin k)) : 0 ≤ eval (input i) E m y := by
      cases i <;> simp [input, eval]
    choose v hv using fun i => (squareEqs_int _).mpr (hp i)
    let z : Wire H → ℤ := Sum.elim (fun q => eval q.val E m y) (fun a => v a.1 a.2)
    let x : Wire H → ℚ := fun j => (z j : ℚ)
    have hloc (q : Poly k) (hq : q ∈ support H) :
        x (loc H q) = (eval q E m y : ℚ) := by
      rw [loc, dif_pos hq]
      rfl
    have hnode (q : Poly k) (hq : q ∈ nodes H) :
        x (loc H q) = (eval q E m y : ℚ) :=
      hloc q (by simp [support, hq])
    have hz : x (loc H .zero) = 0 := by
      rw [hloc .zero (by simp [support]), eval, Int.cast_zero]
    refine ⟨x, (fixed_iff H x).mpr ⟨?_,?_,?_⟩, ?_, fun j => ⟨z j,rfl⟩⟩
    · rw [← loc_code H, hloc .code (by simp [support]), eval, Int.cast_natCast]
      exact Nat.cast_zero
    · rw [endpoint, hloc .endpoint (input_mem H none), eval, Int.cast_natCast]
      exact Nat.cast_zero
    · apply (solves_gates H x).mpr
      refine ⟨hz, ?_, emit_complete _ _ E m y hz H hnode, ?_⟩
      · rw [hnode _ (self_node H)]
        change (eval H 0 0 y : ℚ) = 0
        rw [hy,Int.cast_zero]
      · intro i
        rw [hloc _ (input_mem H i)]
        exact hv i
    · intro i
      rw [hloc (.var i) (input_mem H (some i)),eval,Int.cast_natCast]
  · rintro ⟨x, hx, hy, _⟩
    obtain ⟨hE,hm,hs⟩ := (fixed_iff H x).mp hx
    obtain ⟨hz,hH,he,_⟩ := (solves_gates H x).mp hs
    have hh := emit_sound (loc H) x 0 0 y hz
      (by rw [loc_code, hE, Nat.cast_zero]) (by rw [Nat.cast_zero]; exact hm) hy H he
    rw [hH] at hh
    exact_mod_cast hh.symm

variable {n : ℕ}

/-- All exposed positions and all finite witness coordinates are given
separate indices. The unused, possibly infinite tail is extended by zero. -/
private theorem parametrize (P : (Fin n → ℕ) → Prop) (h : Dioph P) :
    ∃ k : ℕ, ∃ H : PolyGate.Poly k, ∃ v : Fin n → Fin k, Function.Injective v ∧
      (∀ x, P x → ∃ y, eval H 0 0 y = 0 ∧ ∀ i, y (v i) = x i) ∧
      (∀ y, eval H 0 0 y = 0 → P (fun i => y (v i))) := by
  classical
  obtain ⟨β,p,hp⟩ := h
  obtain ⟨s,hs⟩ := finite_use p.isPoly
  let k := Fintype.card (Fin n ⊕ ↥s)
  let e : (Fin n ⊕ ↥s) ≃ Fin k := Fintype.equivFin _
  let v (i : Fin n) := e (.inl i)
  let extend : (Fin k → ℕ) → β → ℕ := fun y b =>
    if hb : b ∈ s then y (e (.inr ⟨b,hb⟩)) else 0
  let a := fun (_ _ : ℕ) (y : Fin k → ℕ) => Sum.elim (fun i => y (v i)) (extend y)
  have ha (t : Fin n ⊕ β) : ∃ H : Poly k, ∀ E m y, eval H E m y = a E m y t := by
    cases t with
    | inl i => exact ⟨.var (v i),fun _ _ _ => rfl⟩
    | inr b =>
      by_cases hb : b ∈ s
      · exact ⟨.var (e (.inr ⟨b,hb⟩)), fun E m y => by simp [eval,a,extend,hb]⟩
      · exact ⟨.zero, fun E m y => by simp [eval,a,extend,hb]⟩
  obtain ⟨H,hH⟩ := translate p.isPoly a ha
  refine ⟨k,H,v,fun i j eq => Sum.inl.inj (e.injective eq),?_,?_⟩
  · intro x hx
    obtain ⟨t,ht⟩ := (hp x).mp hx
    let y : Fin k → ℕ := fun j => Sum.elim x (fun b : ↥s => t b.val) (e.symm j)
    have hv (i : Fin n) : y (v i) = x i := by simp [y,v]
    refine ⟨y, ?_, hv⟩
    rw [hH]
    change p (Sum.elim (fun i => y (v i)) (extend y)) = 0
    rw [funext hv]
    exact (hs x (extend y) t (fun b hb => by simp [extend,hb,y])).trans ht
  · intro y hy
    exact (hp _).mpr ⟨extend y, (hH 0 0 y).symm.trans hy⟩

/-- A fixed list of integer gates with one exposed wire per input coordinate.
In the converse direction neither positivity nor any specific value of
these coordinates is assumed. -/
theorem injective_of_dioph (P : (Fin n → ℕ) → Prop) (h : Dioph P) :
    ∃ (W : Type) (_ : Fintype W) (C : List (Gate W)) (v : Fin n → W), Function.Injective v ∧
      (∀ x, P x → ∃ f : W → ℚ, Solves C f ∧
        (∀ i, f (v i) = (x i : ℚ)) ∧ ∀ j, ∃ z : ℤ, f j = z) ∧
      (∀ f : W → ℚ, Solves C f → (∀ j, ∃ z : ℤ, f j = z) →
        ∃ x, P x ∧ ∀ i, f (v i) = (x i : ℚ)) := by
  obtain ⟨k,H,v,hvInj,hy,hp⟩ := parametrize P h
  refine ⟨Wire H, inferInstance, fixed H, fun i => loc H (.var (v i)), ?_, ?_, ?_⟩
  · intro i j eq
    have hm (t) : Poly.var (v t) ∈ support H := input_mem H (some (v t))
    simp only [loc,dif_pos (hm _),Sum.inl.injEq,Subtype.mk.injEq,Poly.var.injEq] at eq
    exact hvInj eq
  · intro x hx
    obtain ⟨y,he,hv⟩ := hy x hx
    obtain ⟨f,hf,hx',hi⟩ := (exposed H y).mp he
    exact ⟨f,hf,fun i => by rw [hx', hv],hi⟩
  · intro f hf hi
    have hg := ((fixed_iff H f).mp hf).2.2
    choose y hs using fun i => inputs_nat hg hi (some i)
    have hv (i) : f (loc H (.var i)) = (y i : ℚ) := hs i
    exact ⟨fun i => y (v i), hp y ((exposed H y).mpr ⟨f,hf,hv,hi⟩), fun i => hv (v i)⟩

theorem of_dioph (P : (Fin n → ℕ) → Prop) (h : Dioph P) :
    ∃ (W : Type) (_ : Fintype W) (C : List (Gate W)) (v : Fin n → W),
      (∀ x, P x → ∃ f : W → ℚ, Solves C f ∧
        (∀ i, f (v i) = (x i : ℚ)) ∧ ∀ j, ∃ z : ℤ, f j = z) ∧
      (∀ f : W → ℚ, Solves C f → (∀ j, ∃ z : ℤ, f j = z) →
        ∃ x, P x ∧ ∀ i, f (v i) = (x i : ℚ)) := by
  obtain ⟨W,fw,C,v,_,hf,hr⟩ := injective_of_dioph P h
  exact ⟨W,fw,C,v,hf,hr⟩

/-- The same circuit after homogeneous rescaling. All old wires, including
all exposed inputs, share a single nonzero scale. The scale can be taken
arbitrarily small on honest solutions. -/
theorem scaled_of_dioph (P : (Fin n → ℕ) → Prop) (h : Dioph P) :
    ∃ (W : Type) (_ : Fintype W) (C : List (Gate W)) (v : Fin n → W),
      (∀ x, P x → ∀ ε : ℝ, 0 < ε → ∃ r : Registers.Wire W C.length → ℚ,
        Solves (Registers.compile C) r ∧ r .unit = 1 ∧
        0 < r .scale ∧ (r .scale : ℝ) < ε ∧ (∀ j, |r j| ≤ 2) ∧
        (∀ i, r (.old (v i)) = r .scale * (x i : ℚ)) ∧
        ∀ j, ∃ z : ℤ, r (.old j) / r .scale = z) ∧
      (∀ r : Registers.Wire W C.length → ℚ, Solves (Registers.compile C) r →
        r .scale ≠ 0 ∧ ((∀ j, ∃ z : ℤ, r (.old j) / r .scale = z) →
          ∃ x, P x ∧ ∀ i, r (.old (v i)) = r .scale * (x i : ℚ))) := by
  obtain ⟨W,fw,C,v,fwd,rev⟩ := of_dioph P h
  letI : Fintype W := fw
  refine ⟨W,fw,C,v,?_,?_⟩
  · intro x hx ε hε
    obtain ⟨f,hf,hv,hi⟩ := fwd x hx
    obtain ⟨r,hr,hu,hpos,hsmall,hold,_,_,hb⟩ := Registers.bounded_lift hf hε
    refine ⟨r,hr,hu,hpos,hsmall,hb,fun i => by rw [hold,hv],?_⟩
    intro j
    rw [hold, mul_div_cancel_left₀ _ hpos.ne']
    exact hi j
  · intro r hr
    obtain ⟨hne,hs⟩ := Registers.sound hr
    refine ⟨hne,?_⟩
    intro hi
    obtain ⟨x,hx,hv⟩ := rev _ hs hi
    refine ⟨x,hx,fun i => ?_⟩
    rw [← hv, Registers.decode, mul_div_cancel₀ _ hne]

end PZK.Tuple
