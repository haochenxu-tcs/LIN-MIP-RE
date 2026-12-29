import StrictAddress
import PTView

/-!
# A uniform sparse product scan

The group numbering, greedy pairing, test tape decoding and projection
to an arbitrary plane are implemented by bounded loops and finite tables.
-/
noncomputable section
namespace Strict.DeckPT
open Fast (Env Small SameArg inp view view_incl view_ext view_alphabet)
open LinearTest LinearTest.Draw PZK PZK.AddressGroup
attribute [local instance] LinearTest.Time.Encode.finite_box
open scoped Classical BigOperators MatrixGroups
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
set_option Elab.async false

private theorem head_split {N : ℕ} (i : Fin N) :
    ∃ l, List.ofFn (id : Fin N → Fin N) =
      List.ofFn (fun j : Fin i.val => Fin.castLE i.isLt.le j) ++ i :: l := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le i.isLt
  let k := i.val
  have he : N = k+(a+1) := by omega
  suffices ∀ (n k a : ℕ) (h : k < n), n = k+(a+1) →
      ∃ l, List.ofFn (id : Fin n → Fin n) =
        List.ofFn (fun j : Fin k => Fin.castLE h.le j) ++ (⟨k,h⟩ : Fin n) :: l from
    this N k a i.isLt he
  intro n b c h hc
  subst n
  rw [List.ofFn_add,List.ofFn_succ]
  exact ⟨_,rfl⟩

private theorem count_hits {A : Type} (l : List A) (p : A → Bool) :
    (l.map p).count true = l.countP p := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [List.countP_cons,List.count_cons,h,ih]

private def valid (m : ℕ) (i : Candidate m) : Bool := decide ((matrix m i).det = 1)

private def places (m : ℕ) (i : Candidate m) :=
  (List.ofFn (fun j : Fin i.val => valid m (Fin.castLE i.isLt.le j))).count true

private theorem collect_valid (m : ℕ) : (fun a => (collect m a).isSome) = valid m := by
  funext a
  unfold collect valid
  split <;> simp_all

private theorem places_rank (m : ℕ) (i : Candidate m) (g : GroupAt m)
    (h : matrix m i = g.val) : places m i = (rank m g).val := by
  have hg : collect m i = some g := by
    have hc : (matrix m i).det = 1 := by rw [h]; exact g.property
    rw [collect,dif_pos hc]
    exact congrArg some (Subtype.ext h)
  obtain ⟨l,hl⟩ := head_split i
  let b := List.ofFn (fun j : Fin i.val => Fin.castLE i.isLt.le j)
  have hh : elements m = b.filterMap (collect m) ++ g :: l.filterMap (collect m) := by
    rw [elements,hl,List.filterMap_append,List.filterMap_cons,hg]
  have hd := distinct m
  rw [hh,List.nodup_append] at hd
  have hx : g ∉ b.filterMap (collect m) := fun hg => hd.2.2 hg List.mem_cons_self
  change _ = (elements m).idxOf g
  rw [hh,List.idxOf_append,if_neg hx,List.idxOf_cons_self,Nat.zero_add,
    List.length_filterMap_eq_countP,← count_hits,collect_valid]
  unfold b
  rw [List.map_ofFn]
  rfl

private theorem enum_count (m : ℕ) :
    (List.ofFn (valid m)).count true = (elements m).length := by
  rw [elements,List.length_filterMap_eq_countP,← count_hits,collect_valid,List.map_ofFn]
  rfl

private theorem first_hit {n : ℕ} (p : Fin n → Bool) (i : Fin n) (hi : p i = true)
    (h : ∀ j : Fin n, j.val < i.val → p j = false) : (List.ofFn p).idxOf true = i.val := by
  have he : List.ofFn p = (List.ofFn (id : Fin n → Fin n)).map p := by
    rw [List.map_ofFn]; rfl
  obtain ⟨l,hl⟩ := head_split i
  have hn : true ∉ (List.ofFn (fun j : Fin i.val => Fin.castLE i.isLt.le j)).map p := by
    intro hm
    obtain ⟨j,hj,hp⟩ := List.mem_map.mp hm
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hj
    rw [h _ a.isLt] at hp
    contradiction
  rw [he,hl,List.map_append,List.map_cons,hi,List.idxOf_append,if_neg hn,List.idxOf_cons_self,
    Nat.zero_add,List.length_map,List.length_ofFn]

variable {e : Env} {m : e.X → ℕ}
private structure Width (e : Env) (m : e.X → ℕ) : Prop where
  power : PT e (fun x => 2^(m x) : e.X → ℕ)
  bound : Small e (fun x => 2^(m x))

private theorem Width.up (h : Width e m) (n : e.X → ℕ) :
    Width (idx e n) (fun y => m y.1) := ⟨h.power.up n,h.bound.up n⟩

private def Cell (e : Env) (m : e.X → ℕ) (a : ∀ x, Residue (m x)) :=
  PT e (fun x => (a x).val)
private def Grid (e : Env) (m : e.X → ℕ) (A : ∀ x, Mat (Residue (m x))) :=
  ∀ i j : Fin 3, Cell e m (fun x => A x i j)

private theorem Cell.add {a b : ∀ x, Residue (m x)} (ha : Cell e m a) (hb : Cell e m b)
    (h : Width e m) : Cell e m (fun x => a x + b x) :=
  ((PT.add ha hb).mod h.power).congr fun _ => (ZMod.val_add _ _).symm

private theorem Cell.mul {a b : ∀ x, Residue (m x)} (ha : Cell e m a) (hb : Cell e m b)
    (h : Width e m) : Cell e m (fun x => a x * b x) :=
  ((PT.mul ha hb).mod h.power).congr fun _ => (ZMod.val_mul _ _).symm

private theorem Cell.neg {a : ∀ x, Residue (m x)} (ha : Cell e m a) (h : Width e m) :
    Cell e m (fun x => -a x) := by
  apply ((PT.sub h.power ha).mod h.power).congr
  intro x
  by_cases hx : a x = 0
  · simp [hx]
  letI : NeZero (a x) := ⟨hx⟩
  rw [← ZMod.val_neg_of_ne_zero, Nat.mod_eq_of_lt (ZMod.val_lt _)]

private theorem Cell.sub {a b : ∀ x, Residue (m x)} (ha : Cell e m a) (hb : Cell e m b)
    (h : Width e m) : Cell e m (fun x => a x - b x) := by
  simp only [sub_eq_add_neg]
  exact ha.add (hb.neg h) h

private theorem Cell.int (h : Width e m) (a : ℤ) : Cell e m (fun _ => a) := by
  cases a with
  | ofNat n =>
    apply ((PT.const n).mod h.power).congr
    intro x
    simp [ZMod.val_natCast]
  | negSucc n =>
    have hp : Cell e m (fun _ => (n+1 : ℕ)) :=
      ((PT.const (n+1)).mod h.power).congr fun _ => (ZMod.val_natCast _ _).symm
    convert hp.neg h using 1
    funext x
    simp [Int.cast_negSucc]

private theorem Grid.up {A : ∀ x, Mat (Residue (m x))} (a : Grid e m A) (n : e.X → ℕ) :
    Grid (idx e n) (fun y => m y.1) (fun y => A y.1) := fun i j => PT.up (a i j) n

private theorem Grid.mul {A B : ∀ x, Mat (Residue (m x))} (a : Grid e m A) (b : Grid e m B)
    (h : Width e m) : Grid e m (fun x => A x * B x) := by
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_three]
  exact (((a i 0).mul (b 0 j) h).add ((a i 1).mul (b 1 j) h) h).add ((a i 2).mul (b 2 j) h) h

private theorem Grid.equal {A B : ∀ x, Mat (Residue (m x))} (a : Grid e m A) (b : Grid e m B) :
    PT e (fun x => decide (A x = B x)) := by
  let v := fun x (i j : Fin 3) => decide ((A x i j).val = (B x i j).val)
  have hv : PT e v := PT.tuple fun i => PT.tuple fun j => PT.eq (a i j) (b i j)
  apply (hv.table (fun w => decide (∀ i j, w i j = true))).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,v]
  constructor
  · exact fun h => Matrix.ext fun i j => ZMod.val_injective _ (h i j)
  · intro h i j
    rw [h]

private theorem Grid.det {A : ∀ x, Mat (Residue (m x))} (a : Grid e m A) (h : Width e m) :
    Cell e m (fun x => (A x).det) := by
  simp only [Matrix.det_fin_three]
  have p (b c d : Fin 3) := ((a 0 b).mul (a 1 c) h).mul (a 2 d) h
  exact (((((p 0 1 2).sub (p 0 2 1) h).sub (p 1 0 2) h).add
    (p 1 2 0) h).add (p 2 0 1) h).sub (p 2 1 0) h

private theorem grid_matrix (h : Width e m) {i : ∀ x, Candidate (m x)}
    (hi : PT e (fun x => (i x).val)) : Grid e m (fun x => matrix (m x) (i x)) := by
  intro u v
  apply ((hi.div (h.power.pow (.const (v.val + 3*u.val)) (.const _))).mod h.power).congr
  intro x
  exact (matrix_entry _ _ _ _).symm

private theorem valid_pt (h : Width e m) {i : ∀ x, Candidate (m x)}
    (hi : PT e (fun x => (i x).val)) : PT e (fun x => valid (m x) (i x)) := by
  apply (PT.eq ((grid_matrix h hi).det h) ((PT.const 1).mod h.power)).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [valid,decide_eq_true_eq,decide_eq_true_eq,← ZMod.val_one_eq_one_mod]
  exact (ZMod.val_injective _).eq_iff

private theorem places_pt (h : Width e m) {i : ∀ x, Candidate (m x)}
    (hi : PT e (fun x => (i x).val)) : PT e (fun x => places (m x) (i x)) := by
  unfold places
  apply PT.countTrue
  refine PT.tabulate _ hi ((h.bound.pow 9).below fun x => (i x).isLt.le) ?_
  let n := fun x => (i x).val
  exact valid_pt (h.up n) (i:=fun y => Fin.castLE (i y.1).isLt.le y.2) (PT.index e n)

private theorem enum_length_pt (h : Width e m) :
    PT e (fun x => (elements (m x)).length) ∧ Small e (fun x => (elements (m x)).length) := by
  let n := fun x => (2^(m x))^9
  have hn : PT e n := h.power.pow (.const 9) (.const _)
  have hq : Small e n := h.bound.pow _
  constructor
  · apply (PT.countTrue (PT.tabulate n (f:=fun x => valid (m x)) hn hq
      (valid_pt (h.up n) (i:=fun y => y.2) (PT.index _ _)))).congr
    exact fun _ => enum_count _
  · apply hq.below
    intro x
    simpa only [List.length_ofFn] using
      (List.length_filterMap_le (collect (m x)) (List.ofFn (id : Candidate (m x) → _)))

private def hitsAt (m : ℕ) (a : ℕ) (i : Candidate m) :=
  valid m i && decide (places m i = a)

private theorem found (m : ℕ) (g : GroupAt m) :
    (List.ofFn (hitsAt m (rank m g).val)).idxOf true = (number m g.val).val := by
  apply first_hit
  · simp [hitsAt,valid,matrix_number,g.property,places_rank _ _ _ (matrix_number m g.val)]
  · intro j hj
    by_cases h : valid m j = true
    · let a : GroupAt m := ⟨matrix m j, of_decide_eq_true h⟩
      have hne : places m j ≠ (rank m g).val := by
        intro he
        rw [places_rank m j a rfl] at he
        have ha := (rank m).injective (Fin.ext he)
        have hj' : number m g.val = j := by rw [← ha]; exact number_matrix m j
        exact Nat.lt_irrefl _ (hj' ▸ hj)
      simp [hitsAt,hne]
    · simp [hitsAt,h]

private theorem grid_of_rank (h : Width e m) {g : ∀ x, GroupAt (m x)}
    (hr : PT e (fun x => (rank (m x) (g x)).val)) : Grid e m (fun x => (g x).val) := by
  let n := fun x => (2^(m x))^9
  have hn : PT e n := h.power.pow (.const 9) (.const _)
  have hq : Small e n := h.bound.pow _
  have hcode : PT e (fun x => (number (m x) (g x).val).val) := by
    refine (PT.findBool (PT.tabulate n
      (f:=fun x => hitsAt (m x) (rank (m x) (g x)).val) hn hq ?_)).congr (fun x => found _ _)
    have ha := valid_pt (h.up n) (i:=fun y => y.2) (PT.index _ _)
    have hb := places_pt (h.up n) (i:=fun y => y.2) (PT.index _ _)
    exact (ha.pair (hb.eq (hr.up n))).table fun p => p.1 && p.2
  have hg := grid_matrix h (i:=fun x => number (m x) (g x).val) hcode
  simp only [matrix_number] at hg
  exact hg

section Order
open PZK.SparseMatch
variable {M N : ℕ} (h : Fin N → GroupAt M)

private abbrev rhs (i : Fin N) := factor (elements M) h i

private theorem history_iff (i : Fin N) (a : GroupAt M × GroupAt M) :
    a ∈ history (elements M) h i.val ↔
      ∃ j : Fin i.val, a = (rhs h (Fin.castLE i.isLt.le j),
        h (Fin.castLE i.isLt.le j) * rhs h (Fin.castLE i.isLt.le j)) := by
  constructor
  · suffices ∀ k, k ≤ N → a ∈ history (elements M) h k →
        ∃ j : Fin N, j.val < k ∧ a = (rhs h j,h j * rhs h j) by
      intro ha
      obtain ⟨j,hj,e⟩ := this i.val i.isLt.le ha
      exact ⟨⟨j.val,hj⟩,e⟩
    intro k
    induction k with
    | zero => simp [history]
    | succ n ih =>
      intro hn ha
      rw [history_step _ _ (⟨n,hn⟩ : Fin N),List.mem_cons] at ha
      rcases ha with e | ha
      · exact ⟨⟨n,hn⟩,Nat.lt_succ_self _,e⟩
      · obtain ⟨j,hj,e⟩ := ih (by omega) ha
        exact ⟨j, by omega,e⟩
  · rintro ⟨j,rfl⟩
    exact history_mem _ _ _ j.isLt

private def clashes (i : Fin N) (g : GroupAt M) (j : Fin i.val) : Bool :=
  let a := Fin.castLE i.isLt.le j
  decide ((rhs h a).val = g.val) || decide ((h a * rhs h a).val = (h i*g).val)

private theorem conflict (i : Fin N) (g : GroupAt M) :
    true ∈ List.ofFn (clashes h i g) ↔
      g ∈ forbidden (h i) (history (elements M) h i.val) := by
  simp only [List.mem_ofFn,clashes,Bool.or_eq_true,decide_eq_true_eq,
    forbidden,List.mem_append,List.mem_map]
  constructor
  · rintro ⟨j,hj|hj⟩
    · exact Or.inl ⟨_,(history_iff _ _ _).mpr ⟨j,rfl⟩,Subtype.ext hj⟩
    · refine Or.inr ⟨_,(history_iff _ _ _).mpr ⟨j,rfl⟩,?_⟩
      exact inv_mul_eq_iff_eq_mul.mpr (Subtype.ext hj)
  · rintro (⟨z,hz,hg⟩ | ⟨z,hz,hg⟩)
    · obtain ⟨j,rfl⟩ := (history_iff _ _ _).mp hz
      exact ⟨j,Or.inl (congrArg Subtype.val hg)⟩
    · obtain ⟨j,rfl⟩ := (history_iff _ _ _).mp hz
      exact ⟨j,Or.inr (congrArg Subtype.val (inv_mul_eq_iff_eq_mul.mp hg))⟩

private def clearSlot (i : Fin N) (j : Fin (elements M).length) : Bool :=
  decide ((List.ofFn (clashes h i ((rank M).symm j))).count true = 0)

private theorem clear_iff (i : Fin N) (j : Fin (elements M).length) :
    clearSlot h i j = true ↔ (rank M).symm j ∉
        forbidden (h i) (history (elements M) h i.val) := by
  rw [clearSlot,decide_eq_true_eq,List.count_eq_zero,conflict]

private theorem greedy (i : Fin N) (large : 2*i.val < Fintype.card (GroupAt M)) :
    (List.ofFn (clearSlot h i)).idxOf true = (rank M (rhs h i)).val := by
  let bad := forbidden (h i) (history (elements M) h i.val)
  have huge := (forbidden_length (elements M) h i).trans_lt large
  have spec := first_spec (elements M) (complete M) bad huge
  obtain ⟨ha,l,r,he,hb⟩ := spec
  change elements M = l ++ rhs h i :: r at he
  apply first_hit
  · rw [clear_iff,Equiv.symm_apply_apply]
    exact ha
  intro j hj
  have hh := distinct M
  rw [he,List.nodup_append] at hh
  have hn : rhs h i ∉ l := fun hg => hh.2.2 hg List.mem_cons_self
  change j.val < (elements M).idxOf (rhs h i) at hj
  have hed : (elements M).idxOf (rhs h i) = l.length := by
    rw [he,List.idxOf_append,if_neg hn,List.idxOf_cons_self,Nat.zero_add]
  rw [hed] at hj
  have hmem : (rank M).symm j ∈ l := by
    suffices ∀ k (hk : k < (elements M).length), k < l.length → (elements M)[k] ∈ l from
      this j.val j.isLt hj
    intro k hk hk'
    simp only [he,List.getElem_append_left hk']
    exact List.getElem_mem _
  apply Bool.eq_false_iff.mpr
  exact fun hk => (clear_iff h i j).mp hk (hb _ hmem)
end Order

section Greedy
variable (m n : PZK.Word → ℕ)
    (a : ∀ u, Fin (n u) → GroupAt (m u))
    (hw : ∀ d : Env, Width d (fun x => m (d.word x)))
    (hn : ∀ d : Env, PT d (fun x => n (d.word x)) ∧ Small d (fun x => n (d.word x)))
    (ha : ∀ (d : Env) (i : ∀ x, Fin (n (d.word x))), PT d (fun x => (i x).val) →
      Grid d (fun x => m (d.word x)) (fun x => (a (d.word x) (i x)).val))
    (hc : ∀ u (i : Fin (n u)), 2*i.val < Fintype.card (GroupAt (m u)))

private def memory (u : PZK.Word) (i : Fin (n u)) (p : Fin 3 × Fin 3) :=
  ((rhs (a u) i).val p.1 p.2).val

include hw hn ha hc in
private theorem table_mem (e : Env) : PT e
    (fun x => List.ofFn (memory m n a (e.word x))) := by
  let N := fun x => n (e.word x)
  let v := fun x => memory m n a (e.word x)
  let d := past e N v
  let i : ∀ x : d.X, Fin (n (d.word x)) := fun x => x.2
  let I := fun x : d.X => (i x).val
  let L := fun x : d.X => (elements (m (d.word x))).length
  let b := idx d L
  let f := idx b (fun x => I x.1)
  let g : ∀ y : b.X, GroupAt (m (b.word y)) := fun y => (rank _).symm y.2
  let j : ∀ z : f.X, Fin (n (f.word z)) := fun z => Fin.castLE (i z.1.1).isLt.le z.2
  have hI : PT d I := .arg (.inl (Or.inr SameArg.rfl))
  have hB : Small d I := (hn d).2.below (fun x => (i x).isLt.le)
  have hm : PT d (fun x => List.ofFn (fun j : Fin (I x) =>
      v x.1 (Fin.castLE (i x).isLt.le j))) := .arg (Or.inr SameArg.rfl)
  have hL := enum_length_pt (hw d)
  have hg : Grid b (fun y => m (b.word y)) (fun y => (g y).val) := by
    apply grid_of_rank (hw b) (g:=g)
    exact (PT.index d L).congr fun y => by simp [g]
  have hj : PT f (fun z => (j z).val) := PT.index b _
  have hprev : PT f (fun z => memory m n a (f.word z) (j z)) := by
    let step := fun x : b.X => I x.1
    have ht := (hm.up L).up step
    exact PT.ofFn ht (i:=fun z => z.2) hj
  have hf : Grid f (fun z => m (f.word z)) (fun z => (rhs (a (f.word z)) (j z)).val) :=
    fun u v => PT.get hprev (u,v)
  have he : PT f (fun z => clashes (a (f.word z)) (i z.1.1) (g z.1) z.2) := by
    have hq := hg.up (fun x : b.X => I x.1)
    have hl := (ha f j hj).mul hf (hw f)
    have hr := (((ha d i hI).up L).up (fun x : b.X => I x.1)).mul hq (hw f)
    exact ((hf.equal hq).pair (hl.equal hr)).table fun p => p.1 || p.2
  have hok : PT b (fun y => clearSlot (a (b.word y)) (i y.1) y.2) := by
    have hs := PT.tabulate (fun y : b.X => I y.1)
      (f:=fun y => clashes (a (b.word y)) (i y.1) (g y))
      (hI.up L) (hB.up L) he
    exact hs.countTrue.eq (.const 0)
  have hgood := PT.tabulate L (f:=fun x => clearSlot (a (d.word x)) (i x))
    hL.1 hL.2 hok
  have hrank : PT d (fun x => (rank _ (rhs (a (d.word x)) (i x))).val) :=
    hgood.findBool.congr fun x => greedy _ _ (hc _ _)
  have hnew := grid_of_rank (hw d) (g:=fun x => rhs (a (d.word x)) (i x)) hrank
  refine PT.prefix N (v:=v) (hn e).1 (hn e).2 ?_
    (PT.tuple fun p => hnew p.1 p.2)
  obtain ⟨c,r,hr⟩ := (hw e).bound
  refine ⟨c,r,fun x t p => ?_⟩
  exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((ZMod.val_lt _).le.trans (hr x))

include hw hn ha hc in
private theorem factor_pt (e : Env) (i : ∀ x, Fin (n (e.word x))) (hi : PT e (fun x => (i x).val)) :
    Grid e (fun x => m (e.word x)) (fun x => (rhs (a (e.word x)) (i x)).val) :=
  fun u v => PT.get (PT.ofFn (table_mem m n a hw hn ha hc e) (i:=i) hi) (u,v)
end Greedy

section Slots
open SparseOp.Deck
variable (B J : Type) [Fintype B] [Fintype J]

private abbrev Code := Option (B ⊕ (B ⊕ J))

private def upper : B ⊕ J ≃ Fin (Fintype.card B + Fintype.card J) :=
  (Equiv.sumCongr (Fintype.equivFin B) (Fintype.equivFin J)).trans finSumFinEquiv

private def label : B ⊕ B ⊕ J ≃ Fin (Fintype.card B + (Fintype.card B + Fintype.card J)) :=
  (Equiv.sumCongr (Fintype.equivFin B) (upper B J)).trans finSumFinEquiv

private def enc : Code B J → ℕ
  | none => 0
  | some b => (label B J b).val + 1

private theorem enc_injective : Function.Injective (enc B J) := by
  rintro (_|a) (_|b) <;> simp [enc, Fin.val_inj]

private def tag {m d : ℕ} : Option (Slot (GroupAt m) B J d) → Code B J
  | none => none
  | some (.inl (a,_)) => some (.inl a)
  | some (.inr (k,_)) => some (.inr k)

private def which (m d i : ℕ) : Option (Slot (GroupAt m) B J d) :=
  if h : i < slotCount B J m d then some ((order B J m d).symm ⟨i,h⟩) else none

private def low (B : Type) [Fintype B] (m : ℕ) := Fintype.card B * (elements m).length

private def calcTag (m d i : ℕ) :=
  if i < slotCount B J m d then
    if i < low B m then i / (elements m).length + 1
    else Fintype.card B + (i-low B m) / 2^d + 1
  else 0

private def letter (m i : ℕ) : GroupAt m :=
  (rank m).symm ⟨i % (elements m).length, Nat.mod_lt _
     (by rw [AddressGroup.length]; exact Fintype.card_pos)⟩

private def slotPos (m d i : ℕ) : Fin (2^d) :=
  ⟨(i - low B m) % 2^d, Nat.mod_lt _ (by positivity)⟩

private def expand (m d i : ℕ) : Code B J → Option (Slot (GroupAt m) B J d)
  | none => none
  | some (.inl a) => some (.inl (a,letter m i))
  | some (.inr b) => some (.inr (b,slotPos B m d i))

private theorem slot_spec (m d i : ℕ) :
    calcTag B J m d i = enc B J (tag B J (which B J m d i)) ∧
    expand B J m d i (tag B J (which B J m d i)) = which B J m d i := by
  by_cases h : i < slotCount B J m d
  · have hx : ∃ s, (order B J m d s).val = i :=
      ⟨(order B J m d).symm ⟨i,h⟩,by rw [Equiv.apply_symm_apply]⟩
    obtain ⟨s,rfl⟩ := hx
    have hs : which B J m d (order B J m d s).val = some s := by
      rw [which,dif_pos (Fin.isLt _)]
      exact congrArg some ((order B J m d).symm_apply_apply s)
    rw [hs,calcTag,if_pos h]
    rcases s with ⟨a,g⟩|⟨b,j⟩
    · let u := Fintype.equivFin B a
      let v := rank m g
      have he : (order B J m d (.inl (a,g))).val =
          v.val + (elements m).length * u.val := by
        simp only [order,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,
          finSumFinEquiv_apply_left]; rfl
      have hl : v.val + (elements m).length * u.val < low B m := (finProdFinEquiv (u,v)).isLt
      rw [he,if_pos hl,Nat.add_mul_div_left _ _ (by have := v.isLt; omega),
        Nat.div_eq_of_lt v.isLt,Nat.zero_add]
      constructor
      · change u.val + 1 = (finSumFinEquiv (.inl u) :
            Fin (Fintype.card B + (Fintype.card B + Fintype.card J))).val + 1
        rw [finSumFinEquiv_apply_left]
        rfl
      · have hg : letter m (v.val + (elements m).length * u.val) = g := by
          unfold letter
          simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v.isLt]
          exact (rank m).symm_apply_apply g
        simp only [tag,expand,hg]
    · let u := upper B J b
      have he : (order B J m d (.inr (b,j))).val =
          low B m + (j.val + 2^d * u.val) := by
        simp only [order,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,
          finSumFinEquiv_apply_right]; rfl
      rw [he,if_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt j.isLt,Nat.zero_add]
      constructor
      · change _ = (finSumFinEquiv (.inr u) :
            Fin (Fintype.card B + (Fintype.card B + Fintype.card J))).val + 1
        rw [finSumFinEquiv_apply_right]
        rfl
      · have hj : slotPos B m d (low B m + (j.val + 2^d * u.val)) = j := by
          apply Fin.ext
          simp only [slotPos,Nat.add_sub_cancel_left,Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt j.isLt]
        simp only [tag,expand,hj]
  · simp only [which,dif_neg h,calcTag,if_neg h,tag,enc,expand, and_self]
end Slots

private theorem finite_pt {I : Type} [Finite I] [Strict.Code I] [Nonempty I]
    (f : I → ℕ) (hf : Function.Injective f) (q : e.X → I)
    (h : PT e (fun x => f (q x))) : PT e q := by
  let a (i j : I) := decide (f i = f j)
  have ha : Function.Injective a := by
    intro i j he
    exact hf (of_decide_eq_true ((congrFun he j).trans (decide_eq_true rfl)))
  have hv : PT e (fun x => a (q x)) := PT.tuple fun i => h.eq (.const (f i))
  exact (hv.table (Function.invFun a)).congr fun x => Function.leftInverse_invFun ha _

private theorem which_pt (B J : Type) [Fintype B] [Fintype J]
    (h : Width e m) {d r : e.X → ℕ} (hd : PT e (fun x => 2^(d x) : e.X → ℕ))
    (hr : PT e r) : PT e (fun x => tag B J (which B J (m x) (d x) (r x))) := by
  have hc := (enum_length_pt h).1
  let a := Fintype.card B
  let b := Fintype.card J
  have hu := (PT.const a).mul hc
  have hw := hu.add ((PT.const (a+b)).mul hd)
  apply finite_pt (enc B J) (enc_injective B J)
  refine ((hr.lt hw).select ((hr.lt hu).select
    ((hr.div hc).add (.const 1)) (((PT.const a).add ((hr.sub hu).div hd)).add (.const 1)))
      (.const 0)).congr ?_
  intro x
  simp only [decide_eq_true_eq]
  exact (slot_spec B J (m x) (d x) (r x)).1

private theorem letter_pt (h : Width e m) {r : e.X → ℕ} (hr : PT e r) :
    Grid e m (fun x => (letter (m x) (r x)).val) := by
  apply grid_of_rank h (g:=fun x => letter (m x) (r x))
  exact (hr.mod (enum_length_pt h).1).congr fun x => by simp [letter]

private theorem slot_pt (B : Type) [Fintype B] (h : Width e m) {d r : e.X → ℕ}
    (hd : PT e (fun x => 2^(d x) : e.X → ℕ)) (hr : PT e r) :
    PT e (fun x => (slotPos B (m x) (d x) (r x)).val) :=
  (hr.sub ((PT.const (Fintype.card B)).mul (enum_length_pt h).1)).mod hd

private theorem dispatch {I A : Type} [Finite I] [Finite A] [Strict.Code I] [Strict.Code A]
    {q : e.X → I} {v : e.X → I → A} (hq : PT e q)
    (hv : ∀ i, PT e (fun x => v x i)) : PT e (fun x => v x (q x)) :=
  (hq.pair (PT.tuple hv)).table fun u => u.2 u.1

section Project
open LinearTest.Parity PZK.Input PZK.Input.Index PZK.Input.Index.Multiply
open PZK.Input.Transducer PZK.SparseOp
local instance : Fintype template.Token := template.finite_token

private abbrev modulusAt (w : Instance) := Address.level w.m + 1

private theorem inputWidth (e : Env) (c : Nat.Partrec.Code) :
    Width e (fun x => modulusAt (inp e c x)) := ⟨PT.modulus e c,Small.modulus e c⟩

private theorem paired (e : Env) (c : Nat.Partrec.Code) (j : ListKey)
    (i : ∀ x, Fin (Address.count (inp e c x).m)) (hi : PT e (fun x => (i x).val)) :
    Grid e (fun x => modulusAt (inp e c x)) (fun x => (factors (inp e c x) j (i x)).val) := by
  let w := instanceOfCode c
  exact factor_pt (fun u => modulusAt (w u)) (fun u => Address.count (w u).m)
    (fun u => addresses (w u) j) (fun d => inputWidth d c)
    (fun d => ⟨PT.count d c,Small.count d c⟩)
    (fun d l hl => PT.address d c j (i:=l) hl)
    (fun u k => by
      change 2 * k.val < Fintype.card (GroupAt (Address.level (w u).m + 1))
      rw [AddressGroup.card_E]
      have h : k.val < Address.count (w u).m := k.isLt
      omega) e i hi

private theorem grid_gen (e : Env) (c : Nat.Partrec.Code) (b : Generator) :
    Grid e (fun x => modulusAt (inp e c x)) (fun x => (gen (inp e c x) b).val) :=
  fun i j => Cell.int (inputWidth e c) (b.val.val i j)

private theorem projected {k : e.X → ℕ} (hk : PT e k)
    {A : ∀ x, Mat (Residue (m x))} (hA : Grid e m A) :
    PT e (fun x => Time.plane (A x) (k x)) :=
  PT.tuple fun i => PT.tuple fun j => PT.testBit (hA i j) hk

private abbrev Alphabet (H : Type) := Hon.Aux 8 Dummy.J H

private theorem raw (e : Env) (c : Nat.Partrec.Code) (H : Type) [Fintype H] (n L : ℕ)
    {k : e.X → ℕ} (hk : PT e k) (a b : ∀ x, Index.Group (inp e c x))
    (ha : Grid e (fun x => modulusAt (inp e c x)) (fun x => (a x).val))
    (hb : Grid e (fun x => modulusAt (inp e c x)) (fun x => (b x).val)) :
    PT e (fun x => Time.Runtime.pack n L (Time.Encode.translate (view (inp e c x) (k x))
      (.raw (Test.mulWord (IndexedTape.ext Key (Alphabet H)) (a x) (b x))))) := by
  have h₁ := projected hk ha
  have h₂ := projected hk hb
  have h₃ := projected hk (ha.mul hb (inputWidth e c))
  exact (h₁.pair (h₂.pair h₃)).table fun p => Time.Runtime.pack n L
    (Test.raw (I:=Block.Symbols (Alphabet H))
      [(.inr p.1,true),(.inr p.2.1,true),(.inr p.2.2,false)])

private def output (H : Type) (n L : ℕ) (w : Instance) (k r : ℕ) (b : Code Generator ListKey) :=
  let s := expand Generator ListKey (modulusAt w) (depth w) r b
  Time.Runtime.pack n L (Time.Encode.translate (view w k)
    (.raw (s.elim [] (Deck.entry (IndexedTape.ext Key (Alphabet H)) (gen w)
      (fun a => Dummy.incl w (Hon.extName a)) (addresses w) (factors w)))))

private theorem output_pt (e : Env) (c : Nat.Partrec.Code) (H : Type) [Fintype H] (n L : ℕ)
    {k r : e.X → ℕ} (hk : PT e k) (hr : PT e r) (b : Code Generator ListKey) :
    PT e (fun x => output H n L (inp e c x) (k x) (r x) b) := by
  let w := inp e c
  rcases b with _ | (g|g|j)
  · exact .const (Time.Runtime.pack n L (Test.raw (I:=Block.Symbols (Alphabet H)) []))
  · exact raw e c H n L hk (fun x => gen (w x) g) (fun x => letter (modulusAt (w x)) (r x))
      (grid_gen e c g) (letter_pt (inputWidth e c) hr)
  · exact (projected hk (grid_gen e c g)).table fun p =>
      Time.Runtime.pack n L (Test.raw (I:=Block.Symbols (Alphabet H))
        [(.inl (Hon.extName g),true),(.inr p,false)])
  · let i := fun x => slotPos Generator (modulusAt (w x)) (depth (w x)) (r x)
    have hi : PT e (fun x => (i x).val) :=
      slot_pt Generator (inputWidth e c) (d:=fun x => depth (w x)) (PT.count e c) hr
    exact raw e c H n L hk (fun x => addresses (w x) j (i x))
      (fun x => factors (w x) j (i x)) (PT.address e c j (i:=i) hi) (paired e c j i hi)

/-- One bounded term for any projected column of the entire multiplication
sampler. The tape is little-endian. Unused slots give the empty word. -/
theorem deck (e : Env) (c : Nat.Partrec.Code) (H : Type) [Fintype H] (n L : ℕ)
    {k : e.X → ℕ} {z : ∀ x, Bits (Deck.extra Generator ListKey + depth (inp e c x))}
    (hk : PT e k) (hz : PT e (fun x => List.ofFn (z x))) :
    PT e (fun x => Time.Runtime.pack n L (Time.Encode.translate (view (inp e c x) (k x))
      (Dummy.deck (H:=H) (inp e c x) (z x)))) := by
  let w := inp e c
  let r := fun x => (TestResample.index _ (z x)).val
  have hr : PT e r := hz.binary
  let d := fun x => depth (w x)
  have ht := which_pt Generator ListKey (inputWidth e c) (d:=d) (PT.count e c) hr
  letI : Finite (Time.Encode.Box (Block.Symbols (Alphabet H)) n L) :=
    Time.Encode.finite_box _ _ _
  apply (dispatch (v:=fun x => output H n L (w x) (k x) (r x)) ht
    (output_pt e c H n L hk hr)).congr
  intro x
  unfold output
  rw [(slot_spec Generator ListKey (modulusAt (w x)) (d x) (r x)).2]
  exact congrArg (fun t => Time.Runtime.pack n L (Time.Encode.translate (view (w x) (k x)) t))
    (AddressGroup.slotRead_tape Generator ListKey (modulusAt (w x)) (d x)
      (card_E (w x).m) (Deck.entry (IndexedTape.ext Key (Alphabet H)) (gen (w x))
        (fun a => Dummy.incl (w x) (Hon.extName a)) (addresses (w x)) (factors (w x))) (z x))

end Project
end Strict.DeckPT
