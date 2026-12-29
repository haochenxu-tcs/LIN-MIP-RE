import Recovery.MassTemplate

/-!
# Simultaneous correction of the three pair models

Only the base multiplication defects and the disagreement between
the two representatives of each panel move are tested. The quotient
action makes the good pair orbits free. All corrected actions preserve
the given free auxiliary action on the nose.
-/
noncomputable section
namespace LinearTest.PanelRepair.Template
open Atlas ExpanderMass Filter Pruning.PanelEdits
open scoped Classical Topology

variable {p : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q] [Nonempty Q] (D : Template p Q)
    {L Y : ℕ → Type} [∀ n, Group (L n)] [∀ n, Fintype (L n)]
    [∀ n, Fintype (Y n)] [∀ n, MulAction (L n) (Y n × Q)]
    (U : ∀ i n, D.J i → Equiv.Perm (Y n))

def raw (i : Fin 3) (h : D.J i) (n : ℕ) := Table.diagonal (D.quotient i) (U i n) h

def Common : Prop := ∀ t h, near
  (D.raw U (exchange t).1 (D.right t h)) (D.raw U t.1 (D.left t h))

abbrev Letter := Σ t, D.D (D.kind t)

def read (n : ℕ) (k : D.Letter) : Equiv.Perm (Y n × Q) :=
  D.raw U k.1.1 (D.translation k.1 k.2) n

structure Tracks (P : ∀ n, Atlas p (L n) (Y n × Q)) : Prop where
  size : ∀ n i, Fintype.card ((P n).j i).U = Fintype.card (D.U i)
  reversal : ∀ n, (P n).rev = exchange
  glue : ∀ u, Tendsto (fun n => density {x | (P n).glue u x ≠ x}) atTop (𝓝 0)
  moves : ∀ k : D.Letter, ∃ R : ∀ n, Equiv.Perm (Y n × Q),
    (∀ n x, ∃ d, (P n).move k.1 d x = R n x) ∧ near R (fun n => D.read U n k)

section Gluing
variable (R : ∀ i n, Free (L n × D.J i) (Y n × Q))
    (ha : ∀ i n a x, (R i n).act (a,1) x = a • x)
    (he : ∀ i h, near (fun n => (R i n).perm (1,h)) (D.raw U i h))

include ha he in
omit [Nonempty Q] in
theorem align (hm : D.Common U) (t : Tag) :
    ∃ e : ∀ n, Equiv.Perm (Y n × Q),
      (∀ n (a : L n) x, e n (a • x) = a • e n x) ∧
      (∀ n h x, e n ((R t.1 n).act (1,D.left t h) x) =
        (R (exchange t).1 n).act (1,D.right t h) (e n x)) ∧
      Tendsto (fun n => density {x | e n x ≠ x}) atTop (𝓝 0) := by
  let P := fun n => (R t.1 n).panel (D.left t) (D.injL t)
  let S := fun n => (R (exchange t).1 n).panel (D.right t) (D.injR t)
  have hP (n : ℕ) (a : L n) (x : Y n × Q) : (P n).act (a,1) x = a • x := by
    change (R t.1 n).act (a,D.left t 1) x = _
    rw [map_one,ha]
  have hS (n : ℕ) (a : L n) (x : Y n × Q) : (S n).act (a,1) x = a • x := by
    change (R (exchange t).1 n).act (a,D.right t 1) x = _
    rw [map_one,ha]
  have h' (h : D.K t) : near (fun n => (S n).perm (1,h)) (D.raw U t.1 (D.left t h)) :=
    near_comp _ _ _ (he _ (D.right t h)) (hm t h)
  obtain ⟨e,hc,hh,hg⟩ := glue_sequence P S (fun n a x => (hP n a x).trans (hS n a x).symm)
    (fun n h => D.raw U t.1 (D.left t h) n) (fun h => he _ (D.left t h)) h'
  exact ⟨e,fun n a x => by simpa only [hP] using hc n a x,hh,hg⟩

end Gluing

theorem realize (A : ∀ n, Free (L n) (Y n))
    (hb : ∀ n (a : L n) (x : Y n × Q), a • x = ((A n).act a x.1,x.2))
    (hc : ∀ i n a h x, U i n h ((A n).act a x) = (A n).act a (U i n h x))
    (ht : ∀ i h k, Tendsto (fun n => density
      {x | U i n h (U i n k x) ≠ U i n (h*k) x}) atTop (𝓝 0))
    (hm : D.Common U) :
    ∃ P : ∀ n, Atlas p (L n) (Y n × Q), D.Tracks U P := by
  choose R hR he using fun i => diagonal_sequence A (D.quotient i) (U i) (hc i) (ht i)
  have ha (i : Fin 3) (n : ℕ) (a : L n) (x : Y n × Q) :
      (R i n).act (a,1) x = a • x := (hR i n a x).trans (hb n a x).symm
  choose e hcom hmatch hclose using D.align U R ha he hm
  let P := fun n => D.glued (fun i => R i n) (fun i => ha i n) (fun t => e t n)
    (fun t => hcom t n) (fun t => hmatch t n)
  refine ⟨P,fun n i => rfl,fun _ => rfl,orient_close (fun n t => e t n) hclose,?_⟩
  intro k
  exact ⟨fun n => (R k.1.1 n).perm (1,D.translation k.1 k.2),
    fun n x => ⟨k.2,rfl⟩,he _ _⟩

end LinearTest.PanelRepair.Template
