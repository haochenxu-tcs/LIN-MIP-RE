import Recovery.TimeProbe
import Recovery.TimeOps

/-! # Computing the signed native mask from the sampled bin pattern,
the acceptance bit, and the three binary words E, a and b -/
noncomputable section
namespace LinearTest.Time.Probe
open Parity Test
open Encode (Box enclose unbox finite_box unbox_enclose)

variable {A K J H : Type} {k m L : ℕ}

theorem movement_len (v : W K) (s : Option Cell) :
    (movement (J:=J) (H:=H) v s).length ≤ v.length + 1 := by
  cases s <;> simp [movement,Encode.word]

theorem conjugate_len (j : J) (v : W (Label K J H)) :
    (conjugate j v).length = 2*v.length + 1 := by
  simp only [conjugate,List.length_append,List.length_cons,List.length_nil,
    Test.inv,List.length_map,List.length_reverse]
  omega

theorem render_bound (H : Type) (q : Fin k → PortData K J) (h : ∀ i, (q i).1.length ≤ L)
    (s : Bits k) (b : Bool) (c : Site → Option Cell) :
    Bounded k (2*L+3) (render H q s b c) := by
  unfold render
  split
  · exact Nat.zero_le _
  · refine ⟨by rw [List.length_ofFn],?_⟩
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    dsimp only
    rw [conjugate_len]
    have := (movement_len (J:=J) (H:=H) (q i).1 (c (q i).2.2)).trans
      (Nat.add_le_add_right (h i) 1)
    omega

variable [Finite A]

def palette (e a b : Program A Bool) : Program A (Site → Option Cell) :=
  (Program.five fun j => (Program.site e a b j).offsetCode).seq
    (.table fun c u => u.elim none c)

theorem site_eq (e a b : Program A Bool) (x : Bus A m) (j : Fin 5) :
    (Program.site e a b j).run x = Draw.site (e.run x) (a.run x) (b.run x) j := by
  fin_cases j <;> simp [Program.site,Draw.site,Program.run_plus,Program.run_unit]

theorem palette_ok (e a b : Program A Bool) (x : Bus A m) (i : Fin m) :
    (palette e a b).eval m x i =
      fun u : Site => letter (u.elim 0 (Draw.site (e.run x) (a.run x) (b.run x))) i.val := by
  funext u
  cases u with
  | none =>
    change none = letter (0 : Draw.Residue m) i.val
    simp [letter]
  | some j =>
    change (Program.five fun j => (Program.site e a b j).offsetCode).eval m x i j =
      letter (Draw.site (e.run x) (a.run x) (b.run x) j) i.val
    rw [Program.eval_five,Program.offsetCode_ok,site_eq]
    rfl

def mask (H : Type) [Fintype K] [Fintype J] [Fintype H] (q : Fin k → PortData K J)
    (h : ∀ i, (q i).1.length ≤ L) (e a b : Program A Bool)
    (s : Program A (Bits k)) (test : Program A Bool) :
    Program A (Box (Label K J H) k (2*L+3)) :=
  letI : Finite (Box (Label K J H) k (2*L+3)) := finite_box _ _ _
  ((s.both test).both (palette e a b)).seq
    (.table fun z => enclose _ (render_bound H q h z.1.1 z.1.2 z.2))

theorem mask_ok (H : Type) [Fintype K] [Fintype J] [Fintype H] (q : Fin k → PortData K J)
    (h : ∀ i, (q i).1.length ≤ L) (e a b : Program A Bool)
    (s : Program A (Bits k)) (test : Program A Bool) (x : Bus A m) (i : Fin m) :
    unbox ((mask H q h e a b s test).eval m x i) =
      render H q (s.eval m x i) (test.eval m x i)
        (fun u => letter (u.elim 0 (Draw.site (e.run x) (a.run x) (b.run x))) i.val) := by
  change unbox (enclose _ (render_bound H q h (s.eval m x i) (test.eval m x i)
    ((palette e a b).eval m x i))) = _
  rw [unbox_enclose,palette_ok]

end LinearTest.Time.Probe
