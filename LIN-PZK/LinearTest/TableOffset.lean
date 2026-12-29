import LinearTest.TableCells
import LinearTest.RunOffsets
import LinearTest.DrawPorts

/-! # External coefficient tests on the eight-dimensional charts (P F.1)

The origin and five named samples give all external reads. Only the F
probe and coarse label are taken from those windows. The twist and the
two arithmetic registers have their own, externally invariant, windows.
-/
namespace LinearTest.Table8
open ChartsRecovery Chart Run

variable {M L : ℕ}

def sites (E : ZMod L) (p : Run.Pair L) (a : Option (Fin 5)) : ZMod L :=
  a.elim 0 fun j => match j.val with
    | 0 => p.1
    | 1 => p.2
    | 2 => p.1+p.2
    | 3 => p.1+1
    | _ => p.1+E

theorem sites_siteAt {m n : ℕ} (E : Draw.Residue m) (z : Parity.Bits (m+(m+n)))
    (j : Option (Fin 5)) :
    sites E (Draw.address m (Draw.divide m (m+n) z).1,
      Draw.address m (Draw.divide m n (Draw.divide m (m+n) z).2).1) j = Draw.siteAt E z j := by
  cases j with
  | none => rfl
  | some j => fin_cases j <;> rfl

def coarse (b : LiftBin) : Fin 9 := ⟨b.val % 9,Nat.mod_lt _ (by decide)⟩

noncomputable def extTable (g : ZMod L → Bundle M) (t : Bundle M) : Run.External L M :=
  ⟨fun a => (reg (g a)).W,(reg t).W,fun a => coarse (reg (g a)).a⟩

def windowPhase (g : Window) (s : Step) : ℤ := circ (g (.second .x) s).1

def windowProbe (g : Window) : Bool :=
  approx (circ (g (.second .s) .zero).1 - windowPhase g .zero - circ (g (.second .y) .zero).1)

def windowLabel (g : Window) : Fin 9 := coarse (g .scalar .zero).2

def windowMix (base g t : Window) (x : ZMod L) (s : Step) : ℤ :=
  let c := round (((windowLabel base).val : ℚ)/8 + (x.val : ℚ)/L - ((windowLabel g).val : ℚ)/8)
  windowPhase g s - windowPhase base s + c * windowPhase t s

def extCheck (g : Option (Fin 5) → Window) (t d y : Window)
    (E : ZMod L) (p : Run.Pair L) : Bool :=
  let T (j : Fin 5) (s : Step) := windowMix (g none) (g (some j)) t (sites E p (some j)) s
  let Z := windowPhase t .zero
  allB [windowProbe (g (some 0)),windowProbe (g none),windowProbe t,
    twist (T 2 .zero - T 0 .zero - T 1 .zero + wrap p.1 p.2 * Z),
    twist (T 3 .zero - T 0 .zero + wrap p.1 1 * Z - windowPhase d .zero),
    twist (T 4 .zero - T 0 .zero + wrap p.1 E * Z - windowPhase y .zero),
    angle 30 (T 0 .inner - T 0 .zero)]

theorem ext_base_eq [NeZero L] (g : ZMod L → Bundle M) (t d y : Bundle M)
    (s E : ZMod L) (p : Run.Pair L) (z : Fin 8 → ZMod M) :
    extCheck (fun j => observe (g (s + sites E p j)) z) (observe t z)
      (observe d z) (observe y z) E p =
    Run.offsetTest ((extTable g t).atBase s) (reg d).W (reg y).W E.val (p,(z 2,z 3)) := by
  simp [Run.offsetTest,Run.probe3,Run.shift,Run.mix,Run.offset,Run.External.atBase,
    extCheck,windowProbe,windowMix,windowPhase,windowLabel,sites,extTable,
    reg,observe,Table8.shift,second_eq,scalar_eq,select,red,axis,Pi.single_apply]

theorem ext_eq [NeZero L] (g : ZMod L → Bundle M) (t d y : Bundle M)
    (E : ZMod L) (p : Run.Pair L) (z : Fin 8 → ZMod M) :
    extCheck (fun j => observe (g (sites E p j)) z) (observe t z)
      (observe d z) (observe y z) E p =
    Run.offsetTest ((extTable g t).atBase 0) (reg d).W (reg y).W E.val (p,(z 2,z 3)) := by
  simpa only [zero_add] using ext_base_eq g t d y 0 E p z

private def phaseAt (P : Run.Probe3 M) : Axis → ZMod M → CircleBin
  | .x => P.f
  | .y => P.g
  | .s => P.h

private def chartAt {A : Type} (X : Valuation.Charts M A) : Axis → ZMod M → A
  | .x => X.x
  | .y => X.y
  | .s => X.s

/-- The extra bin at each chart is unused by the register decoder. -/
def encodeReg (R : Run.Register M) : Bundle M
  | .scalar => fun _ => (0,R.a)
  | .first a => fun x => (0,chartAt R.b a (x (0 : Fin 1)))
  | .second a => fun x => (phaseAt R.W a (x (0 : Fin 1)),0)
  | .both a b => fun x => (phaseAt (chartAt R.B a (x (0 : Fin 2))) b (x (1 : Fin 2)),0)

theorem reg_encode (R : Run.Register M) : reg (encodeReg R) = R := rfl

theorem reg_surjective (M : ℕ) : Function.Surjective (reg (M := M)) :=
  fun R => ⟨encodeReg R,reg_encode R⟩

def labelBin (b : Fin 9) : LiftBin := ⟨b.val,lt_trans b.isLt (by decide)⟩

theorem coarse_labelBin (b : Fin 9) : coarse (labelBin b) = b :=
  Fin.ext (Nat.mod_eq_of_lt b.isLt)

/-- An external position only needs one three-probe color and one label.
The remaining components are filled with zero bins. -/
def externalReg (P : Run.Probe3 M) (b : Fin 9) : Run.Register M :=
  { W := P
    a := labelBin b
    B := ⟨fun _ => ⟨0,0,0⟩,fun _ => ⟨0,0,0⟩,fun _ => ⟨0,0,0⟩⟩
    b := ⟨0,0,0⟩ }

def extFile (D : Run.External L M) (a : ZMod L) : Bundle M :=
  encodeReg (externalReg (D.F a) (D.B a))

def twistFile (D : Run.External L M) : Bundle M := encodeReg (externalReg D.Z 0)

theorem extTable_encode (D : Run.External L M) :
    extTable (extFile D) (twistFile D) = D := by
  simp only [extTable,extFile,twistFile,reg_encode,externalReg,coarse_labelBin]

theorem exists_ext (D : Run.External L M) :
    ∃ (g : ZMod L → Bundle M) (t : Bundle M), extTable g t = D :=
  ⟨extFile D,twistFile D,extTable_encode D⟩

end LinearTest.Table8
