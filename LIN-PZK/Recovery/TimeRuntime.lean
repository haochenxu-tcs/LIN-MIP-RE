import Recovery.TimeExternal

/-! # Buffered three-way selection on the native tape

The external block runs matrix programs, the structural block looks up
a fixed test, and the arithmetic block runs the signed mask program. The
representation uses one bit plane per address digit. Higher planes simply
zero every external cell, preserving the word shape and all native symbols.
-/
noncomputable section
namespace LinearTest.Time.Runtime
open Parity
open Encode (Box unbox enclose unbox_enclose translate)

variable {I J K O : Type} {m r k t L : ℕ}

theorem compose (f : J → K) (g : I → J) (v : Test I) :
    translate f (translate g v) = translate (f ∘ g) v := by
  cases v <;> simp [translate,Encode.annotate,Encode.word,Encode.entry,Function.comp_def]

def trim (I : Type) : I ⊕ Cell → I ⊕ Cell := Sum.map id (fun _ _ _ => false)

theorem trimmed (v : Test (Draw.Label I m)) {d : ℕ} (hd : m ≤ d) :
    translate (trim I) (translate (Probe.lamp _ 0) v) = translate (Probe.lamp _ d) v := by
  rw [compose]
  have he : trim I ∘ Probe.lamp I (m:=m) 0 = Probe.lamp I d := by
    funext x
    cases x <;> simp [trim,Probe.lamp,Probe.symbol,Probe.plane_zero hd]
  rw [he]

abbrev Arithmetic (I : Type) (m k L : ℕ) := Bus (Box (I ⊕ Cell) k L) m × ℕ
abbrev Native (I : Type) (m k L : ℕ) :=
  (External.Data I m ⊕ Box I k L ⊕ Bus (Box (I ⊕ Cell) k L) m) × ℕ

abbrev width (m t k : ℕ) := Draw.length m + (m+(m+Draw.suffix t k)) + 1

def build (name : Draw.Gamma → I) (v : Bits t → Test I)
    (hv : ∀ z, Test.Bounded k L (v z))
    (f : Draw.Parameters m t → Bits k → Arithmetic I m k L) :
    Bits (width m t k) → Native I m k L :=
  External.select
    (fun z =>
      let y := External.execute name m z
      (.inl y.1,y.2))
    (External.splitFields fun a => External.splitFields fun b =>
      External.select
        (fun z => (.inr (.inl (enclose _ (hv z))),0))
        (External.splitFields fun u w =>
          let y := f (a,b,u) w
          (.inr (.inr y.1),y.2)))

def showAt (hm : 0 < m) (d : ℕ) (x : Native I m k L) : Test (I ⊕ Cell) :=
  match x.1 with
  | .inl q => External.showAt d q
  | .inr (.inl j) => translate Sum.inl (unbox j)
  | .inr (.inr g) =>
    if h : d < m then unbox (g ⟨d,h⟩)
    else translate (trim I) (unbox (g ⟨0,hm⟩))

theorem cost (name : Draw.Gamma → I) (v : Bits t → Test I)
    (hv : ∀ z, Test.Bounded k L (v z))
    (f : Draw.Parameters m t → Bits k → Arithmetic I m k L)
    (C : ℕ) (hf : ∀ a w, (f a w).2 ≤ C*(m+1)) (z : Bits (width m t k)) :
    (build name v hv f z).2 ≤ maxCoeff * (m+1)^maxDegree + C*(m+1) := by
  simp only [build,External.select,External.splitFields]
  split
  · exact (External.time_bound _ _).trans (Nat.le_add_right _ _)
  · split
    · exact Nat.zero_le _
    · exact (hf _ _).trans (Nat.le_add_left _ _)

variable (P : Draw.Plan r k O) (name : Draw.Gamma → P.Native) (v : Bits P.t → Test P.Native)
  (hv : ∀ z, Test.Bounded k L (v z))
  (f : Draw.Parameters P.m P.t → Bits k → Arithmetic P.Native P.m k L)
  (hf : ∀ a w i, unbox ((f a w).1 i) = Probe.arithmeticColumn P i.val a w)

include hf in
theorem arithmetic (d : ℕ) (a : Draw.Parameters P.m P.t) (w : Bits k) :
    showAt P.pos d (m:=P.m) (k:=k) (L:=L) (I:=P.Native) (.inr (.inr (f a w).1),(f a w).2) =
      Probe.arithmeticColumn P d a w := by
  simp only [showAt]
  split
  · exact hf _ _ _
  · rename_i h
    rw [hf]
    unfold Probe.arithmeticColumn
    rw [← Probe.plan_projection,← Probe.plan_projection,trimmed _ (le_of_not_gt h)]

include hf in
theorem build_ok (d : ℕ) (z : Bits (Encode.fullWidth P)) :
    showAt P.pos d (build name v hv f z) = Probe.columns P name v d z := by
  simp only [build,External.select,External.splitFields,Probe.columns,Probe.rest,Draw.mix,Draw.joinTests]
  split
  · exact External.execute_ok _ _ _
  · split
    · simp only [showAt,unbox_enclose]
    · exact arithmetic P f hf d _ _

end LinearTest.Time.Runtime
