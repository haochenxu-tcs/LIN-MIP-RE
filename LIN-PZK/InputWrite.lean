import InputAddress

/-! ## Writing a common indexed chart for an honest family

The external coordinate is an address. Only the cyclic coordinates vary
when the charts are read from that address. Inverting a finite injection
here is a choice made by the honest strategy.
-/
noncomputable section
namespace PZK.Input.Index
open LinearTest Table8 AddressDigits
open PZK.Tuple.Template (Section entry)
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option Elab.async false

variable {w : Instance} {M : ℕ} [NeZero M] (a : Experiment w M)

theorem match_exposed (h : a.Shared) (j : Pos w) (i : Port) :
    ((a.D j).P (wire i)).W.f = exposed w a (port w j i) := by
  rcases i with _|k
  · exact h.unitScale j
  by_cases h0 : k.val = 0
  · have hk : k = 0 := Fin.ext h0
    subst k
    exact h.code j
  by_cases h1 : k.val = 1
  · have hk : k = 1 := Fin.ext h1
    subst k
    exact h.radix j
  by_cases h2 : k.val < 10
  · let i : Fin 8 := ⟨k.val-2,by omega⟩
    have hk : k = pos i := Fin.ext (by simp only [pos,i]; omega)
    rw [hk,port_pos]
    exact h.position j i
  · let i : Fin 9 := ⟨k.val-10,by omega⟩
    have hk : k = sym i := Fin.ext (by simp only [sym,i]; omega)
    rw [hk,port_sym]
    exact h.output j i

def write : Book w M
  | (.inl k,g) => fun x => (exposed w a (Function.invFun (signal w) (.inl k,g)) (x (0 : Fin 1)),0)
  | (.inr t,g) => template.store (a.D (Function.invFun (place w) g)) t

def observed (s : Signal w) : Section M Carry.probeStyle :=
  entry (signal_ty w s) (write a (signal w s))

theorem observed_eq (s : Signal w) (x : Fin 1 → ZMod M) :
    observed a s x = (exposed w a s (x 0),0) := by
  have e := Function.leftInverse_invFun (signal_injective w) s
  cases s with
  | inl i =>
    change (exposed w a (Function.invFun (signal w) (signal w (.inl i))) (x 0),0) = _
    rw [e]
  | inr u =>
    change (exposed w a (Function.invFun (signal w) (signal w (.inr u))) (x 0),0) = _
    rw [e]

theorem write_probe (s : Signal w) : exposed w (read w (write a)) s = exposed w a s := by
  rw [← probe_eq]
  exact funext fun t => congrArg Prod.fst (observed_eq a s (unitArg t))

private theorem congr_section {b : Style} {p q : Name w} (e : p = q)
    (hp : ty w p = b) (hq : ty w q = b) :
    entry hp (write a p) = entry hq (write a q) := by
  subst q
  rfl

theorem write_book (h : a.Shared) (j : Pos w) :
    template.localBook (ty w) (address w) (consistent w) (write a) j =
      template.store (a.D j) := by
  funext t
  unfold PZK.Tuple.Template.localBook
  by_cases hg : ∃ i, tag i = t
  · obtain ⟨i,rfl⟩ := hg
    have eq : ty w (signal w (port w j i)) = template.style (tag i) := signal_ty w _
    refine (congr_section a (address_tag w j i) _ eq).trans ?_
    change observed a (port w j i) = template.store (a.D j) (template.focus (wire i))
    funext x
    exact (observed_eq a _ x).trans (by
      rw [← match_exposed a h j i]
      rfl)
  · have eq : address w j t = (.inr t,place w j) := dif_neg hg
    refine (congr_section a eq _ rfl).trans ?_
    change template.store (a.D (Function.invFun (place w) (place w j))) t = _
    rw [Function.leftInverse_invFun (injective w) j]

theorem roundtrip (h : a.Shared) : read w (write a) = a := by
  have eq (j) : (read w (write a)).D j = a.D j :=
    (congrArg template.load (write_book a h j)).trans (template.load_store _)
  have hu : (read w (write a)).U = a.U := write_probe a (.inl 0)
  have hx : (read w (write a)).X = a.X := write_probe a (.inl 1)
  have hb : (read w (write a)).B = a.B := write_probe a (.inl 2)
  have hz : (read w (write a)).Z = a.Z := funext fun i => write_probe a (.inr i)
  have ext {b c : Experiment w M} : b.U = c.U → b.B = c.B → b.X = c.X →
      b.Z = c.Z → b.D = c.D → b = c := by
    cases b
    cases c
    simp only [Experiment.mk.injEq]
    rintro rfl rfl rfl rfl rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ext hu hb hx hz (funext eq)

end PZK.Input.Index
