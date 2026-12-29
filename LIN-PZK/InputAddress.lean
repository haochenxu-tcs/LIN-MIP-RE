import InputExperiment
import AddressDigitsSupport
import AddressGroupSize
import CarryTape

/-! ## Placing all local certificates on an indexed table family

There are four shared key types, plus the fixed set of private token
types. Each type has one table per element of SL₃(ℤ/(2L)). No coordinate
of a private table is used to determine another query address.
-/
noncomputable section
namespace PZK.Input.Index
open LinearTest Table8 AddressDigits
open PZK.Tuple.Template (Section entry)
open scoped Classical BigOperators
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
set_option Elab.async false

abbrev Key := Fin 4 ⊕ template.Token
local instance : Fintype template.Token := template.finite_token

variable (w : Instance)
abbrev Group := Draw.GroupAt (Address.level w.m+1)
abbrev Name := Key × Group w
abbrev Pos := Fin (w.L^8)
abbrev Digit := ZMod w.L
abbrev Signal := Fin 3 ⊕ Digit w

def place (j : Pos w) : Group w := AddressGroup.φ (Address.level w.m) j

theorem injective : Function.Injective (place w) := AddressGroup.φ_injective _

theorem size : Fintype.card (Name w) =
    (4+Fintype.card template.Token) * (168*Address.count w.m) := by
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,AddressGroup.card_E]

def ty (u : Name w) : Style := Sum.elim (fun _ => Carry.probeStyle) template.style u.1

def constant (i : Fin 3) : Name w := (.inl (i.castSucc),1)
def dig (a : Digit w) : Name w := (.inl 3,place w (AddressDigits.address a))

def signal : Signal w → Name w := Sum.elim (constant w) (dig w)

theorem signal_ty (s : Signal w) : ty w (signal w s) = Carry.probeStyle := by cases s <;> rfl

theorem signal_injective : Function.Injective (signal w) := by
  rintro (i|a) (j|b) he
  · have hr : i.castSucc = j.castSucc := Sum.inl.inj (congrArg Prod.fst he)
    rw [Fin.castSucc_injective _ hr]
  · have hr : i.castSucc = 3 := Sum.inl.inj (congrArg Prod.fst he)
    have : i.val = 3 := congrArg Fin.val hr
    omega
  · have hr : (3 : Fin 4) = j.castSucc := Sum.inl.inj (congrArg Prod.fst he)
    have : 3 = j.val := congrArg Fin.val hr
    omega
  · have hr : AddressDigits.address a = AddressDigits.address b :=
      injective w (congrArg Prod.snd he)
    have : a.val = b.val := congrArg Fin.val hr
    rw [ZMod.val_injective _ this]

abbrev Port := Option (Fin 19)
def wire : Port → template.Reg
  | none => .scale
  | some k => .old (template.input k)

def tag (i : Port) := template.focus (wire i)

theorem tag_inj : Function.Injective tag := by
  intro a b h
  have he := template.focus_injective h
  cases a <;> cases b <;> simp [wire] at he ⊢
  exact PZK.Tuple.injective_input R enumerable he

def port (j : Pos w) : Port → Signal w
  | none => .inl 0
  | some i =>
    if h : i.val = 0 then .inl 1 else if h' : i.val = 1 then .inl 2 else
      if h'' : i.val < 10 then .inr (digit j ⟨i.val-2,by omega⟩) else
        .inr (letter w.E j ⟨i.val-10,by omega⟩)

theorem port_pos (j : Pos w) (i : Fin 8) :
    port w j (some (pos i)) = .inr (digit j i) := by
  simp only [port,pos]
  rw [dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
  congr 2
  exact Fin.ext (by simp)

theorem port_sym (j : Pos w) (i : Fin 9) :
    port w j (some (sym i)) = .inr (letter w.E j i) := by
  simp only [port,sym]
  rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
  congr 2
  exact Fin.ext (by simp)

def address (j : Pos w) (t : template.Token) : Name w :=
  if h : ∃ i, tag i = t then signal w (port w j h.choose) else (.inr t,place w j)

theorem address_tag (j : Pos w) (i : Port) :
    address w j (tag i) = signal w (port w j i) := by
  have he : ∃ k, tag k = tag i := ⟨i,rfl⟩
  rw [address,dif_pos he,tag_inj he.choose_spec]

theorem consistent (j : Pos w) (t : template.Token) :
    ty w (address w j t) = template.style t := by
  by_cases h : ∃ i, tag i = t
  · obtain ⟨i,rfl⟩ := h
    rw [address_tag,signal_ty]
    rfl
  · rw [address,dif_neg h]
    rfl

abbrev Book (M : ℕ) := ∀ u : Name w, Section M (ty w u)

variable {M : ℕ} [NeZero M]
def read (f : Book w M) : Experiment w M :=
  ⟨Carry.probe (ty w) f (constant w 0) rfl,
   Carry.probe (ty w) f (constant w 2) rfl,
   Carry.probe (ty w) f (constant w 1) rfl,
   fun a => Carry.probe (ty w) f (dig w a) rfl,
   fun j => template.load (template.localBook (ty w) (address w) (consistent w) f j)⟩

def exposed (a : Experiment w M) : Signal w → Carry.Bins M
  | .inl i => if i = 0 then a.U else if i = 1 then a.X else a.B
  | .inr u => a.Z u

theorem probe_eq (f : Book w M) (s : Signal w) :
    Carry.probe (ty w) f (signal w s) (signal_ty w s) = exposed w (read w f) s := by
  rcases s with i|u
  · fin_cases i <;> rfl
  · rfl

private theorem at_port (f : Book w M) (j : Pos w) (i : Port) :
    (((read w f).D j).P (wire i)).W.f = exposed w (read w f) (port w j i) := by
  rw [← probe_eq]
  change Carry.probe (ty w) f (address w j (tag i)) (consistent w j (tag i)) = _
  have eq (x y : Name w) (e : x = y) (hx : ty w x = Carry.probeStyle)
      (hy : ty w y = Carry.probeStyle) :
      Carry.probe (ty w) f x hx = Carry.probe (ty w) f y hy := by subst y; rfl
  exact eq _ _ (address_tag w j i) _ _

theorem shared (f : Book w M) : (read w f).Shared := by
  refine ⟨fun j => at_port w f j none,fun j => at_port w f j (some 0),
    fun j => at_port w f j (some 1),?_,?_⟩
  · intro j i
    have h := at_port w f j (some (pos i))
    rw [port_pos] at h
    exact h
  · intro j i
    have h := at_port w f j (some (sym i))
    rw [port_sym] at h
    exact h

end PZK.Input.Index
