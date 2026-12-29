import Recovery.TimeVerifier

/-!
A choice of physical fair coins with 39 fresh bits per input column and
a constant number of additional private bits. The equivalences here are
used to compare probability laws. No program needs to compute them.
-/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
namespace LinearTest.Time.Clock
open Parity

abbrev ExtCtl := Bool × Bool × Bool × Bits 4 × Bits 4
abbrev ExtTrack := (Cell × Cell) × (Bool × Cell) × Cell
abbrev RestCtl (t k : ℕ) := Bool × Bits t × Bits t × Bits k
abbrev Ctl (t k : ℕ) := Bool × ExtCtl × RestCtl t k
abbrev Track := ExtTrack × Bool × Bool
abbrev Tags (t k s : ℕ) := Bool × Bits s × Ctl t k
abbrev NameCol (t k s : ℕ) := Tags t k s × Track
abbrev Private (t k s b : ℕ) := Tags t k s × (Digits b × Bool × Bool) × Digits 2
abbrev Input (t k s b : ℕ) := Bool × Track × Private t k s b

def pair {A B : Type} (m : ℕ) : Bus A m × Bus B m ≃ Bus (A × B) m :=
  ⟨fun u i => (u.1 i,u.2 i),fun f => (fun i => (f i).1,fun i => (f i).2),
    fun _ => rfl,fun _ => rfl⟩

def cross {a b : ℕ} {A B : Type} (e : Bits a ≃ A) (f : Bits b ≃ B) :
    Bits (a+b) ≃ A × B :=
  (Draw.divide _ _).trans (Equiv.prodCongr e f)

def fork {a b : ℕ} {A B : Type} (e : Bits a ≃ A) (f : Bits b ≃ B) :
    Bits (a+b+1) ≃ Bool × A × B :=
  (Draw.flip _).trans (Equiv.prodCongr (Equiv.refl _) (cross e f))

def ext (m : ℕ) : Bits (Draw.length m) ≃ ExtCtl × Bus ExtTrack m :=
  let a := (cross (lanes m) (lanes m)).trans (pair m)
  let b := (cross (Equiv.refl (Bits m)) (lanes m)).trans (pair m)
  let c := cross (Equiv.refl (Bits 4)) (lanes m)
  let d := Equiv.refl (Bits 4)
  (fork (fork a b) (fork c d)).trans
    ⟨fun ⟨u,⟨v,x,y⟩,w,⟨z,f⟩,g⟩ => ((u,v,w,z,g),fun i => (x i,y i,f i)),
     fun ⟨⟨u,v,w,z,g⟩,f⟩ => (u,(v,(fun i => (f i).1),fun i => (f i).2.1),
       w,(z,fun i => (f i).2.2),g),fun _ => rfl,fun _ => rfl⟩

def rest (m t k : ℕ) : Bits (m+(m+Draw.suffix t k)) ≃ RestCtl t k × Bus (Bool × Bool) m :=
  let a := Equiv.refl (Bits t)
  let b := fork a (cross a (Equiv.refl (Bits k)))
  (cross (Equiv.refl (Bits m)) (cross (Equiv.refl (Bits m)) b)).trans
    ⟨fun ⟨x,y,c⟩ => (c,fun i => (x i,y i)),
     fun ⟨c,f⟩ => ((fun i => (f i).1),(fun i => (f i).2),c),fun _ => rfl,fun _ => rfl⟩

def route (m t k : ℕ) : Bits (Runtime.width m t k) ≃ Ctl t k × Bus Track m :=
  (fork (ext m) (rest m t k)).trans
    ⟨fun ⟨u,⟨x,a⟩,y,b⟩ => ((u,x,y),fun i => (a i,b i)),
     fun ⟨⟨u,x,y⟩,f⟩ => (u,(x,fun i => (f i).1),y,fun i => (f i).2),fun _ => rfl,fun _ => rfl⟩

def split (m t k s : ℕ) : Bits (Runtime.width m t k+s+1) ≃ Tags t k s × Bus Track m :=
  ((Encode.separate _ _).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (route m t k) (Equiv.refl _)))).trans
    ⟨fun ⟨c,⟨v,a⟩,w⟩ => ((c,w,v),a),fun ⟨⟨c,w,v⟩,a⟩ => (c,(v,a),w),
      fun _ => rfl,fun _ => rfl⟩

def coins (m t k s b : ℕ) :
    Fields (Runtime.width m t k+s+1) b × Digits 2 ≃ Private t k s b × Bus Track m :=
  (Equiv.prodCongr (Equiv.prodCongr (split m t k s) (Equiv.refl _)) (Equiv.refl _)).trans
    ⟨fun ⟨⟨⟨v,a⟩,w⟩,c⟩ => ((v,w,c),a),fun ⟨⟨v,w,c⟩,a⟩ => (((v,a),w),c),
      fun _ => rfl,fun _ => rfl⟩

def occurrence {m : ℕ} (hm : 0 < m) (t k s : ℕ) :
    Bits (Runtime.width m t k+s+1) ↪ Bus (NameCol t k s) m where
  toFun z i := ((split m t k s z).1,(split m t k s z).2 i)
  inj' := by
    intro z w h
    apply (split m t k s).injective
    exact Prod.ext (congrArg (@Prod.fst _ Track) (congrFun h ⟨0,hm⟩))
      (funext fun i => congrArg Prod.snd (congrFun h i))

theorem track_count : Fintype.card Track = 2^39 := by
  simp [Track,ExtTrack,Cell,Fintype.card_fun]

theorem private_count (t k s b : ℕ) :
    Fintype.card (Private t k s b) = 2^(2*t+k+s+b+18) := by
  simp only [Private,Tags,Ctl,RestCtl,ExtCtl,Digits,Bus,Bits,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  ring

end LinearTest.Time.Clock
