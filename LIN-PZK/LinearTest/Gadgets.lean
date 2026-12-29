import LinearTest.Distance
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finite.Prod
import Mathlib.Tactic.Linarith

/-!
# The two conjugacy gadgets in Proposition 3.1

The equations live in an arbitrary group. A letter may be the identity. All
the listed rows have positive sign. The witnesses for a fixed original letter
are functions only of that letter, so they can be shared across the whole system.
The two doublings are explicit groups of block monomial matrices, represented
by the two nonzero blocks and the permutation of their columns.
-/

namespace LinearTest.Gadgets

variable {G H : Type*} [Group G] [Group H]

/-- Involutive letters with product one. Pairwise commutation follows. -/
structure Row (x y z : G) : Prop where
  x2 : x * x = 1
  y2 : y * y = 1
  z2 : z * z = 1
  prod : x * y * z = 1

namespace Row

variable {x y z : G} (r : Row x y z)
include r

theorem first : x = y * z := by
  exact (inv_eq_of_mul_eq_one_right r.x2).symm.trans
    (inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact r.prod))

theorem third : x * y = z :=
  (eq_inv_of_mul_eq_one_left r.prod).trans (inv_eq_of_mul_eq_one_right r.z2)

theorem middle : x * z = y := by
  rw [← r.third, ← mul_assoc, r.x2, one_mul]

theorem commute_all : x * y = y * x ∧ x * z = z * x ∧ y * z = z * y := by
  have h : ∀ {a b c : G}, a * a = 1 → b * b = 1 → c * c = 1 → a * b = c →
      a * b = b * a := by
    intro a b c ha hb hc hab
    have w : (a * b)⁻¹ = c := by rw [hab, inv_eq_of_mul_eq_one_right hc]
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb] at w
    exact hab.trans w.symm
  exact ⟨h r.x2 r.y2 r.z2 r.third, h r.x2 r.z2 r.y2 r.middle,
    h r.y2 r.z2 r.x2 r.first.symm⟩

theorem map (ρ : G →* H) : Row (ρ x) (ρ y) (ρ z) := by
  constructor <;> simp only [← map_mul, r.x2, r.y2, r.z2, r.prod, map_one]

end Row

/-- Seven private variables for one commuting-output conjugacy. -/
structure Seven (G : Type*) where
  r₁ : G
  r₂ : G
  r₃ : G
  r₄ : G
  r₅ : G
  r₆ : G
  r₇ : G

/-- The six displayed parity rows on p. 8, in their printed order. -/
structure SixRows (a b c : G) (r : Seven G) : Prop where
  h₁ : Row a r.r₁ r.r₂
  h₂ : Row b r.r₂ r.r₃
  h₃ : Row r.r₃ r.r₄ r.r₅
  h₄ : Row a r.r₅ r.r₆
  h₅ : Row c r.r₆ r.r₇
  h₆ : Row r.r₁ r.r₄ r.r₇

/-- Exact soundness uses the six products and involutivity alone. -/
theorem six_sound {a b c : G} {r : Seven G} (h : SixRows a b c r) : a * b * a = c := by
  calc
    _ = (r.r₁ * r.r₂) * (r.r₂ * r.r₃) * (r.r₅ * r.r₆) := by
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) h.h₁.first h.h₂.first) h.h₄.first
    _ = r.r₁ * (r.r₃ * r.r₅) * r.r₆ := by
      rw [mul_assoc r.r₁, ← mul_assoc r.r₂, h.h₁.z2, one_mul]
      simp only [mul_assoc]
    _ = c := by
      rw [h.h₃.middle, h.h₆.third, ← h.h₅.third, mul_assoc, h.h₅.y2, mul_one]

/-- Shared split variables for a single intermediate generator, including
the witnesses enforcing its conjugacy by the common swap. -/
structure Port (G : Type*) where
  y : G
  z : G
  w : G
  swapWitness : Seven G

structure PortRows (a f : G) (p : Port G) : Prop where
  factors : Row a p.y p.z
  mixer : Row a f p.w
  swap : SixRows f p.y p.z p.swapWitness

/-- All rows for an unrestricted involutory conjugacy. The first three
families are shared. The slack and the last seven variables can be private. -/
structure ConjugacyRows (a b c f : G) (pa pb pc : Port G) (slack : G) (r : Seven G) : Prop where
  aRows : PortRows a f pa
  bRows : PortRows b f pb
  cRows : PortRows c f pc
  commute : Row pb.y pc.z slack
  cross : SixRows pa.w pb.y pc.z r

theorem split_sound {a b c f : G} {pa pb pc : Port G} {slack : G} {r : Seven G}
    (h : ConjugacyRows a b c f pa pb pc slack r) : a * b * a = c := by
  have af := h.aRows.mixer.third
  have fa := h.aRows.mixer.commute_all.1.symm.trans af
  have hb := six_sound h.bRows.swap
  have hc := six_sound h.cRows.swap
  have hz := six_sound h.cross
  have hy : a * pb.y * a = pc.y := by
    have t := congrArg (fun x => f * x * f) (hz.trans hc.symm)
    dsimp at t
    have fw : f * pa.w = a := by
      rw [← fa, ← mul_assoc, h.aRows.mixer.y2, one_mul]
    have wf : pa.w * f = a := by
      rw [← af, mul_assoc, h.aRows.mixer.y2, mul_one]
    rw [← mul_assoc, ← mul_assoc, fw, mul_assoc _ pa.w f, wf, ← mul_assoc,
      ← mul_assoc, h.aRows.mixer.y2, one_mul, mul_assoc pc.y, h.aRows.mixer.y2, mul_one] at t
    exact t
  have hz' : a * pb.z * a = pc.z := by
    rw [← hb, ← mul_assoc, ← mul_assoc, af, mul_assoc _ f a, fa, hz]
  calc
    _ = (a * pb.y * a) * (a * pb.z * a) := by
      rw [h.bRows.factors.first, mul_assoc (a * pb.y), ← mul_assoc a (a * pb.z),
        ← mul_assoc a a, h.aRows.factors.x2, one_mul]
      simp only [mul_assoc]
    _ = c := by rw [hy, hz', ← h.cRows.factors.first]

/-! ### The finite block extension -/

/-- Each row has one occupied block. `flip` means that these blocks lie on
the antidiagonal. Multiplication is the ordinary composition rule. -/
structure Block (G : Type*) where
  top : G
  bottom : G
  flip : Bool

namespace Block

instance [Finite G] : Finite (Block G) :=
  Finite.of_injective (fun x : Block G => (x.top, x.bottom, x.flip)) (by
    rintro ⟨a, b, s⟩ ⟨c, d, t⟩
    simp)

def times (x y : Block G) : Block G :=
  ⟨x.top * (if x.flip then y.bottom else y.top),
   x.bottom * (if x.flip then y.top else y.bottom), x.flip ^^ y.flip⟩

def invert (x : Block G) : Block G :=
  ⟨(if x.flip then x.bottom else x.top)⁻¹, (if x.flip then x.top else x.bottom)⁻¹, x.flip⟩

instance : Group (Block G) where
  one := ⟨1, 1, false⟩
  mul := times
  inv := invert
  mul_assoc := by
    rintro ⟨a, b, s⟩ ⟨c, d, t⟩ ⟨e, f, u⟩
    change times (times _ _) _ = times _ (times _ _)
    cases s <;> cases t <;> cases u <;> simp [times, mul_assoc]
  one_mul := by
    rintro ⟨a, b, s⟩
    change times ⟨1, 1, false⟩ _ = _
    simp [times]
  mul_one := by
    rintro ⟨a, b, s⟩
    change times _ ⟨1, 1, false⟩ = _
    cases s <;> simp [times]
  inv_mul_cancel := by
    rintro ⟨a, b, s⟩
    change times (invert _) _ = ⟨1, 1, false⟩
    cases s <;> simp [times, invert]

def D (a b : G) : Block G := ⟨a, b, false⟩
def T (a b : G) : Block G := ⟨a, b, true⟩

theorem dd (a b c d : G) : D a b * D c d = D (a*c) (b*d) := rfl
theorem dt (a b c d : G) : D a b * T c d = T (a*c) (b*d) := rfl
theorem td (a b c d : G) : T a b * D c d = T (a*d) (b*c) := rfl
theorem tt (a b c d : G) : T a b * T c d = D (a*d) (b*c) := rfl
theorem d_one : D (1 : G) 1 = 1 := rfl

/-- The original group acts by identical diagonal blocks. -/
def diag : G →* Block G where
  toFun x := D x x
  map_one' := rfl
  map_mul' _ _ := rfl

theorem diag_apply (x : G) : diag x = D x x := rfl

theorem diag_injective : Function.Injective (diag : G → Block G) :=
  fun _ _ h => congrArg Block.top h

end Block

open Block

/-- On involutions these are precisely F(a), F(1), F(b), F(ba),
D(bab,a), D(bc,1), D(b,c) with F(u) having entries u and u⁻¹. -/
def witnesses (a b c : G) : Seven (Block G) :=
  ⟨T a a, T 1 1, T b b, T (b * a) (a * b), D (b * a * b) a, D (b * c) 1, D b c⟩

private theorem cancel_pair {a : G} (ha : a * a = 1) (x : G) : a * (a * x) = x := by
  rw [← mul_assoc, ha, one_mul]

/-- Exact extension through the six rows when the input and output commute. -/
theorem six_extension {a b c : G} (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hbc : b * c = c * b) (h : a * b * a = c) :
    SixRows (diag a) (diag b) (diag c) (witnesses a b c) := by
  have bc : b * (c * b) = c := by rw [← hbc, cancel_pair hb]
  have cb : c * (b * c) = b := by rw [hbc, cancel_pair hc]
  have abc : a * (b * (a * c)) = 1 := by rw [← mul_assoc, ← mul_assoc, h, hc]
  constructor <;> constructor <;>
    simp only [witnesses, diag_apply, dd, dt, td, tt, mul_assoc, one_mul, mul_one,
      cancel_pair ha, cancel_pair hb, cancel_pair hc, ha, hb, hc, bc, cb, abc, d_one]

/-- Simultaneous two-step embedding, independent of how many relations occur. -/
def embed : G →* Block (Block G) := diag.comp diag

theorem embed_injective : Function.Injective (embed : G → Block (Block G)) :=
  diag_injective.comp diag_injective

def swap (G : Type*) [Group G] : Block (Block G) := diag (T (1 : G) 1)

def port (a : G) : Port (Block (Block G)) :=
  ⟨diag (D a 1), diag (D 1 a), diag (T a a), witnesses (T 1 1) (D a 1) (D 1 a)⟩

theorem port_extension {a : G} (ha : a * a = 1) : PortRows (embed a) (swap G) (port a) := by
  have factors : Row (D a a) (D a 1) (D 1 a) := by
    constructor <;> simp only [dd, one_mul, mul_one, ha, d_one]
  have mixer : Row (D a a) (T 1 1) (T a a) := by
    constructor <;> simp only [dd, dt, tt, one_mul, mul_one, ha, d_one]
  refine ⟨factors.map diag, mixer.map diag, ?_⟩
  exact six_extension mixer.y2 factors.y2 factors.z2 factors.commute_all.2.2
    (by simp only [td, tt, one_mul, mul_one])

/-- Exact extension of an arbitrary conjugacy. No commutation of b with c
is assumed here. Both added layers are finite whenever G is finite. -/
theorem split_extension {a b c : G} (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (h : a * b * a = c) :
    ConjugacyRows (embed a) (embed b) (embed c) (swap G) (port a) (port b) (port c)
      (diag (D b c)) (witnesses (T a a) (D b 1) (D 1 c)) := by
  have slack : Row (D b 1) (D 1 c) (D b c) := by
    constructor <;> simp only [dd, one_mul, mul_one, hb, hc, d_one]
  refine ⟨port_extension ha, port_extension hb, port_extension hc, slack.map diag, ?_⟩
  have ht : T a a * T a a = 1 := by rw [tt, ha, d_one]
  exact six_extension ht slack.x2 slack.y2 slack.commute_all.1
    (by simp only [td, tt, one_mul, mul_one, ha, h])

/-! ### Error propagation for arbitrary involutive assignments -/

structure Seven.Involutive (r : Seven G) : Prop where
  h₁ : r.r₁ * r.r₁ = 1
  h₂ : r.r₂ * r.r₂ = 1
  h₃ : r.r₃ * r.r₃ = 1
  h₄ : r.r₄ * r.r₄ = 1
  h₅ : r.r₅ * r.r₅ = 1
  h₆ : r.r₆ * r.r₆ = 1
  h₇ : r.r₇ * r.r₇ = 1

def err (d : G → G → ℝ) (x y z : G) : ℝ := d (x * y * z) 1

def sixErr (d : G → G → ℝ) (a b c : G) (r : Seven G) : ℝ :=
  err d a r.r₁ r.r₂ + err d b r.r₂ r.r₃ + err d a r.r₅ r.r₆ +
    (err d r.r₃ r.r₄ r.r₅ + (err d r.r₁ r.r₄ r.r₇ + err d c r.r₆ r.r₇))

variable {d : G → G → ℝ} (hd : BiInvariant d)
include hd

theorem err_first {x : G} (hx : x * x = 1) (y z : G) :
    d x (y * z) = err d x y z := by
  rw [hd.symm, ← hd.left x, hx, ← mul_assoc]
  rfl

theorem err_third (x y : G) {z : G} (hz : z * z = 1) :
    d (x * y) z = err d x y z := by
  rw [← hd.right z, hz]
  rfl

theorem err_middle {x z : G} (hx : x * x = 1) (y : G) (hz : z * z = 1) :
    d (x * z) y = err d x y z := by
  rw [← hd.left x, ← mul_assoc, hx, one_mul, hd.symm, err_third hd _ _ hz]

theorem reverse_pair {x y z : G} (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1) :
    d (y * x) z = d (x * y) z := by
  rw [← hd.inv (x * y) z, mul_inv_rev, inv_eq_of_mul_eq_one_right hx,
    inv_eq_of_mul_eq_one_right hy, inv_eq_of_mul_eq_one_right hz]

/-- An unsatisfied six-row gadget controls its conjugacy with coefficient one
on each row error, even if no within-row commutation is assumed. -/
theorem six_bound {a b c : G} {r : Seven G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (hr : r.Involutive) :
    d (a * b * a) c ≤ sixErr d a b c r := by
  let X := (r.r₁ * r.r₂) * (r.r₂ * r.r₃) * (r.r₅ * r.r₆)
  have h₁ : d (a * b * a) X ≤
      err d a r.r₁ r.r₂ + err d b r.r₂ r.r₃ + err d a r.r₅ r.r₆ := by
    apply (hd.mul _ _ _ _).trans
    rw [← err_first hd ha, ← err_first hd hb, ← err_first hd ha]
    exact add_le_add (hd.mul _ _ _ _) le_rfl
  have h₂ : d X (r.r₁ * r.r₄ * r.r₆) = err d r.r₃ r.r₄ r.r₅ := by
    have he : X = r.r₁ * (r.r₃ * r.r₅) * r.r₆ := by
      simp only [X, mul_assoc, cancel_pair hr.h₂]
    rw [he, hd.right, hd.left, err_middle hd hr.h₃ _ hr.h₅]
  have h₃ : d (r.r₁ * r.r₄ * r.r₆) (r.r₇ * r.r₆) = err d r.r₁ r.r₄ r.r₇ := by
    rw [hd.right, err_third hd _ _ hr.h₇]
  have h₄ : d (r.r₇ * r.r₆) c = err d c r.r₆ r.r₇ := by
    rw [reverse_pair hd hr.h₆ hr.h₇ hc, hd.symm, err_first hd hc]
  exact (hd.triangle _ X _).trans (add_le_add h₁
    ((hd.triangle _ (r.r₁ * r.r₄ * r.r₆) _).trans (add_le_add h₂.le
      ((hd.triangle _ (r.r₇ * r.r₆) _).trans (add_le_add h₃.le h₄.le)))))

private theorem sandwich (x y z t u : G) :
    d (x * u * y) (z * u * t) ≤ d x z + d y t := by
  simpa only [hd.right] using hd.mul (x * u) y (z * u) t

private theorem conj_dist (u x y : G) :
    d (u * x * u) (u * y * u) = d x y := by rw [hd.right, hd.left]

/-- Error propagation through both layers. Only the rows used in cancellation
are charged. In particular the inequality applies to assignments that fail
the commutation slack row. -/
theorem split_bound {a b c f : G} {pa pb pc : Port G} {r : Seven G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (hf : f * f = 1)
    (hw : pa.w * pa.w = 1) (hby : pb.y * pb.y = 1) (hbz : pb.z * pb.z = 1)
    (hcy : pc.y * pc.y = 1) (hcz : pc.z * pc.z = 1)
    (hrb : pb.swapWitness.Involutive) (hrc : pc.swapWitness.Involutive)
    (hr : r.Involutive) :
    d (a * b * a) c ≤ err d b pb.y pb.z + err d c pc.y pc.z +
      4 * err d a f pa.w + sixErr d f pb.y pb.z pb.swapWitness +
      sixErr d f pc.y pc.z pc.swapWitness + 2 * sixErr d pa.w pb.y pc.z r := by
  have eb := six_bound hd hf hby hbz hrb
  have ec := six_bound hd hf hcy hcz hrc
  have ex := six_bound hd hw hby hcz hr
  have hy : d (a * pb.y * a) pc.y ≤
      2 * err d a f pa.w + sixErr d pa.w pb.y pc.z r + sixErr d f pc.y pc.z pc.swapWitness := by
    have h₁ := sandwich hd a a (f * pa.w) (pa.w * f) pb.y
    rw [hd.symm a (pa.w * f), reverse_pair hd hf hw ha, hd.symm _ a,
      err_first hd ha] at h₁
    have h₂ := hd.triangle (a * pb.y * a) (f * (pa.w * pb.y * pa.w) * f) pc.y
    have h₃ := hd.triangle (f * (pa.w * pb.y * pa.w) * f) (f * pc.z * f) pc.y
    rw [conj_dist hd] at h₃
    have h₅ : d (f * pc.z * f) pc.y = d (f * pc.y * f) pc.z := by
      rw [← conj_dist hd f (f * pc.z * f) pc.y, ← mul_assoc, ← mul_assoc,
        hf, one_mul, mul_assoc, hf, mul_one, hd.symm]
    rw [h₅] at h₃
    simp only [mul_assoc] at h₁ h₂ h₃ ex ec ⊢
    linarith only [h₁, h₂, h₃, ex, ec]
  have hz : d (a * pb.z * a) pc.z ≤
      sixErr d f pb.y pb.z pb.swapWitness + 2 * err d a f pa.w + sixErr d pa.w pb.y pc.z r := by
    have h₁ := sandwich hd (a * f) (f * a) pa.w pa.w pb.y
    rw [reverse_pair hd ha hf hw, err_third hd _ _ hw] at h₁
    have h₂ := hd.triangle (a * pb.z * a) (a * (f * pb.y * f) * a) pc.z
    rw [conj_dist hd, hd.symm pb.z] at h₂
    have h₃ := hd.triangle (a * (f * pb.y * f) * a) (pa.w * pb.y * pa.w) pc.z
    simp only [mul_assoc] at h₁ h₂ h₃ ex eb ⊢
    linarith only [h₁, h₂, h₃, ex, eb]
  have h₁ := hd.mul (a * pb.y * a) (a * pb.z * a) pc.y pc.z
  have hre : a * pb.y * a * (a * pb.z * a) = a * (pb.y * pb.z) * a := by
    simp only [mul_assoc, cancel_pair ha]
  rw [hre] at h₁
  have h₂ := hd.triangle (a * b * a) (a * (pb.y * pb.z) * a) c
  rw [conj_dist hd, err_first hd hb] at h₂
  have h₃ := hd.triangle (a * (pb.y * pb.z) * a) (pc.y * pc.z) c
  rw [hd.symm (pc.y * pc.z) c, err_first hd hc] at h₃
  linarith only [hy, hz, h₁, h₂, h₃]

end LinearTest.Gadgets
