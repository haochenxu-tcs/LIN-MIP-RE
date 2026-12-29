import LinearTest.BitTable

/-! A row sampler with finite messages. Each valid tape lists one
or four variables. Equality of messages is equality of questions. -/
namespace LinearTest.Canon

structure Sampler where
  tape : ℕ
  name : ℕ → List ℕ
  label : ℕ → ℕ → List ℕ
  single : ℕ → Bool
  rhs : ℕ → Bool
  coherent : ∀ i j, i < 2^tape → j < 2^tape → name i = name j →
    single i = single j ∧ rhs i = rhs j ∧ ∀ a, a < 4 → label i a = label j a
  distinct : ∀ i, i < 2^tape → single i = false → ∀ a b, a < 4 → b < 4 →
    label i a = label i b → a = b

structure Effective {X : Type} [Primcodable X] (F : X → Sampler) : Prop where
  tape : Primrec fun x => (F x).tape
  name : Primrec fun p : X × ℕ => (F p.1).name p.2
  label : Primrec fun p : X × ℕ × ℕ => (F p.1).label p.2.1 p.2.2
  single : Primrec fun p : X × ℕ => (F p.1).single p.2
  rhs : Primrec fun p : X × ℕ => (F p.1).rhs p.2

end LinearTest.Canon
