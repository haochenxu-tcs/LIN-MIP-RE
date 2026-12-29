import BlockGame
import Labels
import Simulation

/-!
# Lemma 10.4 on the numbered questions

The same label is assigned to a Bob question in all rows where it occurs.
In every four-variable row, the first two labels sum to the third. Its
last variable is the zero label.
-/

noncomputable section
namespace PZK.Blocks
open LinearTest.Game PZK.Simulation
open scoped Classical

variable (G : LCS)

abbrev Coordinates := Labels.Coord (Support G) (Fin G.vars)

def label (u : Fin (Fintype.card (Public G))) : Coordinates G → Bool :=
  Labels.label (data G) (decode G u)

theorem label_inj : Function.Injective (label G) := by
  intro a b h
  exact decode_inj G (Labels.label_injective (data G) h)

theorem label_pin : label G (pin G) = zeroLabel := by
  rw [label, decode_pin, Labels.label_zero]
  rfl

theorem shape (h : ArityFour G) (r : Fin (game G h).rows) :
    Shape (label G) (pin G) ((game G h).port r) ((game G h).rhs r) := by
  obtain ⟨q,rfl⟩ := (rowCode G).surjective r
  apply (transfer G h (fun _ p b => Shape (label G) (pin G) p b) q).mpr
  rcases q with _ | ⟨r,s⟩
  · exact .pin _ rfl
  · exact .triple (ports G r s) _ (ports_inj G r s) (last_pin G r s) (triple G r s).xor

end PZK.Blocks
