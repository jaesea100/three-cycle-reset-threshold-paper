import Frontier
import Small3
import Small4
import Small5
import Small6
import Small7
import Small8
import Small9
import Small10
import Small11

namespace Binary
open Small
theorem smallDirect (p : Nat) (l : 3≤p) (u : p<12) (b : Nat → Nat)
    (h : Valid (p+3) b) (s : Sync (p+3) b) (top : ∃ x<3, b x=p+2) : Upper (p+3) b := by
  have : p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=11 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Small.direct (by decide) _ ok3 h s top
  · exact Small.direct (by decide) _ ok4 h s top
  · exact Small.direct (by decide) _ ok5 h s top
  · exact Small.direct (by decide) _ ok6 h s top
  · exact Small.direct (by decide) _ ok7 h s top
  · exact Small.direct (by decide) _ ok8 h s top
  · exact Small.direct (by decide) _ ok9 h s top
  · exact Small.direct (by decide) _ ok10 h s top
  · exact Small.direct (by decide) _ ok11 h s top

theorem sharp_of_two (n : Nat) (hn : 6≤n)
    (high : ∀ p b, DirectResidual p b → Upper (p+3) b)
    (other : ∀ p, 3≤p → ∀ b, IndirectResidual p b → Upper (p+3) b) :
    (∀ k, Universal n k → 5*n-13≤k) ∧ Universal n (5*n-13) :=
  sharp_of_frontier n hn smallDirect high other
#print axioms smallDirect
#print axioms sharp_of_two
end Binary
