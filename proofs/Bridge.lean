import Half
import BinaryCore
namespace Binary

theorem bottomThird {p j : Nat} {b : Nat → Nat}
    (H : Adjacent.Model p j b) (hj : 3*j≤p) : Upper (p+3) b :=
  transfer (Adjacent.third H hj)

theorem bottomTwoFifths {p j : Nat} {b : Nat → Nat}
    (H : Adjacent.Model p j b) (hj : 5*j≤2*p) : Upper (p+3) b :=
  transfer (Adjacent.twoFifths H hj)

#print axioms bottomThird
#print axioms bottomTwoFifths

theorem bottomHalf {p j : Nat} {b : Nat → Nat}
    (H : Adjacent.Model p j b) (hj : 2*j≤p) : Upper (p+3) b :=
  transfer (Adjacent.half H hj)

#print axioms bottomHalf
theorem bottomHalfPlus {p j : Nat} {b : Nat → Nat}
    (H : Adjacent.Model p j b) (hj : 2*j≤p+3) : Upper (p+3) b :=
  transfer (Adjacent.halfPlus H hj)

#print axioms bottomHalfPlus
end Binary
