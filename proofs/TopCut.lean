import Adjacent
open DoubleJump
namespace Adjacent

theorem topCut {p j : Nat} {b : Nat → Nat} (H : Model p j b)
    (top : b 4 = p) : Goal p b := by
  have hp := H.size
  have hj := H.low
  have ht := H.high
  have hr := jr H
  apply first H p [p-2,p-4,0] p (by simp [cost]; omega)
  intro i hi
  have e : run i p = 0 ∨ run i p = 2 := by
    rw [land (by omega) (by omega)]
    omega
  have a : run (p+2) (p-2) = 4 := by rw [fall (by omega)]; omega
  have c : run (p+1) (p-2) = 3 := by rw [fall (by omega)]; omega
  have d : run p (p-4) = 4 := by rw [fall (by omega)]; omega
  have f : run j (p-4) = 1 := by rw [land (by omega) (by omega)]; omega
  rcases e with e|e <;>
    simp only [act,e,H.zero,H.two,a,c,H.three,top,d,f,H.one,run]

theorem narrowed {p j : Nat} {b : Nat → Nat} (H : Model p j b)
    (no : ¬Goal p b) : j+1 ≤ b 4 ∧ b 4+3 ≤ p := by
  have hj := H.high
  have h := left H no (i:=4) (by omega) (by omega) (by omega)
  rw [H.three] at h
  have hr := jr H
  obtain ⟨_,u,v⟩ := H.bounds 4 (by omega)
  have ne : b 4 ≠ p := fun e => no (topCut H e)
  omega
end Adjacent
