import SeqShorten
namespace Binary.Seq
open DoubleJump
variable {p m : Nat} {H b : Nat → Nat}
namespace Model
variable (M : Model p m H b)
include M

theorem threeMore (y : Nat) (o : y=lastLen H m ∨ y=lastLen H m+3)
    (safe : ∀ i≤m-3, eval b (path H b i) (y+2)≠q H m) : False := by
  have := M.sum
  have := M.lagTime
  have := M.data
  have := M.second.1
  apply M.balanced (y:=y) (by omega) (by omega) (by omega)
  · intro i hi n
    have := M.shortZero
    have := M.shortTwo
    have : i=0 ∨ i=2 := by omega
    rcases this with e|e <;> rw [e] <;> omega
  exact M.deadline (by omega) (by unfold phase; split <;> omega) safe

theorem four (y : Nat) (lo : H 3+1<y) (hi : y≤H 4)
    (o : y=lastLen H m ∨ y=lastLen H m+3) : False := by
  have := M.range
  have := M.even
  have := M.data
  have G : ∀ i, 0<i → i≤m-3 → eval b (path H b i) (y+2)≤H (i+3)+2 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro a c
      by_cases e : i=0
      · subst i
        have S := M.gateAt (i:=4) (by omega) (y+2) (by omega) (by
          rw [q]; change y+2≠H 3+3; omega)
        rw [path,app,jumpEval]
        change run (b (y+2)) (len H 0-1)≤H 4+2
        rw [descend]; split <;> omega
      exact M.advanceBound (i:=i+3) (by omega) (ih (by omega) (by omega))
  apply M.threeMore y o
  intro i u
  by_cases e : i=0
  · subst i
    have := M.last.1
    have := M.le (i:=4) (j:=m-1) (by omega) (by omega)
    change y+2≠_; omega
  by_cases E : i=m-3
  · have D := G (m-4) (by omega) (by omega)
    rw [show m-4+3=m-1 by omega] at D
    intro hit
    rw [show i=m-4+1 by omega,show q H m=q H (m-1+1) by rw [show m-1+1=m by omega]] at hit
    have K := (M.tight (i:=m-1) (j:=m-4) (by omega) (by omega) D hit).2
    have R := M.alternate (i:=m-4) (by omega) (by omega)
    have := M.second.1
    rw [K] at R
    change lastLen H m%3=_ at R; omega
  have := G i (by omega) u
  have := M.le (i:=i+3) (j:=m-1) (by omega) (by omega)
  have := M.last.1
  omega

theorem fourth : H 4<lastLen H m := by
  obtain ⟨a,c,d⟩ := M.range
  have := M.lagTime
  apply Nat.lt_of_not_ge
  intro l
  by_cases e : H 3+1<lastLen H m
  · exact M.four _ e l (.inl rfl)
  by_cases g : lastLen H m+3≤H 4
  · exact M.four _ (by omega) g (.inr rfl)
  have B := M.interval (i:=3) (by omega) a l
  change p+lastLen H m≤H (m-3)+H 3+1+H 4 at B
  have := M.sum
  omega
#print axioms fourth
end Model
end Binary.Seq
