import SeqMiddle
namespace Binary.Seq
open DoubleJump
variable {p m : Nat} {H b : Nat → Nat}
namespace Model
variable (M : Model p m H b)
include M

theorem pair {d : Nat} (l : 2≤d) (uD : d≤lastLen H m)
    (s : Word) (L : s.length+2≤d) :
    eval b s (d+2)≠eval b s (phase (d+2)) := by
  have D := M.data
  have A := M.options
  have K := M.sum
  have F := M.values
  have V := M.wCenter
  have U := M.wOne
  let v := w H b m
  let a := fun n => List.replicate n false
  intro e
  apply M.no
  refine ⟨a p ++ (v ++ (a (p+2) ++ (v ++ (a (p-d) ++ s)))),?_,eval b s (d+2),?_⟩
  · simp [v,a,M.lenW]; omega
  intro x hx
  let i := run x p
  have I : i<3 := by unfold i; rw [descend]; split <;> omega
  let j := run (eval b v i) (p+2)
  have J : j=1 ∨ j=(1+u H)%3 := by
    have := closed M.valid v (x:=i) (by omega)
    have R : j=(proj p b v i+2)%3 := by unfold j proj; rw [descend,if_neg (by omega)]; omega
    unfold v at R
    have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with E|E|E <;> rw [E] at R <;> omega
  simp only [a,app,descent]
  change eval b s (run (eval b (w H b m) j) (p-d))=_
  rcases J with q|q
  · rw [q,U,Adjacent.fall (by omega),show p+2-(p-d)=d+2 by omega]
  have R := M.wLow (x:=j) (by omega) (by omega)
  have X : proj p b (w H b m) j=2 := by
    have : proj p b (w H b m) j<3 := Nat.mod_lt _ (by decide)
    rcases A with E|E
    · rw [show j=2 by omega] at this ⊢; omega
    rw [show j=0 by omega] at this ⊢; omega
  have C : run (eval b (w H b m) j) (p-d)=phase (d+2) := by
    unfold proj at X
    rw [descend,if_neg (by omega),show phase (d+2)=(4+2*(d+2))%3 from if_neg (by omega)]
    omega
  rw [C,e]

theorem falling {i : Nat} (u : i+1<m) {x : Nat} (l : H i+3≤x) (r : x≤H (i+1)+2)
    (a : H i+3≤b x) : x≤b x+1 := by
  apply Classical.byContradiction
  intro e
  have Q := M.advance (i:=i) (by omega)
  have L := (M.peak i (by omega)).1
  have R := M.advance u
  have U := M.ub u
  have V := (M.peak (i+1) u).1
  obtain ⟨w,K,j,hj,E⟩ := climb (M.cover i (by omega)) (M.qBound (by omega))
    (x:=q H i) (by omega) (y:=x) (by omega) (by omega)
  let v := w ++ (jump b (b x-(H i+3)) ++ [true])
  have D : eval b v j=H (i+1+1)+2 := by
    unfold v
    rw [app,app,E,jumpEval,Adjacent.fall (by omega),show b x-(b x-(H i+3))=H i+3 by omega]
    exact R
  have := fence M.valid M.sync M.no (M.cover _ u) (by omega)
    (z:=H (i+1+1)+2) ⟨v,by simp [v,jump]; omega,j,hj,D⟩
  omega

theorem peakDrop {i : Nat} (u : i+1<m) (gap : H i+3≤H (i+1)) :
    b (H (i+1)+2)≤H i+2 ∨ (Binary.Seq.u H=1 ∧ b (H (i+1)+2)=H (i+1)+2) := by
  have P := M.gateAt u (H (i+1)+2) (by omega) (by rw [q]; omega)
  have := M.le (i:=i+1) (j:=m-1) (by omega) (by omega)
  have := M.last.1
  have := M.ub u
  have F := M.affine M.trans (i:=H (i+1)+2) (by omega) (by omega)
  have := M.options
  have := M.shift
  by_cases l : b (H (i+1)+2)≤H i+2
  · exact .inl l
  have := M.falling u (x:=H (i+1)+2) (by omega) (by omega) (by omega)
  rw [show phase (H (i+1)+2)=(4+2*(H (i+1)+2))%3 from if_neg (by omega),
    show phase (b (H (i+1)+2))=(4+2*b (H (i+1)+2))%3 from if_neg (by omega)] at F
  omega

theorem second : u H=1 ∧ b (H 2+2)=H 2+2 := by
  have := M.many
  have := M.even
  have := M.long
  have := M.options
  have := M.lt (i:=2) (j:=3) (by omega) (by omega)
  have := M.lt (i:=1) (j:=2) (by omega) (by omega)
  have := M.evenZero 1 (by omega) (by decide)
  change (H 2-H 1)%3=0 at this
  have gap : H 1+3≤H 2 := by omega
  rcases M.peakDrop (i:=1) (by omega) gap with drop|done
  · exfalso
    change b (H 2+2)≤H 1+2 at drop
    apply M.pair (d:=H 2) (by omega) (by omega) (jump b (H 1)) (by simp [jump]; omega)
    have E : phase (H 2+2)<3 := phlt _
    have V := (M.peak 0 (by omega)).2.2 (phase (H 2+2)) (by rw [M.start]; omega)
    change b (phase (H 2+2))≤H 1+2 at V
    have := M.le (i:=2) (j:=m-1) (by omega) (by omega)
    have := M.last.1
    have := M.ub (i:=2) (by omega)
    rw [jumpEval,jumpEval,descend,if_neg (by omega),descend,if_neg (by omega),
      M.law (H 2+2) (by omega) (by omega)]
  exact done
#print axioms second
end Model
end Binary.Seq
