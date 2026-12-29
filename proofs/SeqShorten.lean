import SeqLag
namespace Binary.Seq
open DoubleJump
variable {p m : Nat} {H b : Nat → Nat}
namespace Model
variable (M : Model p m H b)
include M

theorem lagFour {i : Nat} (u : i≤m) :
    eval b (path H b (i+4)) 0≤H i+2 := by
  induction i with
  | zero =>
    have := M.range
    have R := M.alternate (i:=2) (by omega) (by decide)
    rw [M.second.1] at R
    have D : eval b (path H b 3) 0=2 := by
      rw [path,app,jumpEval,M.cycleTwo (by decide) (by decide)]
      change run (b 2) (len H 2-1)=2
      rw [M.two]; exact Two.cycle (by decide) (by omega)
    rw [show 0+4=4 by rfl,path,app,jumpEval,D,M.two,descend,if_neg (by omega)]
    omega
  | succ i ih => exact M.advanceBound (by omega) (ih (by omega))

theorem shortZero : middle H b m 0≤H (m-1)-1 := by
  have := M.range
  have := M.sum
  have := M.data
  have := M.lagTime
  have := M.second.1
  have E := (M.middleOther (i:=0) (by decide) (by decide)).2
  rw [M.ordinaryW (by decide) (by decide)] at E
  have G := M.lagFour (i:=m-4) (by omega)
  rw [show m-4+4=m by omega] at G
  have U : eval b (w H b m) 0≤H (m-3)+2 := by
    rw [w,app]
    have D := (M.peak (m-4) (by omega)).2.2 _ G
    rwa [show m-4+1=m-3 by omega] at D
  have V : middle H b m 0≤H (m-2)+2 := by
    have D := (M.peak (m-3) (by omega)).2.2 (run (eval b (w H b m) 0) (lastLen H m-1))
      (by rw [descend]; split <;> omega)
    rwa [show m-3+1=m-2 by omega] at D
  have := M.lt (i:=m-2) (j:=m-1) (by omega) (by omega)
  unfold phase at E; split at E <;> omega

theorem midPhase {x : Nat} (l : x<3) (n : x≠1) :
    (phase (run (eval b (w H b m) x) (lastLen H m-1))+p)%3=(x+2)%3 := by
  have := M.data
  have K := M.ordinaryW l n
  unfold proj at K
  rw [rotate]; omega

theorem shortTwo : middle H b m 2≤H (m-1)-1 := by
  have := M.range
  have := M.sum
  have := M.data
  have := M.lagTime
  have := M.even
  have := M.second.1
  have E := (M.middleOther (i:=2) (by decide) (by decide)).2
  rw [M.ordinaryW (by decide) (by decide)] at E
  let y := run (eval b (w H b m) 2) (lastLen H m-1)
  have P : (phase y+p)%3=1 := M.midPhase (x:=2) (by decide) (by decide)
  have K := M.penultimate (i:=m-2) (by omega) (by omega)
  have O := M.endLag (x:=2) (by decide) (by decide)
  have U := M.gateAt (i:=m-2) (by omega) y (by unfold y; rw [descend]; split <;> omega)
    (by intro e; rw [e] at P; omega)
  change middle H b m 2≤H (m-2)+2 at U
  have := M.lt (i:=m-2) (j:=m-1) (by omega) (by omega)
  have D := M.alternate (i:=m-2) (by omega) (by omega)
  unfold len at D; rw [show m-2+1=m-1 by omega] at D
  by_cases a : H (m-2)+1=H (m-1)
  · have L := M.lagTwo (i:=m-3) (x:=2) (by decide) (by decide) (by omega)
    rw [show m-3+2=m-1 by omega] at L
    have N : eval b (path H b (m-1)) 2≠q H (m-3) := by
      intro e
      have F := M.noPerfect (x:=2) (i:=m-3) (by decide) (by decide) (by omega)
        (by rwa [show m-3+2=m-1 by omega]) (j:=m-2) (by omega)
      rw [show (m-2)%2=0 by omega] at F
      unfold len at F
      rw [show m-2+1=m-1 by omega,M.start,show 0+1=1 by rfl] at F
      have := M.first; omega
    have A := M.gateAt (i:=m-3) (by omega) _ L N
    have B : eval b (path H b m) 2≤H (m-3)+2 := by
      conv => lhs; rw [show m=m-1+1 by omega,path,app,jumpEval,descend]
      split <;> omega
    have Q : (phase (q H (m-3))+p)%3=0 := by
      have J := M.evenZero (m-3) (by omega) (by omega)
      have I := M.alternate (i:=m-4) (by omega) (by omega)
      unfold len at J I
      rw [show m-3+1=m-2 by omega] at J
      rw [show m-4+1=m-3 by omega] at I
      have := M.lt (i:=m-4) (j:=m-3) (by omega) (by omega)
      have := M.lt (i:=m-3) (j:=m-2) (by omega) (by omega)
      rw [show q H (m-3)=H (m-4)+3 by
        have G := q.eq_2 H (m-4); rwa [show (m-4).succ=m-3 by omega] at G]
      unfold phase; split <;> omega
    have W : eval b (w H b m) 2≤H (m-3)+2 := by
      have V := M.ordinaryW (i:=2) (by decide) (by decide)
      unfold proj w at V
      rw [app] at V
      change (phase (b (eval b (path H b m) 2))+p)%3=2 at V
      rw [M.identity (by omega) (by rw [M.last.1]; omega)] at V
      rw [w,app]
      exact M.gateAt (by omega) _ B (by intro e; rw [e] at V; omega)
    have G := M.gateAt (i:=m-3) (by omega) y (by unfold y; rw [descend]; split <;> omega)
      (by intro e; rw [e] at P; omega)
    change b y≤_; omega
  omega
#print axioms shortTwo
end Model
end Binary.Seq
