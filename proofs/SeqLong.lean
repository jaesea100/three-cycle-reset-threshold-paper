import SeqTiming
namespace Binary.Seq
open DoubleJump
variable {p m : Nat} {H b : Nat → Nat}
namespace Model
variable (M : Model p m H b)
include M

theorem ordinaryW {i : Nat} (l : i<3) (n : i≠1) :
    proj p b (w H b m) i=i := by
  have := M.ordinary (x:=i) (by omega) (by rw [show phase i=i from if_pos (by omega)]; exact n) (M.early l)
  rw [show phase i=i from if_pos (by omega)] at this
  have := M.second.1
  have : proj p b (w H b m) i<3 := Nat.mod_lt _ (by decide)
  omega

theorem smallImage (big : H (m-1)<lastLen H m) {i : Nat} (l : i<3) (n : i≠1) :
    eval b (w H b m) i=b ((i+2*p)%3) := by
  have := M.many
  have L := M.lag l n (i:=m-1) (by omega) (by omega)
  have := M.qBound (i:=m-1) (by omega)
  have U : eval b (path H b m) i≤2 := by
    have D : m=m-1+1 := by omega
    rw [D,path,app,jumpEval]
    unfold lastLen at big
    rw [descend,if_neg (by omega)]; omega
  have E := M.ordinaryW l n
  have := M.last.1
  have V := M.identity (i:=eval b (path H b m) i) (by omega) (by omega)
  unfold proj w at E
  rw [app] at E
  change (phase (b (eval b (path H b m) i))+p)%3=i at E
  rw [V,show phase (eval b (path H b m) i)=eval b (path H b m) i from if_pos U] at E
  rw [w,app,show eval b (path H b m) i=(i+2*p)%3 by omega]; rfl

theorem positiveResidue (big : H (m-1)<lastLen H m) (r : p%3≠0) : False := by
  have := M.many
  have := M.data
  have := M.sum
  have := M.lagTime
  have := M.second.1
  have R : H 1%3=1 := M.second.1
  have := M.first.1
  have := M.lt (i:=1) (j:=m-1) (by have := M.even; omega) (by omega)
  let d := p%3
  have D : d=1 ∨ d=2 := by unfold d; omega
  let A := fun k => List.replicate k false
  let v := w H b m
  apply M.endWord (A p ++ (v ++ (A (lastLen H m-1) ++ ([true] ++ (A d ++ v)))))
  · simp [A,v,M.lenW]; omega
  intro x hx
  simp only [A,app,descent]
  let i := run x p
  have L : i<3 := by unfold i; rw [descend]; split <;> omega
  change proj p b (w H b m) (run (middle H b m i) d)=2
  by_cases e : i=1
  · rw [e,M.middleOne,Adjacent.fall (by omega)]
    apply M.target (by omega) (by unfold d phase; split <;> omega)
    exact ⟨_,M.peakReach (d:=d) (by omega),by omega⟩
  have K : middle H b m i≤H 1+2 := by
    unfold middle
    rw [M.smallImage big L e]
    have C := (M.peak 0 (by omega)).2.2
    rw [M.start] at C
    change ∀ y≤0+2, b y≤H 1+2 at C
    apply C
    have := C ((i+2*p)%3) (by omega)
    rw [descend,if_neg (by omega)]; omega
  have G := (M.middleOther L e).2
  rw [M.ordinaryW L e] at G
  let z := run (middle H b m i) d
  have Z : z≤H 1+1 := by unfold z; rw [descend]; split <;> omega
  have P : phase z=(i+2)%3 := by unfold z d; rw [rotate]; omega
  by_cases c : i=0
  · have N := M.le (i:=1) (j:=3) (by omega) (by omega)
    have B := M.avoidThird (x:=z) (by omega) (by omega)
    have := M.ordinary (x:=z) (by omega) (by omega) B
    have : proj p b (w H b m) z<3 := Nat.mod_lt _ (by decide)
    change proj p b (w H b m) z=2; omega
  have Q : middle H b m i≤2 := by
    unfold middle
    rw [M.smallImage big L e]
    have E : i=2 := by omega
    by_cases g : p%3=1
    · rw [show (i+2*p)%3=1 by omega,M.one,Adjacent.land (by omega) (by omega),
        show (4+2*(H 1+2)+(lastLen H m-1))%3=0 by omega,M.zero]; omega
    rw [show (i+2*p)%3=0 by omega,M.zero,Two.cycle (x:=0) (y:=2) (by decide) (by omega),M.two]; omega
  have Y : z=1 := by
    have := cap (middle H b m i) d
    have J : z≤2 := by unfold z; omega
    rw [show phase z=z from if_pos J] at P; omega
  change proj p b (w H b m) z=2
  rw [Y,M.wCenter]

theorem zeroResidue (big : H (m-1)<lastLen H m) (r : p%3=0) : False := by
  have := M.many
  have := M.data
  have := M.sum
  have := M.second.1
  have D := M.last.1
  let v := w H b m
  let A := fun k => List.replicate k false
  have top : proj p b v (p+1)=0 := by
    have V : Avoid H b m (p+1) := by
      intro i hi
      have := M.le (i:=i) (j:=m-1) (by omega) (by omega)
      rw [show p+1=p+2-1 by omega]
      exact M.time (M.peakReach (d:=1) (by omega)) (by omega) (by omega)
    have F : phase (p+1)=0 := by unfold phase; split <;> omega
    have := M.ordinary (by omega) (by omega) V
    have : proj p b (w H b m) (p+1)<3 := Nat.mod_lt _ (by decide)
    unfold v; omega
  apply M.endWord (A p ++ (v ++ (A 1 ++ (v ++ (A (lastLen H m-1) ++ [true])))))
  · simp [A,v,M.lenW]; have := M.lagTime; omega
  intro x hx
  let i := run x p
  have L : i<3 := by unfold i; rw [descend]; split <;> omega
  let y := eval b v (run (eval b v i) 1)
  have Y : y=p+2 ∨ (phase y+p)%3=0 := by
    unfold y v
    by_cases e : i=1
    · right
      rw [e,M.wOne,Adjacent.fall (by omega),show p+2-1=p+1 by omega]; exact top
    rw [M.smallImage big L e,show (i+2*p)%3=i by omega]
    by_cases c : i=0
    · left
      rw [c,M.zero,show run 0 1=1 by decide,M.wOne]
    right
    rw [show i=2 by omega,M.two,show run 2 1=0 by decide]
    exact M.ordinaryW (by decide) (by decide)
  simp only [A,app,descent]
  change (phase (b (run y (lastLen H m-1)))+p)%3=2
  have U : y<p+3 := closed M.valid v (by
    have := closed M.valid v (x:=i) (by omega)
    have := cap (eval b v i) 1; omega)
  rcases Y with e|e
  · rw [e,Adjacent.fall (by omega),show p+2-(lastLen H m-1)=q H m by omega,M.defect.2]
    unfold phase; split <;> omega
  have N : y≠p+2 := by intro a; rw [a] at e; unfold phase at e; split at e <;> omega
  have Q : run y (lastLen H m-1)≤H (m-1)+2 := by rw [descend]; split <;> omega
  rw [M.identity (by omega) (by omega),rotate]; omega

theorem range : H 3<lastLen H m ∧ lastLen H m≤H (m-3) ∧ 8≤m := by
  have := M.long
  have := M.second.1
  have := M.many
  by_cases e : H (m-1)<lastLen H m
  · by_cases r : p%3=0
    · exact False.elim (M.zeroResidue e r)
    exact False.elim (M.positiveResidue e r)
  have := M.late (by omega)
  have := M.even
  by_cases k : 8≤m
  · omega
  have := M.le (i:=m-3) (j:=3) (by omega) (by omega)
  omega
#print axioms range
end Model
end Binary.Seq
