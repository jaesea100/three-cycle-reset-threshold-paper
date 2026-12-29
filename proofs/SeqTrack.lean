import SeqPhase
namespace Binary.Seq
open DoubleJump
variable {p m : Nat} {H b : Nat → Nat}

def Avoid (H b : Nat → Nat) (m x : Nat) := ∀ i<m, eval b (path H b i) x≠q H m

namespace Model
variable (M : Model p m H b)
include M

theorem early {c : Nat} (l : c<3) : Avoid H b m c := by
  intro i hi E
  have U := M.ub hi
  apply M.defect.1
  apply lawAt M.valid M.no (path H b i) (by rw [M.length (by omega)]; omega) _ ⟨c,l,E⟩
  intro j hj ne
  exact M.law _ (by have := closed M.valid (path H b i) (x:=j) (by omega); omega) ne

theorem phaseAlong {e x : Nat} (S : IsSign b e) (u : x≤p+2)
    {i : Nat} (hi : i≤m) (avoid : ∀ j<i, eval b (path H b j) x≠q H m) :
    (phase (eval b (path H b i) x) + (if i%2=0 then 1 else e))%3 =
    (phase (q H i) + (if i%2=0 then 1 else e)*phase x)%3 := by
  induction i with
  | zero =>
    change (phase x + 1)%3=(1+1*phase x)%3
    omega
  | succ i ih =>
    have D := ih (by omega) (fun j l => avoid j (by omega))
    have U := closed M.valid (path H b i) (x:=x) (by omega)
    have V := M.qlt (i:=i) (by omega)
    have := M.qBound (i:=m) (by omega)
    rw [M.stop] at this
    have X := M.affine S (i:=eval b (path H b i) x) (by omega) (avoid i (by omega))
    have Y := M.affine S (i:=q H i) (by omega) (by omega)
    rw [← M.track hi,path,app,app,jumpEval,jumpEval,M.track (by omega),rotate,rotate,X,Y]
    rcases S.1 with rfl|rfl <;> (repeat' split at *) <;> omega

theorem avoidsEnd {e x : Nat} (S : IsSign b e) (u : x≤p+2) (n : phase x≠1)
    (avoid : Avoid H b m x) : eval b (path H b m) x≠q H m := by
  have D := M.phaseAlong S u (Nat.le_refl _) avoid
  rw [if_pos M.even] at D
  have := phlt x
  intro E; rw [E] at D; omega

theorem projection {e x : Nat} (S : IsSign b e) (u : x≤p+2) (n : phase x≠1)
    (avoid : Avoid H b m x) :
    (proj p b (w H b m) x+e)%3 =
      (phase (b (phase (q H m)))+p+e*phase x)%3 := by
  have D := M.phaseAlong S u (Nat.le_refl _) avoid
  rw [if_pos M.even] at D
  have := closed M.valid (path H b m) (x:=x) (by omega)
  unfold proj w
  rw [app]
  change ((phase (b (eval b (path H b m) x))+p)%3+e)%3=_
  rw [M.affine S (by omega) (M.avoidsEnd S u n avoid),S.2 _ (phlt _)]
  rcases S.1 with rfl|rfl <;> omega

theorem wLow {x : Nat} (l : x<3) (n : x≠1) :
    eval b (w H b m) x≤H (m-1)+2 := by
  have := M.many
  rw [w,app]
  have := M.lag l n (i:=m) (by omega) (by omega)
  rw [M.last.1] at this
  exact Nat.le_of_lt_succ this

theorem wOne : eval b (w H b m) 1=p+2 := by
  rw [w,app,M.track (by omega)]; exact M.defect.2

theorem lenW : (w H b m).length=p+1 := by simp [w,M.length (Nat.le_refl _),M.stop]

theorem unequalEnd {i : Nat} (u : i+1<m) (x : Nat) (a : x≤H (i+1)+2)
    (diff : len H i≠len H (i+1)) :
    run (b x) (len H i-1)≠q H (i+2) := by
  have P := (M.peak (i+1) u).1
  have A := (M.peak i (by omega)).1
  rw [q,descend]
  by_cases e : x=q H (i+1)
  · rw [e,M.advance u]
    unfold len at *; split <;> omega
  have := M.gateAt u x a e
  split <;> omega

theorem lagFrom {x k : Nat} (l : eval b (path H b k) x≤H (k+1)+2)
    {i : Nat} (a : k≤i) (u : i<m) : eval b (path H b i) x≤H (i+1)+2 := by
  induction i with
  | zero =>
    have : k=0 := by omega
    subst k; exact l
  | succ i ih =>
    by_cases e : k=i+1
    · subst k; exact l
    have := (M.peak (i+1) u).2.2 _ (ih (by omega) (by omega))
    rw [path,app,jumpEval]
    have := cap (b (eval b (path H b i) x)) (len H i-1); omega

theorem lateAvoid {x k : Nat} (l : eval b (path H b k) x≤H (k+1)+2)
    (start : k≤m-2) (early : ∀ i<k, eval b (path H b i) x≠q H m) :
    Avoid H b m x := by
  intro i u
  by_cases e : i<k
  · exact early i e
  have := M.many
  by_cases last : i=m-1
  · subst i
    have D : len H (m-2)≠len H (m-2+1) := by
      rw [show m-2+1=m-1 by omega]
      have := M.lastLength; have := M.finalNonzero; omega
    have G := M.unequalEnd (i:=m-2) (by omega) _ (M.lagFrom l start (by omega)) D
    rw [show m-2+2=m by omega] at G
    rw [show m-1=m-2+1 by omega,path,app,jumpEval]; exact G
  have := M.lagFrom l (i:=i) (by omega) u
  have := M.le (i:=i+1) (j:=m-1) (by omega) (by omega)
  have := M.last.1
  omega

theorem fourAvoid (sign2 : IsSign b 2) : Avoid H b m 4 := by
  have := M.many
  have := M.even
  have Z := M.start
  have A := M.lt (i:=0) (j:=1) (by omega) (by omega)
  have B := M.lt (i:=1) (j:=2) (by omega) (by omega)
  have C := M.lt (i:=2) (j:=3) (by omega) (by omega)
  by_cases h : 2≤H 1
  · exact M.lateAvoid (k:=0) (by change 4≤H 1+2; omega) (by omega) (by intro i l; omega)
  have Q : q H 2=4 := by rw [q]; change H 1+3=4; omega
  have R := M.advance (i:=2) (by omega)
  rw [Q] at R
  change b 4=H 3+2 at R
  have W : eval b (path H b 1) 4=H 3+2 := by
    rw [path,app,jumpEval,show len H 0-1=0 by unfold len; change H 1-H 0-1=0; omega,run]
    exact R
  have D : len H 2≥2 := by
    have K := M.recurrence sign2 (i:=0) (by omega)
    have L : len H 0=1 := by change H 1-H 0=1; omega
    rw [L,show 0+2=2 by rfl] at K
    omega
  change H 3-H 2≥2 at D
  have N : H 3+2≠q H 3 := by rw [q]; change H 3+2≠H 2+3; omega
  have U := M.gateAt (i:=3) (by omega) (H 3+2) (by omega) N
  apply M.lateAvoid (k:=2) _ (by omega)
  · intro i l
    have := M.qlt (i:=3) (by omega)
    have E : H 3≤H (m-1) := M.le (by omega) (by omega)
    have := M.last.1
    have : i=0 ∨ i=1 := by omega
    rcases this with rfl|rfl
    · change 4≠_; omega
    rw [W]; omega
  rw [path,app,jumpEval,W]
  have := cap (b (H 3+2)) (len H 1-1)
  change _≤H 3+2; omega

theorem lowMax {i : Nat} (u : i<3) (n : i≠1) : eval b (w H b m) i≤p-1 := by
  have L := M.lastLength
  unfold len at L
  rw [show m-1+1=m by have := M.many; omega,M.stop] at L
  have := M.wLow u n; omega

theorem wCenter : proj p b (w H b m) 1=2 := by
  unfold proj; rw [M.wOne]; unfold phase; split <;> omega

theorem reflect (S : IsSign b 2) : False := by
  have := M.size
  have P := M.pattern
  have F := M.wCenter
  have A := M.projection S (x:=0) (by omega) (by decide) (M.early (by decide))
  have B := M.projection S (x:=2) (by omega) (by decide) (M.early (by decide))
  have C := M.projection S (x:=4) (by omega) (by decide) (M.fourAvoid S)
  rw [show phase 0=0 by decide] at A
  rw [show phase 2=2 by decide] at B
  rw [show phase 4=0 by decide] at C
  have U : proj p b (w H b m) 4<3 := Nat.mod_lt _ (by decide)
  unfold Pattern at P
  have X : proj p b (w H b m) 0=2 := by omega
  have Y : proj p b (w H b m) 2=0 := by omega
  have Z : proj p b (w H b m) 4=2 := by omega
  let v := w H b m
  let a := fun j => List.replicate j false
  apply M.no
  refine ⟨a p ++ (v ++ (a (p-2) ++ (v ++ a p))),?_,2,?_⟩
  · simp [a,v,M.lenW]; omega
  intro x hx
  simp only [a,app,descent]
  let i := run (eval b v (run x p)) (p-2)
  have E : i=0 ∨ i=1 ∨ i=4 := by
    have D : run x p=0 ∨ run x p=1 ∨ run x p=2 := by rw [descend]; split <;> omega
    have := M.lowMax (i:=0) (by decide) (by decide)
    have := M.lowMax (i:=2) (by decide) (by decide)
    unfold i v
    unfold proj at X Y
    rcases D with e|e|e
    · rw [e,descend,if_neg (by omega)]; omega
    · rw [e,M.wOne,Adjacent.fall (by omega)]; omega
    rw [e,descend,if_neg (by omega)]; omega
  change run (eval b v i) p=2
  have := closed M.valid v (x:=i) (by omega)
  rw [descend,if_neg (by omega)]
  change proj p b (w H b m) i=2
  rcases E with e|e|e <;> rw [e] <;> assumption
#print axioms reflect
end Model
end Binary.Seq
