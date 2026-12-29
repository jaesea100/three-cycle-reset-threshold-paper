import SeqBound
namespace Binary.Seq
open DoubleJump
variable {p m : Nat} {H b : Nat → Nat}
namespace Model
variable (M : Model p m H b)
include M

theorem advanceBound {i j x : Nat} (a : i<m) (l : eval b (path H b j) x≤H i+2) :
    eval b (path H b (j+1)) x≤H (i+1)+2 := by
  have := (M.peak i a).2.2 _ l
  rw [path,app,jumpEval]
  have := cap (b (eval b (path H b j) x)) (len H j-1); omega

theorem tight {i j x : Nat} (a : i<m) (u : j<m) (l : eval b (path H b j) x≤H i+2)
    (E : eval b (path H b (j+1)) x=q H (i+1)) :
    eval b (path H b j) x=q H i ∧ len H j=len H i := by
  have := (M.peak i a).1
  have := (M.peak j u).1
  rw [path,app,jumpEval,q,descend] at E
  by_cases e : eval b (path H b j) x=q H i
  · refine ⟨e,?_⟩
    rw [e,M.advance a] at E
    unfold len at *; split at E <;> omega
  have := M.gateAt a _ l e
  split at E <;> omega

theorem cycleTwo {x : Nat} (l : x<3) (n : x≠1) :
    eval b (path H b 2) x=(x+2)%3 := by
  have := M.range
  have A := M.evenZero 1 (by omega) (by decide)
  have D : len H 0%3=1 := by rw [M.alternate (by omega) (by decide),M.second.1]
  have E : 0<len H 0 := by have := (M.peak 0 (by omega)).1; unfold len; omega
  have F : 0<len H 1 := by have := (M.peak 1 (by omega)).1; unfold len; omega
  have B : b x=x := by
    have : x=0 ∨ x=2 := by omega
    rcases this with rfl|rfl
    · exact M.zero
    exact M.two
  have G : eval b (path H b 1) x=x := by
    rw [path,app,jumpEval]
    change run (b x) (len H 0-1)=x
    rw [B]; exact Two.cycle (by omega) (by omega)
  rw [path,app,jumpEval,G,B]
  exact Two.cycle (by omega) (by omega)

theorem lagTwo {x i : Nat} (l : x<3) (n : x≠1) (u : i≤m) :
    eval b (path H b (i+2)) x≤H i+2 := by
  induction i with
  | zero => rw [show 0+2=2 by rfl,M.cycleTwo l n]; omega
  | succ i ih => exact M.advanceBound (by omega) (ih (by omega))

theorem exactTwo {x i : Nat} (l : x<3) (n : x≠1) (u : i+2≤m)
    (e : eval b (path H b (i+2)) x=q H i) {j : Nat} (jlt : j<i) :
    len H (j+2)=len H j := by
  induction i with
  | zero => omega
  | succ i ih =>
    obtain ⟨P,L⟩ := M.tight (i:=i) (j:=i+2) (by omega) (by omega)
      (M.lagTwo l n (by omega)) e
    by_cases k : j=i
    · subst j; exact L
    exact ih (by omega) P (by omega)

theorem noPerfect {x i : Nat} (l : x<3) (n : x≠1) (u : i+2≤m)
    (e : eval b (path H b (i+2)) x=q H i) {j : Nat} (a : j≤i+1) :
    len H j=len H (j%2) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 | 1 => rfl
    | k+2 =>
      rw [M.exactTwo l n u e (j:=k) (by omega),Nat.add_mod_right]
      exact ih k (by omega) (by omega)

theorem endLag {x : Nat} (l : x<3) (n : x≠1) :
    eval b (w H b m) x≤H (m-2)+2 := by
  have := M.range
  have := M.even
  have G := M.lagTwo (i:=m-2) l n (by omega)
  rw [show m-2+2=m by omega] at G
  rw [w,app]
  apply M.gateAt (by omega) _ G
  intro E
  have e := M.noPerfect (i:=m-2) l n (by omega) (by rwa [show m-2+2=m by omega])
    (j:=m-1) (by omega)
  rw [show (m-1)%2=1 by omega] at e
  change lastLen H m=H (1+1)-H 1 at e
  have := M.lt (i:=1+1) (j:=3) (by decide) (by omega)
  omega
#print axioms endLag
end Model
end Binary.Seq
