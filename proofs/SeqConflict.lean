import SeqEnd
namespace Binary.Seq.Model
open DoubleJump
variable {p m : Nat} {H b : Nat → Nat} (M : Model p m H b)
include M

omit M in
theorem firstFull {r k : Nat} (l : r<k) (a : len H k=lastLen H m) :
    ∃ j, r<j ∧ j≤k ∧ len H j=lastLen H m ∧
      ∀ i, r<i → i<j → len H i≠lastLen H m := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : ∃ i, r<i ∧ i<k ∧ len H i=lastLen H m
    · obtain ⟨i,u,v,w⟩ := e
      obtain ⟨j,A,B,C,D⟩ := ih i v u w
      exact ⟨j,A,by omega,C,D⟩
    exact ⟨k,l,by omega,a,fun i u v w => e ⟨i,u,v,w⟩⟩

theorem cycleCost {x r : Nat} (l : x<3) (n : x≠1) (hr : 1≤r) (u : r<m)
    (a : H r<lastLen H m) (f : len H r=lastLen H m) :
    Reach b 0 (eval b (path H b (r+1)) x) := by
  have T := M.lag (i:=r) l n hr (by omega)
  have := M.qBound (i:=r) (by omega)
  have D : eval b (path H b (r+1)) x<3 := by
    rw [path,app,jumpEval,f,descend]; split <;> omega
  exact ⟨[],by simp,_,D,rfl⟩

theorem waste {x r j : Nat} (l : x<3) (n : x≠1) (hr : 0<r) (v : r<j) (u : j<m)
    (a : H r<lastLen H m) (f : len H r≠lastLen H m) (g : len H j=lastLen H m)
    (first : ∀ i, r<i → i<j → len H i≠lastLen H m) :
    Reach b (H r+H j-H (r+1)) (eval b (path H b (j+1)) x) := by
  have R := M.delay l n hr v (by omega)
  have T := M.lag (i:=j) l n (by omega) (by omega)
  have := M.qBound (i:=j) (by omega)
  let z := b (eval b (path H b j) x)
  rw [path,app,jumpEval,g]
  change Reach _ _ (run z _)
  by_cases low : z≤2
  · have D : run z (lastLen H m-1)<3 := by rw [descend]; split <;> omega
    exact ⟨[],by simp,_,D,rfl⟩
  obtain ⟨i,hi,A,B⟩ := M.locate (n:=j) (x:=z-2) (by omega) (by omega) (by unfold z at *; omega)
  have S : len H i<lastLen H m := by
    have := M.capLength i (by omega)
    by_cases e : i<r
    · have := M.le (i:=i+1) (j:=r) (by omega) (by omega)
      unfold len; omega
    by_cases e : i=r
    · subst i; omega
    have := first i (by omega) hi; omega
  have L : H i≤H r+H j-H (r+1) := by
    apply Nat.le_of_not_gt; intro e
    have := M.restrictReach R (i:=i) (by omega) e
    unfold z at A; omega
  have D : run z (lastLen H m-1)≤H i+2 := by
    unfold len at S; rw [descend]; split <;> omega
  obtain ⟨w,h,Y⟩ := reachable (M.cover i (by omega)) _ D
  exact ⟨w,by omega,Y⟩
#print axioms waste

theorem earlyFull {r j : Nat} (hr : r+1≤m-3) (a : H r<lastLen H m)
    (c : lastLen H m≤H (r+1)) (f : len H r=lastLen H m)
    (_v : r<j) (first : ∀ i, r<i → i<j → len H i≠lastLen H m) :
    H j<H (r+1)+H r := by
  have N := M.range
  have := M.crossing (by omega) a c
  obtain ⟨d,hd,E⟩ := M.hit _ (.inr rfl)
  obtain ⟨L,⟨x,hx,X⟩,_⟩ := M.peak r (by omega)
  have G := climb (M.cover r (by omega)) hx (by omega) (y:=lastLen H m+3+2) (by omega) (by omega)
  unfold len at f
  obtain ⟨i,V,U,K,W⟩ := M.serve G hd E (k:=r) (by omega) (by unfold len; omega)
  have := M.capLength i U
  have J : j≤i := by
    by_cases y : i<j
    · have := first i V y; unfold len at *; omega
    omega
  have := M.le J (by omega)
  omega

theorem conflict {r : Nat} (hr : r+1≤m-3) (a : H r<lastLen H m)
    (c : lastLen H m≤H (r+1)) : False := by
  obtain ⟨x,k,l,n,u,F,B,D⟩ := M.fullTarget hr a c
  have N := M.range
  have := M.fourth
  have := M.sum
  have P : 0<r := by
    by_cases e : r≤3
    · have := M.le (i:=r+1) (j:=4) (by omega) (by omega); omega
    omega
  have V : r≤k := by
    by_cases e : k<r
    · have := M.le (i:=k+1) (j:=r) (by omega) (by omega)
      unfold len at F; omega
    omega
  have L : H (m-1)≤H (r+1)+H k := by unfold len at F; omega
  have K : ∀ t, Reach b t (eval b (path H b (m-1)) x) → H k≤t := by
    intro t R
    exact Nat.le_of_not_gt (fun e => Nat.not_lt_of_ge (M.restrictReach R (by omega) e) D)
  by_cases f : len H r=lastLen H m
  · have R := M.cycleCost l n P (by omega) a f
    have J : ∃ j, r<j ∧ j≤m-1 ∧ len H j=lastLen H m ∧
        ∀ i, r<i → i<j → len H i≠lastLen H m :=
      firstFull (k:=m-1) (by omega) rfl
    obtain ⟨j,v,w,g,first⟩ := J
    have E := M.earlyFull hr a c f v first
    have A := M.extendPath R (k:=j) v (by omega)
    have U := M.restrictReach A (i:=r) (by omega) (by
      have := M.le (i:=r+1) (j:=j) v (by omega); omega)
    by_cases e : j=m-1
    · subst j
      have := M.le V (by omega); omega
    have C : eval b (path H b (j+1)) x<3 := by
      rw [path,app,jumpEval,g,descend]; split <;> omega
    have Y : Reach b 0 (eval b (path H b (j+1)) x) := ⟨[],by simp,_,C,rfl⟩
    have := K _ (M.extendPath Y (k:=m-1) (by omega) (by omega))
    have := M.lt (i:=r+1) (j:=j+1) (by omega) (by omega)
    have := M.lt (i:=0) (j:=k) (by omega) (by omega)
    omega
  have v : r<k := by by_cases e : r=k; subst k; omega; omega
  obtain ⟨j,A,W,G,T⟩ := firstFull v F
  have R := M.waste l n P A (by omega) a f G T
  have := K _ (M.extendPath R (k:=m-1) (by omega) (by omega))
  have := M.le (i:=r+1) (j:=j) A (by omega)
  have := M.lt (i:=0) (j:=k) (by omega) (by omega)
  unfold len at G
  omega
#print axioms conflict
end Binary.Seq.Model
