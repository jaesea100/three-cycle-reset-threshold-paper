import SeqCross
namespace Binary.Seq.Model
open DoubleJump
variable {p m : Nat} {H b : Nat → Nat} (M : Model p m H b)
include M

theorem locate {x n : Nat} (u : n≤m) (l : 0<x) (h : x≤H n) :
    ∃ i, i<n ∧ H i<x ∧ x≤H (i+1) := by
  induction n with
  | zero => have := M.start; omega
  | succ n ih =>
    by_cases e : H n<x
    · exact ⟨n,by omega,e,h⟩
    obtain ⟨i,a,c,d⟩ := ih (by omega) (by omega)
    exact ⟨i,by omega,c,d⟩

theorem extendPath {x t j k : Nat} (R : Reach b t (eval b (path H b j) x)) (u : j≤k) (h : k≤m)
    :
    Reach b (t+H k-H j) (eval b (path H b k) x) := by
  induction k with
  | zero =>
    rw [show j=0 by omega] at R ⊢
    rwa [Nat.add_sub_cancel]
  | succ k ih =>
    by_cases a : j=k+1
    · rw [a] at R ⊢; rwa [Nat.add_sub_cancel]
    obtain ⟨v,hv,c,hc,E⟩ := ih (by omega) (by omega)
    have := M.le (i:=j) (j:=k) (by omega) (by omega)
    have := (M.peak k (by omega)).1
    refine ⟨v ++ jump b (len H k-1),by simp [jump,len]; omega,c,hc,?_⟩
    rw [path,app,app,E]

theorem serve {x t k d : Nat} (R : Reach b t x) (u : d≤m-3)
    (E : eval b (path H b d) x=q H m) (a : k<m-1)
    (w : t<lastLen H m+len H k) :
    ∃ i, k<i ∧ i<m ∧ len H k≤len H i ∧ H i≤t+H k := by
  have N := M.range
  have := M.sum
  have U := M.le (i:=k+1) (j:=m-1) (by omega) (by omega)
  have V := M.le (i:=d) (j:=m-1) (by omega) (by omega)
  have L := (M.peak k (by omega)).1
  have W : t+H k< p := by unfold len at w; omega
  have D : k<d := by
    by_cases e : d≤k
    · have := M.le e (by omega)
      exact False.elim (M.time R (by omega) (by omega) E)
    omega
  have B : Reach b (t+H k) (eval b (path H b k) x) := by
    have C := M.extendPath (j:=0) (k:=k) (x:=x) R (by omega) (by omega)
    rwa [M.start,Nat.sub_zero] at C
  obtain ⟨i,hi,s,g⟩ := M.locate (n:=m) (x:=t+H k+1) (by omega) (by omega)
    (by rw [M.stop]; omega)
  have bad (j : Nat) (hj : j<m) (v : H j≤t+H k ∨ j=k+1)
      (low : eval b (path H b (k+1)) x≤H j+2) : False := by
    have C := M.extendPath (x:=x) (j:=k+1) (k:=d)
      (reachable (M.cover j hj) _ low) (by omega) (by omega)
    rw [E] at C
    have := M.le (i:=k+1) (j:=d) (by omega) (by omega)
    have := M.time C (i:=0) (by omega) (by have := M.start; have := M.data; rcases v with v|rfl <;> unfold len at w <;> omega)
    exact this rfl
  have T : b (eval b (path H b k) x)≤H (i+1)+2 := by
    by_cases h : i+1=m
    · rw [h,M.stop]
      have := closed M.valid (path H b k) (x:=x) (by
        obtain ⟨v,_,c,hc,F⟩ := R
        rw [← F]; exact closed M.valid v (by omega))
      exact Nat.le_of_lt_succ (M.valid _ this)
    apply fence M.valid M.sync M.no (M.cover (i+1) (by omega))
      (Nat.le_of_lt (M.ub (by omega)))
    obtain ⟨v,hv,c,hc,F⟩ := B
    exact ⟨v++[true],by simp; omega,c,hc,by rw [app,F]; rfl⟩
  have A : k<i := by
    by_cases y : i≤k
    · have := M.le (i:=i+1) (j:=k+1) (by omega) (by omega)
      apply False.elim (bad (k+1) (by omega) (.inr rfl) _)
      rw [path,app,jumpEval,descend]; split <;> omega
    omega
  refine ⟨i,A,hi,?_,by omega⟩
  apply Nat.le_of_not_gt
  intro e
  apply bad i hi (.inl (by omega))
  rw [path,app,jumpEval,descend]; unfold len at *; split <;> omega
#print axioms serve

theorem hit (x : Nat) (o : x=lastLen H m ∨ x=lastLen H m+3) :
    ∃ d, d≤m-3 ∧ eval b (path H b d) (x+2)=q H m := by
  apply Classical.byContradiction
  intro e
  exact M.threeMore x o (fun i u E => e ⟨i,u,E⟩)

theorem region :
    ∃ r, r+1≤m-3 ∧ H r<lastLen H m ∧ lastLen H m≤H (r+1) := by
  obtain ⟨_,a,_⟩ := M.range
  obtain ⟨r,h,c,d⟩ := M.locate (by omega) (by have := M.data; omega) a
  exact ⟨r,h,c,d⟩

theorem capLength (k : Nat) (u : k<m) : len H k≤lastLen H m := by
  obtain ⟨r,hr,A,B⟩ := M.region
  obtain ⟨d,hd,E⟩ := M.hit _ (.inl rfl)
  have N := M.range
  have R := reachable (M.cover (r+1) (by omega)) (lastLen H m+2) (by omega)
  suffices S : ∀ n i, i<m → m-i≤n → len H r≤len H i → len H i≤lastLen H m by
    have G := S m r (by omega) (by omega) (by omega)
    by_cases e : len H r≤len H k
    · exact S m k u (by omega) e
    omega
  intro n
  induction n with
  | zero => intro i a c; omega
  | succ n ih =>
    intro i a c h
    by_cases e : i=m-1
    · rw [e]; exact Nat.le_refl _
    by_cases low : i<r
    · have := M.le (i:=i+1) (j:=r) (by omega) (by omega)
      unfold len; omega
    obtain ⟨j,l,g,v,_⟩ := M.serve R hd E (k:=i) (by omega) (by unfold len at *; omega)
    exact Nat.le_trans v (ih j g (by omega) (by omega))
#print axioms capLength
end Binary.Seq.Model
