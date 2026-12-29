import SeqTall
namespace Binary.Seq.Model
open DoubleJump
variable {p m : Nat} {H b : Nat → Nat} (M : Model p m H b)
include M

theorem pairMod (i : Nat) (a : i+1<m) : (len H i+len H (i+1))%3=1 := by
  have := M.second.1
  by_cases e : i%2=0
  · have := M.alternate (i:=i) (by omega) e
    have := M.evenZero (i+1) a (by omega)
    omega
  have := M.evenZero i (by omega) (by omega)
  have := M.alternate a (by omega)
  omega

def stretch (b : Nat → Nat) (l x : Nat) := b (run x (l-1))

theorem dropShort {i y : Nat} (u : i+1<m) (s : len H i<lastLen H m)
    (h : y≤H (i+1)+2) : stretch b (lastLen H m) y≤H (i+1)+2 := by
  unfold stretch
  have G : run y (lastLen H m-1)≤H i+2 := by
    unfold len at s
    rw [descend]; split <;> omega
  exact (M.peak i (by omega)).2.2 _ G

theorem below {i y : Nat} (u : i+1<m) (s : len H i<lastLen H m)
    (h : y≤H (i+1)+2) :
    stretch b (lastLen H m) (stretch b (lastLen H m) y)≤H (i+1)+2 :=
  M.dropShort u s (M.dropShort u s h)

theorem finalJump {i y : Nat} (u : i+2<m) (s : len H (i+1)<lastLen H m)
    (h : y≤H (i+2)+2)
    (high : H (i+1)+2<stretch b (lastLen H m) (stretch b (lastLen H m) y)) :
    len H i=lastLen H m := by
  have := M.data
  have := M.pairMod i (by omega)
  have := M.capLength i (by omega)
  have G : run y (lastLen H m-1)≤H (i+1)+2 := by
    change H (i+1+1)-H (i+1)<_ at s
    change y≤H (i+1+1)+2 at h
    rw [descend]; split <;> omega
  let z := stretch b (lastLen H m) y
  have D : z≤H (i+1+1)+2 := (M.peak (i+1) (by omega)).2.2 _ G
  have F : run z (lastLen H m-1)≤H (i+1)+2 := by
    unfold len at s; rw [descend]; split <;> omega
  have E : run z (lastLen H m-1)=q H (i+1) := by
    apply Classical.byContradiction
    intro n
    exact Nat.not_lt_of_ge (M.gateAt (by omega) _ F n) high
  rw [q,descend] at E
  by_cases e : run y (lastLen H m-1)=q H (i+1)
  · have Z : z=H (i+1+1)+2 := by unfold z stretch; rw [e,M.advance (by omega)]
    unfold len at *
    split at E <;> omega
  have Z : z≤H (i+1)+2 := M.gateAt (by omega) _ G e
  unfold len at *
  split at E <;> omega
#print axioms finalJump

theorem lastFull {r k : Nat} (hr : r+1≤m-3) (a : H r<lastLen H m)
    (c : lastLen H m≤H (r+1)) (u : k+2<m)
    (f : len H k=lastLen H m) (s : len H (k+1)<lastLen H m)
    (big : p<H (r+1)+H (k+2)) : p≤H (r+1)+H (k+1) := by
  have N := M.range
  have := M.sum
  have := M.capLength r (by omega)
  obtain ⟨d,hd,E⟩ := M.hit _ (.inl rfl)
  have R := reachable (M.cover (r+1) (by omega)) (lastLen H m+2) (by omega)
  obtain ⟨j,l,g,v,w⟩ := M.serve R hd E (k:=k) (by omega) (by unfold len at *; omega)
  by_cases e : j=k+1
  · subst j; omega
  by_cases e : j=m-1
  · subst j; unfold len at *; omega
  have := M.le (i:=k+2) (j:=j) (by omega) (by omega)
  have := M.le (i:=j+1) (j:=m-1) (by omega) (by omega)
  unfold len at *; omega

theorem mustEnter {k y : Nat} (u : k+1<m) (f : len H (k+1)=lastLen H m)
    (high : H (k+1)+2<stretch b (lastLen H m) (stretch b (lastLen H m) y)) :
    H (k+1)+2<y := by
  have := M.pairMod k u
  have := M.data
  have := M.capLength k (by omega)
  exact Nat.lt_of_not_ge (fun h => Nat.not_lt_of_ge (M.below u (by omega) h) high)

theorem finishIndex {r i y : Nat} (hr : r+1≤m-3) (a : H r<lastLen H m)
    (c : lastLen H m≤H (r+1)) (u : i+3<m)
    (big : p<H (r+1)+H (i+3)) (h : y≤H (i+3)+2)
    (high : H (i+2)+2<stretch b (lastLen H m) (stretch b (lastLen H m) y)) :
    ∃ k, k<m-1 ∧ len H k=lastLen H m ∧ p≤H (r+1)+H (k+1) ∧ H k+2<y := by
  have := M.capLength (i+2) (by omega)
  by_cases e : len H (i+2)=lastLen H m
  · exact ⟨i+2,by omega,e,Nat.le_of_lt big,M.mustEnter (k:=i+1) (by omega) e high⟩
  have S : len H (i+2)<lastLen H m := by omega
  have F := M.finalJump (i:=i+1) (by omega) S h high
  have := M.lt (i:=i+1) (j:=i+2) (by omega) (by omega)
  exact ⟨i+1,by omega,F,M.lastFull hr a c (k:=i+1) (by omega) F S big,
    M.mustEnter (k:=i) (by omega) F (by omega)⟩
#print axioms finishIndex

theorem fullTarget {r : Nat} (hr : r+1≤m-3) (a : H r<lastLen H m)
    (c : lastLen H m≤H (r+1)) :
    ∃ x k, x<3 ∧ x≠1 ∧ k<m-1 ∧ len H k=lastLen H m ∧ p≤H (r+1)+H (k+1) ∧
      H k+2<b (eval b (path H b (m-1)) x) := by
  obtain ⟨x,l,n,g,s⟩ := M.tall hr a c
  have N := M.range
  have := M.sum
  have := M.lagTime
  have := M.le hr (by omega)
  have := M.fourth
  have P : 4<r+1 := by
    by_cases e : r+1≤4
    · have := M.le e (by omega); omega
    omega
  obtain ⟨j,hj,A,B⟩ := M.locate (n:=m-1) (x:=middle H b m x-2) (by omega) (by omega) (by omega)
  have J : 2≤j := by
    by_cases e : j+1≤r
    · have := M.le e (by omega); omega
    omega
  have D := M.delay (k:=m-1) l n (r:=r) (by omega) (by omega) (by omega)
  have T := M.restrictReach D (i:=j+1) (by omega) (by omega)
  have E : middle H b m x=stretch b (lastLen H m)
      (stretch b (lastLen H m) (b (eval b (path H b (m-1)) x))) := by
    unfold middle w stretch
    rw [app,show path H b m=path H b (m-1) ++ jump b (len H (m-1)-1) by
      exact (congrArg (path H b) (show m=m-1+1 by omega)).trans (by rw [path]),app,jumpEval]
    rfl
  rw [E] at A
  obtain ⟨i,rfl⟩ : ∃ i, j=i+2 := ⟨j-2,by omega⟩
  have big : p<H (r+1)+H (i+2+1) := by omega
  obtain ⟨k,K⟩ := M.finishIndex hr a c (i:=i) (by omega) big T (by omega)
  exact ⟨x,k,l,n,K⟩
#print axioms fullTarget
end Binary.Seq.Model
