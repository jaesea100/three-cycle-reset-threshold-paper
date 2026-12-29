import Double
open DoubleJump
namespace Single
set_option maxHeartbeats 2000000

-- Permutation 201. The image of 3 is a tail state.
theorem tail (p j c u : Nat) (b : Nat → Nat)
    (hp : 12 ≤ p) (hj : 3 ≤ j) (hj' : j < p+2) (fj : (phase j+p)%3=2)
    (hc : c≤2) (fc : (c+p)%3=1) (hu : u≤2) (fu : (u+p)%3=0)
    (b0 : b 0=p+2) (b1 : b 1=u) (b2 : b 2=c) (b3 : b 3=j)
    (normal : ∀ i ≤ p+2, i≠3 → phase i=1 → b i≤p+2 ∧ (phase (b i)+p)%3=0) :
    ∃ w, reset p b w 2 := by
  let d := if j≤5 then j else (p+2)%3
  have H : d≤5 ∧ (d+1)%3=p%3 ∧ j≠d+3 ∧ d+j≤p+2 := by
    unfold phase at fj
    unfold d
    split at fj <;> split <;> omega
  refine ⟨[p,p-1,d,p-1,j-3,p], ?_, ?_⟩
  · simp [cost]; omega
  intro x hx
  have h0 : run x p = 0 ∨ run x p = 1 ∨ run x p = 2 := by
    rw [descend]; split <;> omega
  have hT : run (p+2) (p-1)=3 := by rw [descend]; split <;> omega
  have hU : run u (p-1)=2 := by rw [descend]; unfold phase; (repeat' split) <;> omega
  have hC : run c (p-1)=0 := by rw [descend]; unfold phase; (repeat' split) <;> omega
  have hD : run c d=0 := by rw [descend]; unfold phase; (repeat' split) <;> omega
  have ordinary (i : Nat) (hi : i≤p+2) (ne : i≠d+3) (fi : (phase i+p)%3=2) :
      run (b (run i d)) (p-1)=2 := by
    have bound := cap i d
    have hne : run i d ≠ 3 := by omega
    have hph : phase (run i d)=1 := by rw [rotate]; omega
    obtain ⟨l,r⟩ := normal _ (by omega) hne hph
    have lt : b (run i d) ≠ p+2 := by
      intro e; rw [e] at r; unfold phase at r; split at r <;> omega
    rw [descend]; split <;> omega
  have ft : (phase (p+2)+p)%3=2 := by unfold phase; split <;> omega
  have t := ordinary (p+2) (by omega) (by omega) ft
  have v := ordinary j (by omega) (by omega) fj
  have hJ : run j (j-3)=3 := by rw [descend]; split <;> omega
  have hK : run c (j-3)=0 := by
    rw [descend]; unfold phase at fj ⊢; split at fj <;> (repeat' split) <;> omega
  have endT : run (p+2) p=2 := by rw [descend]; split <;> omega
  have endJ : run j p=2 := by rw [descend]; split <;> omega
  rcases h0 with h|h|h <;>
    simp only [act,h,b0,b1,b2,b3,hT,hU,hC,hD,hJ,hK,endT,endJ,t,v]

#print axioms tail

-- The other 201 cases with j on the cycle and p not divisible by three.
theorem cycle (p r x : Nat) (b : Nat → Nat)
    (hp : 12 ≤ p) (hr : p%3=r) (hn : r=1 ∨ r=2)
    (hx : x≤p+2) (fx : (phase x+p)%3=2)
    (b0 : b 0=p+2) (b1 : b 1=3-r) (b2 : b 2=(1+3-r)%3)
    (b3 : b 3=2-r) (b4 : b 4=x)
    (bk : b (p+3-r)=3-r ∨ b (p+3-r)=p+1) :
    ∃ w z, reset p b w z := by
  let T:=p+2
  let c:=(1+3-r)%3
  let u:=3-r
  let j:=2-r
  let k:=p+3-r
  have first (a : Nat) (ha : a≤T) : run a p=0 ∨ run a p=1 ∨ run a p=2 := by
    unfold T at ha; rw [descend]; split <;> omega
  have hT : run T (p-1)=3 := by unfold T; rw [descend]; split <;> omega
  have hu : run u (p-1)=2 := by unfold u; rw [descend]; unfold phase; (repeat' split) <;> omega
  have hc : run c (p-1)=0 := by unfold c; rw [descend]; unfold phase; (repeat' split) <;> omega
  have ht : run T (r-1)=k := by unfold T k; rw [descend]; split <;> omega
  have hC : run c (r-1)=0 := by unfold c; rw [descend]; unfold phase; (repeat' split) <;> omega
  have hj : run j (r-1)=1 := by unfold j; rw [descend]; unfold phase; (repeat' split) <;> omega
  have hU : run u (r-1)=2 := by unfold u; rw [descend]; unfold phase; (repeat' split) <;> omega
  have fT : run T p=2 := by unfold T; rw [descend]; unfold phase; (repeat' split) <;> omega
  have fj : run j p=2 := by unfold j; rw [descend]; unfold phase; (repeat' split) <;> omega
  have sT : run T (p-2)=4 := by unfold T; rw [descend]; split <;> omega
  have sj : run j (p-2)=0 := by unfold j; rw [descend]; unfold phase; (repeat' split) <;> omega
  have sc : run c (p-2)=2 := by unfold c; rw [descend]; unfold phase; (repeat' split) <;> omega
  change b 0=T at b0
  change b 1=u at b1
  change b 2=c at b2
  change b 3=j at b3
  change b k=u ∨ b k=p+1 at bk
  rcases bk with low|high
  · refine ⟨[p,p-1,p+1,p-1,r-1,0],u,?_,?_⟩
    · simp [cost]; omega
    intro a ha
    have rotT : run T (p+1)=0 := by unfold T; rw [descend]; unfold phase; (repeat' split) <;> omega
    have rotj : run j (p+1)=0 := by unfold j; rw [descend]; unfold phase; (repeat' split) <;> omega
    have rotc : run c (p+1)=2 := by unfold c; rw [descend]; unfold phase; (repeat' split) <;> omega
    rcases first a ha with h|h|h <;>
      simp only [act,h,b0,b1,b2,b3,hT,hu,hc,rotT,rotj,rotc,hj,ht,low] <;> rfl
  by_cases top : x=T
  · refine ⟨[p,p-1,p-2,p-1,p],2,?_,?_⟩
    · simp [cost]; omega
    intro a ha
    rcases first a ha with h|h|h <;>
      simp only [act,h,b0,b1,b2,b3,b4,top,hT,hu,hc,sT,sj,sc,fT,fj]
  let m:=if x≤2 then (r+1)%3 else x-1
  let n:=if x≤2 then 0 else x-2
  let z:=if x≤2 then j else 2
  have hx' : x≤p-1 := by unfold T at top; unfold phase at fx; split at fx <;> omega
  have mid : run (p+1) (p-2)=3 := by rw [descend]; split <;> omega
  have mj : run j m=0 := by
    unfold j m; rw [descend]; unfold phase at fx ⊢; split at fx <;> (repeat' split) <;> omega
  have mc : run c m=2 := by
    unfold c m; rw [descend]; unfold phase at fx ⊢; split at fx <;> (repeat' split) <;> omega
  have mx : run x m=0 := by
    unfold m; rw [descend]; unfold phase at fx ⊢; split at fx <;> (repeat' split) <;> omega
  have nj : run j n=z := by
    unfold z n j; rw [descend]; unfold phase at fx ⊢; split at fx <;> (repeat' split) <;> omega
  have nx : run x n=z := by
    unfold z n j; rw [descend]; unfold phase at fx ⊢; split at fx <;> (repeat' split) <;> omega
  refine ⟨[p,r-1,p-2,m,r-1,p-2,n],z,?_,?_⟩
  · simp [cost,m,n]; (repeat' split) <;> omega
  intro a ha
  rcases first a ha with h|h|h <;>
    simp only [act,h,b0,b1,b2,b3,b4,ht,hC,hU,high,mid,sT,sc,mj,mc,mx,nj,nx]

#print axioms cycle

theorem cycleZero (p : Nat) (b : Nat → Nat) (hp : 12≤p) (hr : p%3=0)
    (b0 : b 0=p+2) (b1 : b 1=0) (b2 : b 2=1) (b3 : b 3=2) (bt : b (p+2)=1) :
    reset p b [p,p-1,p+1,p-1,0,0] 1 := by
  constructor
  · simp [cost]; omega
  intro x hx
  have h0 : run x p=0 ∨ run x p=1 ∨ run x p=2 := by rw [descend]; split <;> omega
  have t : run (p+2) (p-1)=3 := by rw [descend]; split <;> omega
  have u : run 0 (p-1)=2 := by rw [descend]; unfold phase; (repeat' split) <;> omega
  have c : run 1 (p-1)=0 := by rw [descend]; unfold phase; (repeat' split) <;> omega
  have v : run (p+2) (p+1)=0 := by rw [descend]; unfold phase; (repeat' split) <;> omega
  have w : run 2 (p+1)=0 := by rw [descend]; unfold phase; (repeat' split) <;> omega
  have y : run 1 (p+1)=2 := by rw [descend]; unfold phase; (repeat' split) <;> omega
  rcases h0 with h|h|h <;>
    simp only [act,h,t,u,c,v,w,y,b0,b1,b2,b3,bt,show ∀ i, run i 0=i from fun _ => rfl]

#print axioms cycleZero
end Single
