import Double
open DoubleJump
namespace Single
set_option maxHeartbeats 2500000

def Ordinary (p : Nat) (b : Nat → Nat) :=
  ∀ i ≤ p+2, i≠3 →
    b i ≤ p+2 ∧ (i≤2 → b i≤2 ∨ b i=p+2) ∧ (i≥4 → b i≤2 ∨ i≤b i+1) ∧
    (phase (b i)+p)%3=(5-phase i)%3

theorem next (p : Nat) (b : Nat → Nat) (hp : 12≤p) (ho : Ordinary p b)
    (i : Nat) (hi : i≤p+2) (hne : i≠3) (hf : phase i=1) :
    run (b i) (p-1)=0 := by
  obtain ⟨h,_,_,s⟩:=ho i hi hne
  rw [hf] at s
  have ne : b i≠p+2 := by
    intro e; rw [e] at s; unfold phase at s; split at s <;> omega
  rw [descend]; split <;> omega

theorem high (p : Nat) (b : Nat → Nat) (hp : 12≤p) (ho : Ordinary p b)
    (i d : Nat) (hi : i≤p+2) (hgap : i≤2 ∨ 6≤i) (hd : d≤1)
    (hf : (5-phase i+d)%3=(p+1)%3) :
    run (b (run (b i) d)) (p-1)=0 := by
  obtain ⟨h,c,a,s⟩:=ho i hi (by omega)
  have bound := cap (b i) d
  apply next p b hp ho
  · omega
  · rcases hgap with l|l
    · specialize c l; omega
    · specialize a (by omega); omega
  · rw [rotate]; omega

theorem reflection (p r j : Nat) (b : Nat → Nat)
    (hp : 12≤p) (hr : p%3=r) (hn : r=1 ∨ r=2)
    (hj : j<p+2) (fj : (phase j+p)%3=2)
    (b0 : b 0=p+2) (b1 : b 1=(4-r)%3)
    (b2 : b 2=3-r) (b3 : b 3=j) (ho : Ordinary p b) :
    ∃ w, reset p b w 2 := by
  let c:=3-r
  let u:=(4-r)%3
  change b 1=u at b1
  change b 2=c at b2
  have hT : run (p+2) (p-1)=3 := by rw [descend]; split <;> omega
  have hu : run u (p-1)=0 := by unfold u; rw [descend]; unfold phase; (repeat' split) <;> omega
  have hc : run c (p-1)=2 := by unfold c; rw [descend]; unfold phase; (repeat' split) <;> omega
  have eT : run (p+2) p=2 := by rw [descend]; unfold phase; (repeat' split) <;> omega
  have ej : run j p=2 := by rw [descend]; split <;> omega
  have first (x : Nat) (hx : x≤p+2) :
      run x p=0 ∨ run x p=1 ∨ run x p=2 := by rw [descend]; split <;> omega
  by_cases special : 3≤j ∧ j≤5
  · have hjv : j=r+2 := by unfold phase at fj; split at fj <;> omega
    have ht : run (p+2) (r+1)=p+1-r := by rw [descend]; split <;> omega
    have hj1 : run j (r+1)=0 := by rw [descend]; unfold phase; (repeat' split) <;> omega
    have hc1 : run c (r+1)=1 := by unfold c; rw [descend]; unfold phase; (repeat' split) <;> omega
    have hu0 : run u (r-1)=0 := by unfold u; rw [descend]; unfold phase; (repeat' split) <;> omega
    have highT := high p b hp ho (p+1-r) (r-1) (by omega) (by omega) (by omega)
      (by unfold phase; split <;> omega)
    have highJ := high p b hp ho 0 (r-1) (by omega) (by omega) (by omega)
      (by unfold phase; split <;> omega)
    rw [b0] at highJ
    refine ⟨[p,p-1,r+1,r-1,p-1,p],?_,?_⟩
    · simp [cost]; omega
    intro x hx
    rcases first x hx with h|h|h <;>
      simp only [act,h,b0,b1,b2,b3,hT,hu,hc,ht,hj1,hc1,hu0,highT,highJ,eT,ej]
  have highT := high p b hp ho (p+2) 1 (by omega) (by omega) (by omega)
    (by unfold phase; split <;> omega)
  have highJ := high p b hp ho j 1 (by omega) (by omega) (by omega)
    (by unfold phase at fj ⊢; split at fj <;> split <;> omega)
  have hc2 : b c=2 := by
    rcases hn with h|h
    · have e : c=2 := by unfold c; omega
      rw [e,b2,e]
    · have e : c=1 := by unfold c; omega
      rw [e,b1]; unfold u; omega
  refine ⟨[p,p-1,0,1,p-1,p],?_,?_⟩
  · simp [cost]; omega
  intro x hx
  rcases first x hx with h|h|h <;>
    simp only [act,h,b0,b1,b2,b3,hT,hu,hc,hc2,highT,highJ,eT,ej,
      show ∀ i, run i 0=i from fun _ => rfl,show run 2 1=0 from rfl]

#print axioms reflection

theorem reflectionZero (p j : Nat) (b : Nat → Nat)
    (hp : 12≤p) (hr : p%3=0) (hj : j<p+2) (fj : (phase j+p)%3=2)
    (b0 : b 0=p+2) (b1 : b 1=1) (b2 : b 2=0) (b3 : b 3=j)
    (ho : Ordinary p b) :
    reset p b [p-2,0,p-1,p+1,p-1,p] 2 := by
  constructor
  · simp [cost]; omega
  intro x hx
  have first : run x (p-2)≤4 := by rw [descend]; split <;> omega
  have head : run x (p-2)=0 ∨ run x (p-2)=1 ∨ run x (p-2)=2 ∨
      run x (p-2)=3 ∨ run x (p-2)=4 := by omega
  have ft : (phase (p+2)+p)%3=2 := by unfold phase; split <;> omega
  have norm (i : Nat) (l : i≤p+2) (f : (phase i+p)%3=2) :
      run (b i) (p-1)=2 := by
    have fi : phase i=2 := by unfold phase at f ⊢; (repeat' split at *) <;> omega
    have ne : i≠3 := by intro e; rw [e] at fi; contradiction
    obtain ⟨v,_,_,g⟩:=ho i l ne
    rw [fi] at g
    have nt : b i≠p+2 := by intro e; rw [e] at g; omega
    rw [descend]; split <;> omega
  obtain ⟨l,_,_,g⟩:=ho 4 (by omega) (by omega)
  have f4 : phase 4=0 := rfl
  rw [f4] at g
  have h4:=norm (b 4) l (by omega)
  have ht:=norm (p+2) (by omega) ft
  have hh:=norm j (by omega) fj
  have hT : run (p+2) (p-1)=3 := by rw [descend]; split <;> omega
  have h1 : run 1 (p-1)=0 := by rw [descend]; unfold phase; (repeat' split) <;> omega
  have h0 : run 0 (p+1)=1 := by rw [descend]; unfold phase; (repeat' split) <;> omega
  have h2 : run (p+2) (p+1)=0 := by rw [descend]; split <;> omega
  have h3 : run j (p+1)=0 := by rw [descend]; split <;> omega
  have eT : run (p+2) p=2 := by rw [descend]; split <;> omega
  have ej : run j p=2 := by rw [descend]; split <;> omega
  rcases head with h|h|h|h|h <;>
    simp only [act,h,b0,b1,b2,b3,h4,ht,hh,hT,h1,h0,h2,h3,eT,ej,
      show ∀ i, run i 0=i from fun _ => rfl]

#print axioms reflectionZero
end Single
