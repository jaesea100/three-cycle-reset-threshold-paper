import TopCut
import BinaryCore
open DoubleJump
namespace Adjacent
variable {p j : Nat} {b : Nat → Nat}

theorem rightAll (H : Model p j b) (no : ¬Goal p b) {i : Nat} (lo : 4≤i)
    (hi : i+j≤p+3) (f : i%3=1) : b (i+1)≤b i+1 := by
  have jl := H.low
  have hr := jr H
  obtain ⟨l,u,v⟩ := H.bounds i (by omega)
  obtain ⟨a,c,e⟩ := H.bounds (i+1) (by omega)
  apply Classical.byContradiction
  intro bad
  apply no
  apply first H (p+1-i) [b i,p-2] 2 (by simp [cost]; omega)
  intro x hx
  let z := b (run x (p+1-i))
  have hz : z=b (i+1) ∨ z=b i ∨ z=p+1 := by
    unfold z
    rcases hx with h|h|h
    · rw [fall (by omega),show x-(p+1-i)=i+1 by omega]; simp
    · rw [fall (by omega),show x-(p+1-i)=i by omega]; simp
    · have w : run x (p+1-i)=2 := by rw [land (by omega) (by omega)]; omega
      rw [w,H.two]; simp
  change run (b (run z (b i))) (p-2)=2
  apply finish1 H
  · have := cap z (b i); omega
  by_cases h : z=b i
  · rw [land (by omega) (by omega)]; omega
  rw [fall (by omega)]; omega

structure GapThree (p : Nat) (b : Nat → Nat) : Prop where
  size : 12≤p
  zero : b 0=p+2
  one : b 1=p
  two : b 2=p+1
  three : b 3=p-1
  bounds : ∀ i ≤ p+2, 3 ≤ b i ∧ b i ≤ p+2 ∧ b i % 3 = (i+p+2)%3

theorem pre3 (H : GapThree p b) (d : Nat) (w : List Nat) (t : Nat)
    (budget : cost (p::(p-1)::d::w) ≤ 5*p+2)
    (ok : ∀ i, i=p+2 ∨ i=p+1 ∨ i=p-1 → act b (d::w) i=t) : Goal p b := by
  have hp := H.size
  refine ⟨p::(p-1)::d::w,t,budget,?_⟩
  intro x hx
  have e : run x p=0 ∨ run x p=1 ∨ run x p=2 := by rw [descend]; split <;> omega
  have a : run (p+2) (p-1)=3 := by rw [fall (by omega)]; omega
  have c : run p (p-1)=0 := by rw [land (by omega) (by omega)]; omega
  have d' : run (p+1) (p-1)=2 := by rw [land (by omega) (by omega)]; omega
  rw [act,act]
  apply ok
  rcases e with e|e|e <;> simp [e,H.zero,H.one,H.two,H.three,a,c,d']

theorem pair3 (H : GapThree p b) (d : Nat) (w : List Nat) (t : Nat)
    (budget : cost (p::(p-1)::(p+1)::d::w) ≤ 5*p+2)
    (ok : ∀ i, i=p+2 ∨ i=p → act b (d::w) i=t) : Goal p b := by
  have hp := H.size
  apply pre3 H _ _ _ budget
  intro x hx
  have e : run x (p+1)=0 ∨ run x (p+1)=1 := by
    rw [land (by omega) (by omega)]; omega
  rw [act]
  apply ok
  rcases e with e|e <;> simp [e,H.zero,H.one]

theorem gapMerge (H : GapThree p b) (k : Nat) (l : 5≤k) (u : k≤p+2)
    (eq : b k=b (k-3)) : Goal p b := by
  have hp := H.size
  apply pair3 H (p-1) [p+2-k,0] (b k) (by simp [cost]; omega)
  intro x hx
  have a : run (p+2) (p-1)=3 := by rw [fall (by omega)]; omega
  have c : run p (p-1)=0 := by rw [land (by omega) (by omega)]; omega
  have d : run (p+2) (p+2-k)=k := by rw [fall (by omega)]; omega
  have f : run (p-1) (p+2-k)=k-3 := by
    by_cases e : k=5
    · rw [land (by omega) (by omega)]; omega
    rw [fall (by omega)]; omega
  rcases hx with h|h <;> simp only [act,h,a,c,H.three,H.zero,d,f,eq,run]

theorem gapLow (H : GapThree p b) (low : b 4≠p) : Goal p b := by
  have hp := H.size
  obtain ⟨l,u,v⟩ := H.bounds 4 (by omega)
  apply pre3 H (p-2) [b 4-1,p] 2 (by simp [cost]; omega)
  intro i hi
  let z := b (run i (p-2))
  have hz : z=b 4 ∨ z=p-1 ∨ z=p+2 := by
    have e : run i (p-2)=4 ∨ run i (p-2)=3 ∨ run i (p-2)=0 := by
      by_cases h : i=p-1
      · rw [land (by omega) (by omega)]; omega
      rw [fall (by omega)]; omega
    unfold z
    rcases e with e|e|e <;> simp [e,H.three,H.zero]
  change run (b (run z (b 4-1))) p=2
  have L := cap z (b 4-1)
  obtain ⟨a,c,d⟩ := H.bounds (run z (b 4-1)) (by omega)
  rw [land (by omega) a]
  have R : run z (b 4-1)%3=0 := by
    by_cases h : z=b 4
    · rw [land (by omega) (by omega)]; omega
    rw [fall (by omega)]; omega
  omega

theorem gapFive (H : GapThree p b) (top : b 4=p) (small : b 5≤p-5) : Goal p b := by
  have hp := H.size
  obtain ⟨l,u,v⟩ := H.bounds 5 (by omega)
  refine ⟨[p,p-3,p-5,p-3,p],2,by simp [cost]; omega,?_⟩
  intro x hx
  have e : run x p=0 ∨ run x p=1 ∨ run x p=2 := by rw [descend]; split <;> omega
  have a : run (p+2) (p-3)=5 := by rw [fall (by omega)]; omega
  have c : run p (p-3)=3 := by rw [fall (by omega)]; omega
  have d : run (p+1) (p-3)=4 := by rw [fall (by omega)]; omega
  have f : run (p-1) (p-5)=4 := by rw [fall (by omega)]; omega
  have g : run p (p-5)=5 := by rw [fall (by omega)]; omega
  have k : run (b 5) (p-5)=1 := by rw [land (by omega) (by omega)]; omega
  have m : run (b 5) (p-3)=0 := by rw [land (by omega) (by omega)]; omega
  have n : run (p-1) p=2 := by rw [land (by omega) (by omega)]; omega
  have r : run (p+2) p=2 := by rw [land (by omega) (by omega)]; omega
  rcases e with e|e|e <;>
    simp only [act,e,H.zero,H.one,H.two,H.three,top,a,c,d,f,g,k,m,n,r]

theorem gapSix (H : GapThree p b) (top : b 4=p) (small : b 6≤p-4) : Goal p b := by
  have hp := H.size
  obtain ⟨l,u,v⟩ := H.bounds 6 (by omega)
  apply pair3 H (p-4) [p-4,0] p (by simp [cost]; omega)
  intro x hx
  have a : run (p+2) (p-4)=6 := by rw [fall (by omega)]; omega
  have c : run p (p-4)=4 := by rw [fall (by omega)]; omega
  have d : run (b 6) (p-4)=1 := by rw [land (by omega) (by omega)]; omega
  rcases hx with e|e <;> simp only [act,e,a,c,d,top,H.one,run]

theorem gapLast (H : GapThree p b) (top : b 4=p) (five : b 5=p-2) (six : b 6=p+2) :
    Goal p b := by
  have hp := H.size
  obtain ⟨l,u,v⟩ := H.bounds 7 (by omega)
  refine ⟨[p-2,p-5,p-2,p-5,p-2,0],p,by simp [cost]; omega,?_⟩
  intro x hx
  have e : run x (p-2)≤4 := by rw [descend]; split <;> omega
  have a : run (p+2) (p-5)=7 := by rw [fall (by omega)]; omega
  have c : run p (p-5)=5 := by rw [fall (by omega)]; omega
  have d : run (p+1) (p-5)=6 := by rw [fall (by omega)]; omega
  have f : run (p-1) (p-5)=4 := by rw [fall (by omega)]; omega
  have g : run (p+2) (p-2)=4 := by rw [fall (by omega)]; omega
  have k : run (p-2) (p-2)=1 := by rw [land (by omega) (by omega)]; omega
  have m : run (b 7) (p-2)=2 := by rw [land (by omega) (by omega)]; omega
  have n : run p (p-2)=2 := by rw [land (by omega) (by omega)]; omega
  rw [act]
  generalize run x (p-2) = i at *
  have E : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases E with rfl|rfl|rfl|rfl|rfl <;>
    simp only [act,H.zero,H.one,H.two,H.three,top,five,six,a,c,d,f,g,k,m,n,run]

theorem gapThree (H : GapThree p b) : Goal p b := by
  have hp := H.size
  by_cases top : b 4=p
  · obtain ⟨_,u,v⟩ := H.bounds 5 (by omega)
    by_cases q : b 5=p+1
    · exact gapMerge H 5 (by decide) (by omega) (q.trans H.two.symm)
    by_cases small : b 5≤p-5
    · exact gapFive H top small
    have five : b 5=p-2 := by omega
    obtain ⟨_,a,c⟩ := H.bounds 6 (by omega)
    by_cases e : b 6=p-1
    · exact gapMerge H 6 (by decide) (by omega) (e.trans H.three.symm)
    by_cases low : b 6≤p-4
    · exact gapSix H top low
    exact gapLast H top five (by omega)
  exact gapLow H top

theorem cuts (H : Model p j b) (no : ¬Goal p b) :
    (j+1≤b 4 ∧ b 4+3≤p) ∧
    ∀ i, 4≤i → i+j≤p+3 → i%3=1 → b (i-1)<b i ∧ b (i+1)≤b i+1 :=
  ⟨narrowed H no, fun _ l u f => ⟨left H no l u f,rightAll H no l u f⟩⟩

#print axioms cuts
end Adjacent
theorem Binary.gapThree {p : Nat} {b : Nat → Nat} (H : Adjacent.GapThree p b) :
    Binary.Upper (p+3) b := Binary.transfer (Adjacent.gapThree H)
#print axioms Binary.gapThree
