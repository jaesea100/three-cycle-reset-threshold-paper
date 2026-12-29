import CloseTail
import Bridge
namespace Binary
open DoubleJump
open Adjacent (fall land)
variable {p : Nat} {b : Nat → Nat}

theorem smallSlot (H : Close p b) (no : ¬Upper (p+3) b) (i : Nat) (hi : i≤p+2)
    (l : b i≤2) : (b i+p)%3=(2+2*i)%3 := by
  have E := closeSlot H no i hi
  unfold slot phase at E
  rw [if_pos l] at E
  exact E

theorem cycleWord (H : Close p b) (no : ¬Upper (p+3) b) (j : b 3≤2) (f : b 4≤2) :
    Upper (p+3) b := by
  have hp := H.size
  have S (i : Nat) (l : 4≤i) (u : i≤p+2) : b i≤2 ∧ (b i+p)%3=(2+2*i)%3 := by
    have := support H no l u
    exact ⟨by omega,smallSlot H no i u (by omega)⟩
  have J := smallSlot H no 3 (by omega) j
  have F := smallSlot H no 4 (by omega) f
  have a : run (p+2) (p-2)=4 := by rw [fall (by omega)]; omega
  have c : run p (p-2)=2 := by rw [land (by omega) (by omega)]; omega
  have d : run (p+1) (p-2)=3 := by rw [fall (by omega)]; omega
  have E (x : Nat) (hx : x≤p+2) : run x p=0 ∨ run x p=1 ∨ run x p=2 := by
    rw [descend]; split <;> omega
  have T := S (p+1) (by omega) (by omega)
  apply transfer
  by_cases r : p%3=0
  · have g : b 3=2 := by omega
    have l : b 4=1 := by omega
    have k : b (p+1)=1 := by omega
    have z : run 1 (p-2)=2 := by rw [descend,if_neg (by omega)]; change (1+(p-2))%3=2 <;> omega
    refine ⟨[p,p-2,0,p-2,0,0,p-2],2,by simp [cost]; omega,?_⟩
    intro x hx
    rcases E x hx with e|e|e <;>
      simp only [act,e,H.zero,H.one,H.two,a,c,d,g,l,k,z,run]
  by_cases r' : p%3=1
  · have g : b 3=1 := by omega
    have l : b 4=0 := by omega
    have k : b p=0 := by have := S p (by omega) (by omega); omega
    have z : run 0 (p-2)=2 := by rw [descend,if_neg (by omega)]; change (0+(p-2))%3=2; omega
    have y : run (p+1) 1=p := by rw [fall (by omega)]; omega
    have v : run 0 1=1 := rfl
    have w : run 1 1=2 := rfl
    refine ⟨[p,p-2,1,p-2,1,1,p-2],2,by simp [cost]; omega,?_⟩
    intro x hx
    rcases E x hx with e|e|e <;>
      simp only [act,e,H.zero,H.one,H.two,a,c,d,g,l,k,z,y,v,w]
  have g : b 3=0 := by omega
  have l : b 4=2 := by omega
  have k : b (p-1)=2 := by have := S (p-1) (by omega) (by omega); omega
  have m : b (p+1)=0 := by omega
  have z : run 0 p=2 := by rw [descend,if_neg (by omega)]; change (0+p)%3=2; omega
  have q : run 2 (p-2)=2 := by rw [descend,if_neg (by omega)]; change (2+(p-2))%3=2; omega
  have y : run (p+1) 2=p-1 := by rw [fall (by omega)]; omega
  have v : run 0 2=2 := rfl
  have w : run 2 2=1 := rfl
  have D : run (p+2) p=2 := by rw [land (by omega) (by omega)]; omega
  refine ⟨[p,p-2,2,p-2,0,p],2,by simp [cost]; omega,?_⟩
  intro x hx
  rcases E x hx with e|e|e <;>
    simp only [act,e,H.zero,H.one,H.two,a,c,d,g,l,k,z,y,v,w,q,m,D,show ∀ i, run i 0=i from fun _ => rfl]

theorem closeSmall (H : Close p b) (no : ¬Upper (p+3) b) (j : b 3≤3) : Upper (p+3) b := by
  have hp := H.size
  have J := closeSlot H no 3 (by omega)
  unfold slot phase at J
  have P := residues H no (triple p 5) (by simp [triple]; omega)
  obtain ⟨a,c,d⟩ := tripleImage H (k:=5) (by omega) (by omega)
  have A : b 3%3 ≠ b 4%3 := by
    intro e
    have := P.2 1 (by decide) 2 (by decide) (by
      change eval b (triple p 5) 1%3=eval b (triple p 5) 2%3
      rw [c,d]; exact e)
    contradiction
  have B : b 3%3 ≠ b 5%3 := by
    intro e
    have := P.2 1 (by decide) 0 (by decide) (by
      change eval b (triple p 5) 1%3=eval b (triple p 5) 0%3
      rw [c,a]; exact e)
    contradiction
  by_cases f : b 4≤2
  · have F := smallSlot H no 4 (by omega) f
    apply cycleWord H no _ f
    split at J <;> omega
  have F := tailFloor H no (by omega) 4 (by omega) (by omega)
  have G := tailFloor H no (by omega) 5 (by omega) (by omega)
  by_cases e : b 3=3
  · have r : p%3=1 := by split at J <;> omega
    have T := tailFloor H no (by omega) (p+1) (by omega) (by omega)
    have t : b (p+1)=p+1 := by omega
    apply closePair H no 1 [0] (p+1) (by simp [cost]; omega)
    intro i hi
    have y : run (p+2) 1=p+1 := by rw [fall (by omega)]; omega
    rcases hi with rfl|rfl
    · rw [act,y,t,act,run]
    rw [act,e,show run 3 1=2 by rfl,H.two,act,run]
  have Q : b 3=2 ∧ p%3=0 := by
    have : b 3=0 ∨ b 3=1 ∨ b 3=2 := by omega
    rcases this with q|q|q <;> split at J <;> omega
  have T := tailFloor H no (by omega) (p+2) (by omega) (by omega)
  have t : b (p+2)=p+1 := by omega
  apply closePair H no 0 [0] (p+1) (by simp [cost]; omega)
  intro i hi
  rcases hi with rfl|rfl <;> simp [act,run,Q.1,H.two,t]

theorem closeReduction (H : Close p b) (no : ¬Upper (p+3) b) :
    Adjacent.Model p (b 3) b ∧ p+3<2*b 3 ∧ b 3+1≤b 4 ∧ b 4+3≤p ∧
    ∀ i, 4≤i → i+b 3≤p+3 → i%3=1 → b (i-1)<b i ∧ b (i+1)≤b i+1 := by
  have j : 4≤b 3 := by
    apply Classical.byContradiction
    intro e
    exact no (closeSmall H no (by omega))
  have M := toModel H no j
  have N : ¬2*b 3≤p+3 := fun e => no (bottomHalfPlus M e)
  obtain ⟨⟨a,c⟩,d⟩ := Adjacent.cuts M (fun g => no (transfer g))
  exact ⟨M,by omega,a,c,d⟩

theorem closeUpper (H : Close p b) (low : 2*b 3≤p+3) : Upper (p+3) b := by
  apply Classical.byContradiction
  intro no
  have := (closeReduction H no).2.1
  omega

#print axioms closeReduction
#print axioms closeUpper
end Binary
