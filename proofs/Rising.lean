import Defect
import Threshold
namespace Binary
open DoubleJump

def Rising (n : Nat) (b : Nat → Nat) := ∀ x<n, b x≤max 3 (x+1)

theorem risingUpper {p : Nat} {b : Nat → Nat} (hp : 3≤p)
    (h : Valid (p+3) b) (s : Sync (p+3) b) (up : Rising (p+3) b) :
    Upper (p+3) b := by
  apply Classical.byContradiction
  intro no
  have miss (i : Nat) (hi : i<3) : b i≠p+2 := by have := up i (by omega); omega
  have edge (i : Nat) (l : 3≤i) (u : i≤p+1) : b i=i+1 := by
    obtain ⟨x,hx,X⟩ := escape h s no (t:=i-2) (by omega)
    have := up x (by omega)
    rw [show i=x by omega]; omega
  obtain ⟨t,lt,u,_,_,K,N,O⟩ := uniqueDefect h s no hp miss
  obtain ⟨x,hx,E⟩ := K.2.1
  have := up x (by omega)
  have T : t+3=p+2 := by omega
  rw [T] at N O
  have A := O 3 (by omega) (by omega)
  have B := O 4 (by omega) (by omega)
  unfold Law at A B
  rw [edge 3 (by decide) (by omega),show phase 3=1 from rfl,show phase 4=0 from rfl] at A
  rw [edge 4 (by decide) (by omega),show phase 4=0 from rfl,show phase 5=2 from rfl] at B
  have Z : b 0=2 := by
    have := up 0 (by omega)
    unfold phase at B; split at B <;> omega
  have Y : b 1=0 := by
    have := up 1 (by omega)
    unfold phase at A; split at A <;> omega
  obtain ⟨i,hi,I⟩ := escape h s no (t:=0) (by omega)
  have := up i (by omega)
  have X : b 2=3 := by
    have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl|rfl|rfl <;> omega
  have next (i : Nat) (hi : i<p+2) : (phase (b i)+1)%3=phase i := by
    by_cases l : 3≤i
    · rw [edge i l (by omega)]
      unfold phase; (repeat' split) <;> omega
    have : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [Z,Y,X,phase]
  have top : (phase (p+2)+p)%3=2 := by unfold phase; split <;> omega
  have L := h (p+2) (by omega)
  have R := phlt (b (p+2))
  have V := phlt (p+2)
  have U := phlt (b (phase (p+2)))
  have J : (phase (b (p+2))+p)%3≠1 := by
    have := next (phase (p+2)) (by omega)
    rw [show phase (phase (p+2)) = phase (p+2) from if_pos (by omega)] at this
    unfold Law at N
    omega
  let W := fun k => List.replicate k true
  have path (k : Nat) (hk : k≤p) : eval b (W k) 2=k+2 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show W (k+1)=W k ++ [true] from List.replicate_succ',app,ih (by omega)]
      change b (k+2)=_
      by_cases e : k=0
      · subst k; exact X
      rw [edge _ (by omega) (by omega)]
  have f : eval b (W (p+1)) 0=p+2 := by
    unfold W; rw [List.replicate_succ]
    change eval b (W p) (b 0)=_
    rw [Z,path _ (by omega)]
  have g : eval b (W (p+1)) 1=p+1 := by
    rw [show W (p+1)=[true,true] ++ W (p-1) by
      unfold W; rw [List.replicate_succ,show List.replicate p true=true::List.replicate (p-1) true by
        conv => lhs; rw [show p=p-1+1 by omega,List.replicate_succ]]; rfl,app]
    change eval b (W (p-1)) (b (b 1))=_
    rw [Y,Z,path _ (by omega)]; omega
  have j : eval b (W (p+1)) 2=b (p+2) := by
    rw [show W (p+1)=W p ++ [true] from List.replicate_succ',app,path _ (by omega)]; rfl
  have k : eval b (W (p+1)) 3=b (b (p+2)) := by
    rw [show W (p+1)=W p ++ [true] from List.replicate_succ',app]
    have e : eval b (W p) 3=b (p+2) := by
      unfold W at j
      rw [List.replicate_succ] at j
      change eval b (W p) (b 2)=_ at j
      rwa [X] at j
    rw [e]; rfl
  have bad : Bad b (W (p+1)) := by
    apply Classical.byContradiction
    intro ok
    have P := good ok
    have D := P.2 0 (by decide) 2 (by decide)
    have E := P.2 1 (by decide) 2 (by decide)
    unfold image at D E
    rw [f,j] at D
    rw [g,j] at E
    have := phlt (p+1)
    have q : (phase (p+1)+p)%3=0 := by unfold phase; split <;> omega
    omega
  have pat := restrictWord hp h no _ (by simp [W]) bad
  unfold Pattern proj at pat
  rw [f,g,j,k] at pat
  have q : (phase (p+1)+p)%3=0 := by unfold phase; split <;> omega
  have M : (phase (b (p+2))+p)%3=0 := by omega
  have ne : b (p+2) ≠ p+2 := by intro e; rw [e] at M; omega
  have := next (b (p+2)) (by omega)
  omega
#print axioms risingUpper

def RisingBound (n k : Nat) := ∀ b, Valid n b → Sync n b → Rising n b → AtMost n k b

theorem sharpRising (n : Nat) (hn : 6≤n) :
    (∀ k, RisingBound n k → 5*n-13≤k) ∧ RisingBound n (5*n-13) := by
  constructor
  · intro k univ
    obtain ⟨⟨u,_,ok⟩,sharp⟩ := Audit.sharp n hn
    have valid : Valid n (Audit.b n) := by
      intro x hx
      match x with
      | 0 | 1 => simp [Audit.b]; omega
      | i+2 => simp [Audit.b]; split <;> omega
    have up : Rising n (Audit.b n) := by
      intro x hx
      match x with
      | 0 | 1 => simp [Audit.b] <;> omega
      | i+2 => simp [Audit.b]; split <;> omega
    have sy : Sync n (Audit.b n) := ⟨u,2,ok⟩
    obtain ⟨w,len,t,ht⟩ := univ _ valid sy up
    apply Classical.byContradiction
    intro no
    obtain ⟨i,hi,j,hj,ne⟩ := sharp w (by omega)
    exact ne ((ht i hi).trans (ht j hj).symm)
  obtain ⟨p,rfl⟩ : ∃ p,n=p+3 := ⟨n-3,by omega⟩
  intro b h s r
  exact risingUpper (by omega) h s r
#print axioms sharpRising
end Binary
