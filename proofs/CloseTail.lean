import Consecutive
import Cuts
namespace Binary
open DoubleJump
open Adjacent (fall land)
variable {p : Nat} {b : Nat → Nat}

theorem supportOf (hp : 12≤p)
    (types : ∀ {k}, 6≤k → k≤p+2 →
      (b k≤2 ∧ b (k-2)≤2 ∧ b (k-1)≤2) ∨
      (k-3≤b k ∧ k-3≤b (k-2) ∧ k-3≤b (k-1))) {i : Nat} (lo : 4≤i) (hi : i≤p+2) :
    (b 4≤2 ∧ b i≤2) ∨ (3≤b 4 ∧ min (i-1) (p-1)≤b i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    let k := min (i+2) (p+2)
    have G := types (k:=k) (by unfold k; omega) (by unfold k; omega)
    have step (z : Nat) (lz : 4≤z) (hz : z<i) :
        (b 4≤2 ∧ b z≤2) ∨ (3≤b 4 ∧ 3≤b z) := by
      have := ih z (by omega) lz (by omega)
      omega
    by_cases q : i≤p
    · have K : k=i+2 := by unfold k; omega
      rw [K,show i+2-2=i by omega,show i+2-1=i+1 by omega] at G
      by_cases f : i=4
      · subst i; omega
      -- The preceding triple overlaps this one.
      have L := types (k:=i+1) (by omega) (by omega)
      rw [show i+1-1=i by omega,show i+1-2=i-1 by omega] at L
      have := step (i-1) (by omega) (by omega)
      omega
    have K : k=p+2 := by unfold k; omega
    rw [K,show p+2-2=p by omega,show p+2-1=p+1 by omega] at G
    have := step p (by omega) (by omega)
    have : i=p+1 ∨ i=p+2 := by omega
    rcases this with rfl|rfl <;> omega

theorem support (H : Close p b) (no : ¬Upper (p+3) b) {i : Nat} (lo : 4≤i) (hi : i≤p+2) :
    (b 4≤2 ∧ b i≤2) ∨ (3≤b 4 ∧ min (i-1) (p-1)≤b i) :=
  supportOf H.size (fun {_} => threeType H no) lo hi

theorem residueTail (H : Close p b) (no : ¬Upper (p+3) b) (i : Nat) (hi : i≤p+2)
    (l : 3≤b i) : b i%3=(i+p+2)%3 := by
  have E := closeSlot H no i hi
  unfold slot phase at E
  rw [if_neg (by omega)] at E
  omega

theorem closePrefix (H : Close p b)
    (d : Nat) (w : List Nat) (t : Nat) (budget : cost (p::(p-1)::d::w)≤5*p+2)
    (ok : ∀ i, i=p+2 ∨ i=p+1 ∨ i=b 3 → act b (d::w) i=t) : Upper (p+3) b := by
  have hp := H.size
  apply transfer
  refine ⟨p::(p-1)::d::w,t,budget,?_⟩
  intro x hx
  have e : run x p=0 ∨ run x p=1 ∨ run x p=2 := by rw [descend]; split <;> omega
  have a : run (p+2) (p-1)=3 := by rw [fall (by omega)]; omega
  have c : run p (p-1)=0 := by rw [land (by omega) (by omega)]; omega
  have g : run (p+1) (p-1)=2 := by rw [land (by omega) (by omega)]; omega
  rw [act,act]
  apply ok
  rcases e with e|e|e <;> simp [e,H.zero,H.one,H.two,a,c,g]

theorem closePair (H : Close p b) (no : ¬Upper (p+3) b)
    (d : Nat) (w : List Nat) (t : Nat) (budget : cost (d::w)≤p-1)
    (ok : ∀ i, i=p+2 ∨ i=b 3 → act b (d::w) i=t) : Upper (p+3) b := by
  have hp := H.size
  have J := closeSlot H no 3 (by omega)
  unfold slot at J
  have L := H.valid 3 (by omega)
  apply closePrefix H (p+1) ((p-1)::d::w) t (by simp [cost] at *; omega)
  intro i hi
  have e : run i (p+1)=0 ∨ run i (p+1)=1 := by
    rw [descend,if_neg (by omega)]
    rcases hi with rfl|rfl|rfl
    · unfold phase; split <;> omega
    · unfold phase; split <;> omega
    omega
  have a : run (p+2) (p-1)=3 := by rw [fall (by omega)]; omega
  have c : run p (p-1)=0 := by rw [land (by omega) (by omega)]; omega
  rw [act,act]
  apply ok
  rcases e with e|e <;> simp [e,H.zero,H.one,a,c]

theorem highFour (H : Close p b) (no : ¬Upper (p+3) b) (j : 4≤b 3) : 3≤b 4 := by
  have hp := H.size
  have L := H.valid 3 (by omega)
  have R := residueTail H no 3 (by omega) (by omega)
  apply Classical.byContradiction
  intro low
  have A := support H no (i:=p+2) (by omega) (by omega)
  have B := support H no (i:=b 3) (by omega) (by omega)
  have X := closeSlot H no (p+2) (by omega)
  have Y := closeSlot H no (b 3) (by omega)
  unfold slot phase at X Y
  rw [if_pos (by omega)] at X Y
  have eq : b (p+2)=b (b 3) := by omega
  apply no
  apply closePair H no 0 [0] (b (b 3)) (by simp [cost]; omega)
  intro i hi
  rcases hi with rfl|rfl <;> simp [act,run,eq]

theorem tailFloor (H : Close p b) (no : ¬Upper (p+3) b) (F : 3≤b 4)
    (i : Nat) (l : 4≤i) (hi : i≤p+2) :
    min (i-1) (p-1)≤b i ∧ b i≤p+2 ∧ b i%3=(i+p+2)%3 := by
  have hp := H.size
  have S := support H no l hi
  have L := H.valid i (by omega)
  exact ⟨by omega,by omega,residueTail H no i hi (by omega)⟩

theorem highTop (H : Close p b) (no : ¬Upper (p+3) b) (F : 3≤b 4)
    (r : p%3=1) : b (p+2)=p+2 := by
  have hp := H.size
  have A := tailFloor H no F (p+2) (by omega) (by omega)
  have B := tailFloor H no F (p+1) (by omega) (by omega)
  have Y : b (p+1)=p+1 := by omega
  have J := closeSlot H no 3 (by omega)
  unfold slot at J
  have L := H.valid 3 (by omega)
  apply Classical.byContradiction
  intro low
  have X : b (p+2)=p-1 := by omega
  apply no
  apply closePrefix H p [0,p-2,p] 2 (by simp [cost]; omega)
  intro i hi
  have e : run i p=0 ∨ run i p=2 := by
    rw [descend,if_neg (by omega)]
    rcases hi with rfl|rfl|rfl
    · unfold phase; split <;> omega
    · unfold phase; split <;> omega
    omega
  have a : run (p-1) (p-2)=0 := by rw [land (by omega) (by omega)]; omega
  have c : run (p+1) (p-2)=3 := by rw [fall (by omega)]; omega
  have d : run (p+2) p=2 := by rw [land (by omega) (by omega)]; omega
  have f : run (b 3) p=2 := by rw [descend,if_neg (by omega)]; omega
  rcases e with e|e <;> simp only [act,e,H.zero,H.two,run,X,Y,a,c,d,f]

theorem grow (H : Close p b) (no : ¬Upper (p+3) b) (F : 3≤b 4) (r : p%3=2)
    (k i : Nat) (lo : 4≤i) (hi : i≤p+2) :
    let z := act b (0 :: List.replicate k 0) i
    min (i+k) (p-1) ≤ z ∧ z≤p+2 ∧ z%3=(i+k)%3 := by
  have hp := H.size
  induction k generalizing i with
  | zero => simp [act,run]; omega
  | succ k ih =>
    have A := tailFloor H no F i lo hi
    have J : min (i+1) (p-1) ≤ b i := by omega
    have B := ih (b i) (by omega) (by omega)
    simp only [List.replicate_succ,act,run]
    dsimp only at B
    omega

theorem modTwo (H : Close p b) (no : ¬Upper (p+3) b) (j : 4≤b 3) (r : p%3=2) :
    Upper (p+3) b := by
  have hp := H.size
  have L := H.valid 3 (by omega)
  have F := highFour H no j
  have R := residueTail H no 3 (by omega) (by omega)
  apply closePair H no 0 (List.replicate (p-1) 0) p
  · simp [cost]
  intro i hi
  have := grow H no F r (p-1) i (by omega) (by omega)
  dsimp only at this
  omega

theorem toModel (H : Close p b) (no : ¬Upper (p+3) b) (j : 4≤b 3) :
    Adjacent.Model p (b 3) b := by
  have hp := H.size
  have L := H.valid 3 (by omega)
  have F := highFour H no j
  have R := residueTail H no 3 (by omega) (by omega)
  have N := (topRestriction (by omega) H.valid H.sync no ⟨0,by decide,H.zero⟩).2.2.1
  have r : p%3≠2 := fun e => no (modTwo H no j e)
  have bounds (i : Nat) (hi : i≤p+2) : 3≤b i ∧ b i≤p+2 ∧ b i%3=(i+p+2)%3 := by
    have A := H.valid i (by omega)
    have low : 3≤b i := by
      by_cases e : i≤3
      · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
        rcases this with rfl|rfl|rfl|rfl <;> have := H.zero <;> have := H.one <;>
          have := H.two <;> omega
      have := tailFloor H no F i (by omega) hi
      omega
    exact ⟨low,by omega,residueTail H no i hi low⟩
  have ne : b 3≠p-1 := fun e => no (gapThree ⟨hp,H.zero,H.one,H.two,e,bounds⟩)
  refine ⟨hp,by omega,by omega,H.zero,H.one,H.two,rfl,bounds,?_⟩
  intro i hi lo
  have A := tailFloor H no F i lo hi
  by_cases e : p%3=1
  · have T := highTop H no F e
    by_cases q : i=p+2
    · subst i; omega
    omega
  omega
#print axioms toModel
end Binary
