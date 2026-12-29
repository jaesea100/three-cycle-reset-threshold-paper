import EqualShape
namespace Binary.EqBlock
open DoubleJump Two
variable {h : Nat} {b : Nat → Nat}

theorem lowStep (M : Model h b) {x f : Nat} (X : x≤h+2) (ne : x≠3)
    (F : phase x=f) : b x≤h+2 ∧ phase (b x)=phase (b f) := by
  have L := M.law x (by omega) (by omega)
  unfold Law at L; rw [F] at L
  exact ⟨M.bound _ X ne,L⟩

theorem initial (h x : Nat) (hx : x≤2*h+2) :
    run x (2*h)=0 ∨ run x (2*h)=1 ∨ run x (2*h)=2 := by
  rw [descend,if_neg (by omega)]; omega

theorem case102 (M : Model h b) (big : 6≤h) (r : h%3=1)
    (z : b 0=h+2) (a : b 1=0)
    (A : W b h h 0=b (h+3)) (B : W b h h 1=2*h+2) (C : W b h h 2=2) :
    Upper (2*h+3) b := by
  obtain ⟨_,V,F⟩ := narrow M
  have f : phase (2*h+2)=0 := by unfold phase; split <;> omega
  rw [f] at F
  have q : phase (h+2)=1 := by unfold phase; split <;> omega
  have hit (i : Nat) (u : i≤h+2) (n : i≠3) (g : phase i=1) :
      run (b i) (h-1)=0 ∧ run (b i) (h-2)=2 := by
    obtain ⟨L,R⟩ := lowStep M u n g
    rw [a,show phase 0=0 by decide] at R
    have D : b i≤h := by unfold phase at R; split at R <;> omega
    rw [descend,descend,if_neg (by omega),if_neg (by omega),R]; omega
  let d := if b (h+3)=h+3 then h+3 else h
  have mid (i : Nat) (I : i=b (h+3) ∨ i=2*h+2 ∨ i=2) :
      W b h h (run i d)=b (h+3) ∨ W b h h (run i d)=2*h+2 := by
    by_cases e : run i d=0
    · rw [e,A]; omega
    have R : run i d≤h+2 ∧ run i d≠3 ∧ phase (run i d)=1 := by
      rw [rotate]
      unfold d at *
      rcases I with E|E|E <;> subst i <;> rw [descend] at e ⊢ <;>
        simp only [F,f,show phase 2=2 by decide] at e ⊢ <;> (repeat' split at *) <;> omega
    right
    unfold W
    rw [(hit _ R.1 R.2.1 R.2.2).1,z,Adjacent.fall (by omega),show h+2-(h-1)=3 by omega,M.three]
  let Y := fun x => W b h h (run (W b h h (run x (2*h))) d)
  have ends (x : Nat) (hx : x≤2*h+2) : Y x=b (h+3) ∨ Y x=2*h+2 := by
    apply mid
    rcases initial h x hx with e|e|e <;> rw [e] <;> omega
  apply transfer
  by_cases j : b (h+3)=h+3
  · refine ⟨[2*h,h-1,h-1,d,h-1,h-1,2*h],2,by simp [cost,d,j]; omega,?_⟩
    intro x hx
    change run (Y x) (2*h)=2
    have := ends x hx
    rw [descend,if_neg (by omega)]
    rcases this with e|e
    · rw [e,F]; omega
    rw [e,f]; omega
  refine ⟨[2*h,h-1,h-1,d,h-1,h-1,h,h-2],2,by simp [cost,d,j]; omega,?_⟩
  intro x hx
  change run (b (run (Y x) h)) (h-2)=2
  have E := ends x hx
  have R : phase (Y x)=0 := by rcases E with e|e <;> rw [e] <;> assumption
  exact (hit _ (by rw [descend]; split <;> omega) (by rw [descend]; split <;> omega)
    (by rw [rotate,R]; omega)).2

def midLen (h : Nat) (b : Nat → Nat) := if b (h+3)=h+4 then h+4 else h+1

theorem midTwo (M : Model h b) (big : 6≤h) (r : h%3=2) (a : b 1=1)
    {i : Nat} (hi : i=b (h+3) ∨ i=2*h+2) :
    W b h h (run i (midLen h b))=b (run (b 2) (h-1)) := by
  obtain ⟨_,V,F⟩ := narrow M
  have f : phase (2*h+2)=1 := by unfold phase; split <;> omega
  have X : run i (midLen h b)≤h+2 ∧ run i (midLen h b)≠3 := by
    rw [descend]
    unfold midLen; (repeat' split) <;> omega
  have R : phase (run i (midLen h b))=1 := by
    rw [rotate]
    have G : phase i=1 := by rcases hi with e|e <;> rw [e] <;> omega
    unfold midLen; split <;> omega
  obtain ⟨U,D⟩ := lowStep M X.1 X.2 R
  rw [a,show phase 1=1 by decide] at D
  have K : b (run i (midLen h b))≠h+2 := by
    intro e; rw [e] at D; unfold phase at D; split at D <;> omega
  have E : run (b (run i (midLen h b))) (h-1)=2 := by
    rw [descend,if_neg (by omega),D]; omega
  unfold W
  rw [E]

theorem case210 (M : Model h b) (big : 6≤h) (r : h%3=2)
    (z : b 0=2) (a : b 1=1) (t : b 2=h+2)
    (A : W b h h 0=2) (B : W b h h 1=2*h+2) (C : W b h h 2=b (h+3)) :
    Upper (2*h+3) b := by
  obtain ⟨_,V,F⟩ := narrow M
  have f : phase (2*h+2)=1 := by unfold phase; split <;> omega
  have q : phase (h+2)=0 := by unfold phase; split <;> omega
  have hit (i : Nat) (u : i≤h+2) (g : phase i=0) :
      run (b i) (h-1)=0 ∧ run (b i) (h-2)=2 := by
    obtain ⟨L,R⟩ := lowStep M u (by intro e; rw [e] at g; contradiction) g
    rw [z,show phase 2=2 by decide] at R
    have D : b i≤h := by unfold phase at R; split at R <;> omega
    rw [descend,descend,if_neg (by omega),if_neg (by omega),R]; omega
  have D (i : Nat) (hi : i≤h+2) (g : phase i=0) : W b h h i=2 := by
    unfold W
    rw [(hit _ hi g).1,z,cycle (x:=2) (y:=0) (by decide) (by omega),z]
  apply transfer
  refine ⟨[h-2,h,h-1,h-1,midLen h b,h-1,h-1,h,h-2],2,
    by simp [cost,midLen]; split <;> omega,?_⟩
  intro x hx
  let v := run (b (run x (h-2))) h
  have L : v≤2 ∨ (v≤h+2 ∧ phase v=0) := by
    unfold v
    let m := run x (h-2)
    have U : m≤h+4 := by unfold m; rw [descend]; split <;> omega
    change run (b m) h≤2 ∨ _
    by_cases e : m≤h+2 ∧ m≠3
    · have := M.bound m e.1 e.2
      left; rw [descend,if_neg (by omega)]; omega
    have K : phase (b m)=1 := by
      have : m=3 ∨ m=h+3 ∨ m=h+4 := by omega
      rcases this with E|E|E
      · rw [E,M.three,f]
      · rw [E,F,f]
      have P := M.law m (by omega) (by omega)
      unfold Law at P
      rw [P,show phase m=1 by unfold phase; split <;> omega,a]; decide
    have := M.valid m (by omega)
    right
    change run (b m) h≤h+2 ∧ phase (run (b m) h)=0
    rw [rotate,K,descend]; split <;> omega
  let y := W b h h v
  have R : y=2 ∨ y=2*h+2 ∨ y=b (h+3) := by
    unfold y
    rcases L with L|⟨l,g⟩
    · have : v=0 ∨ v=1 ∨ v=2 := by omega
      rcases this with e|e|e <;> rw [e] <;> omega
    exact .inl (D v l g)
  let w := W b h h (run y (midLen h b))
  have E : w=b (h+3) ∨ w=2*h+2 := by
    unfold w
    rcases R with e|g
    · rw [e,cycle (x:=2) (y:=2) (by decide) (by unfold midLen; split <;> omega),C]; omega
    rw [midTwo M big r a (Or.symm g),t,Adjacent.fall (by omega),show h+2-(h-1)=3 by omega,M.three]
    omega
  change run (b (run w h)) (h-2)=2
  have K : phase w=1 := by rcases E with e|e <;> rw [e] <;> omega
  exact (hit _ (by rw [descend]; split <;> omega) (by rw [rotate,K]; omega)).2
#print axioms case102
#print axioms case210
end Binary.EqBlock
