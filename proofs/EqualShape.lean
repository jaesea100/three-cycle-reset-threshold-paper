import TwoIntervals
namespace Binary.EqBlock
open DoubleJump
variable {h : Nat} {b : Nat → Nat}

structure Model (h : Nat) (b : Nat → Nat) : Prop where
  size : 2≤h
  res : h%3≠0
  valid : Valid (2*h+3) b
  three : b 3=2*h+2
  law : ∀ i≤2*h+2, i≠h+3 → Law b i
  bound : ∀ i≤h+2, i≠3 → b i≤h+2
  pattern : Pattern (fun i => (phase (Two.W b h h i)+2*h)%3)
  form : (h%3=1 ∧ b 1=0 ∧ ((b 0=h+2 ∧ b 2=2) ∨ (b 0=2 ∧ b 2=h+2))) ∨
    (h%3=2 ∧ b 1=1 ∧ ((b 0=h+2 ∧ b 2=2) ∨ (b 0=2 ∧ b 2=h+2)))

theorem build (v : Valid (2*h+3) b) (s : Sync (2*h+3) b)
    (no : ¬Upper (2*h+3) b) (miss : ∀ i<3, b i≠2*h+2) (T : b 3=2*h+2)
    (low : b 1≤2) (hp : 3≤2*h) : Model h b := by
  have sh := indirectShape hp v s no miss
  rcases sh with A|⟨d,D,u,_,r,_,Q,i,hi,ne,I,O⟩
  · omega
  have E : d=h := by omega
  subst d
  have P : Peak b 0 h := by
    refine ⟨by omega,⟨i,by omega,I⟩,?_⟩
    intro j hj
    by_cases e : j=i
    · subst j; omega
    have := O j (by omega) e; omega
  obtain ⟨B,_,R,_⟩ := twoPeak hp v s no P u T
  refine ⟨D,r,v,T,R,B,?_,?_⟩
  · have C : Covered b 0 := by intro z a c; omega
    have G : Peak b h (2*h) := ⟨u,⟨3,by omega,T⟩,fun y hy => by have := v y (by omega); omega⟩
    let w := jump b (h-1) ++ jump b (h-1)
    have L : w.length=2*h := by simp [w,jump]; omega
    have hit : Hits b w (h+3) := by
      refine ⟨i,hi,?_⟩
      unfold w
      rw [app,jumpEval,jumpEval,I,Adjacent.fall (x:=h+2) (by omega),
        show h+2-(h-1)=3 by omega,T,Adjacent.fall (by omega)]; omega
    have bad := defectBad hp v s no miss (extend v s no (by omega) C P) G
      ⟨3,by omega,by omega,B⟩ w L hit
    have pat := restrictWord hp v no _ (by simp [L]) bad
    have eq : proj (2*h) b (w ++ [true])=fun i => (phase (Two.W b h h i)+2*h)%3 := by
      funext j
      simp only [proj,w,app,jumpEval]; rfl
    rwa [eq] at pat
  have F := R 3 (by omega) (by omega)
  unfold Law at F
  rw [T,show phase 3=1 by decide,show phase (b 1)=b 1 from if_pos low] at F
  have base : Perm3 (fun a => phase (b a)) :=
    good (w:=[true]) (fun a => no (shortUpper v _ a (by simp; omega)))
  have A : phase (b 0)≠phase (b 1) := fun e => by have := base.2 0 (by decide) 1 (by decide) e; omega
  have C : phase (b 2)≠phase (b 1) := fun e => by have := base.2 2 (by decide) 1 (by decide) e; omega
  have K : phase (b 0)≠phase (b 2) := fun e => by have := base.2 0 (by decide) 2 (by decide) e; omega
  rw [show phase (b 1)=b 1 from if_pos low] at A C
  have E : i=0 ∨ i=2 := by omega
  unfold phase at F
  rw [if_neg (by omega)] at F
  rcases E with rfl|rfl
  · have a := O 2 (by decide) (by decide)
    rw [show phase (b 2)=b 2 from if_pos a] at C K
    rw [I] at K
    unfold phase at K; split at K <;> by_cases r1 : h%3=1 <;> omega
  have a := O 0 (by decide) (by decide)
  rw [show phase (b 0)=b 0 from if_pos a] at A K
  rw [I] at K
  unfold phase at K; split at K <;> by_cases r1 : h%3=1 <;> omega

def Cases (h : Nat) (b : Nat → Nat) :=
  (h%3=1 ∧ b 0=h+2 ∧ b 1=0 ∧ b 2=2 ∧ Two.W b h h 0=b (h+3) ∧
    Two.W b h h 1=2*h+2 ∧ Two.W b h h 2=2) ∨
  (h%3=2 ∧ b 0=h+2 ∧ b 1=1 ∧ b 2=2 ∧ Two.W b h h 0=b (h+3) ∧
    Two.W b h h 1=h+2 ∧ Two.W b h h 2=2*h+2) ∨
  (h%3=2 ∧ b 0=2 ∧ b 1=1 ∧ b 2=h+2 ∧ Two.W b h h 0=2 ∧
    Two.W b h h 1=2*h+2 ∧ Two.W b h h 2=b (h+3))

theorem narrow (M : Model h b) : Cases h b ∧ b (h+3)<2*h+2 ∧
    phase (b (h+3))=phase (2*h+2) := by
  have D := M.size
  have V := M.valid (h+3) (by omega)
  have J : run (h+2) (h-1)=3 := by rw [Adjacent.fall (by omega)]; omega
  have T : run (2*h+2) (h-1)=h+3 := by rw [Adjacent.fall (by omega)]; omega
  have Y : Two.W b h h 3=b (run (b (h+3)) (h-1)) := by unfold Two.W; rw [M.three,T]
  have P := M.pattern
  unfold Pattern at P
  dsimp only at P
  have ne : b (h+3)≠2*h+2 := by
    intro E
    rw [Y,E,T,E] at P
    have q : (phase (2*h+2)+2*h)%3=2 := by unfold phase; split <;> omega
    omega
  have G : phase (h+2)=(4+2*(h+2))%3 := if_neg (by omega)
  have F : phase (2*h+2)=(4+2*(2*h+2))%3 := if_neg (by omega)
  have U : phase 2=2 := by decide
  rcases M.form with ⟨r,a,A⟩|⟨r,a,A⟩
  · have Z : run 0 (h-1)=0 := Two.cycle (by decide) (by omega)
    have X : run 2 (h-1)=2 := Two.cycle (by decide) (by omega)
    rcases A with ⟨z,t⟩|⟨z,t⟩
    · have B : Two.W b h h 0=b (h+3) ∧ Two.W b h h 1=2*h+2 ∧ Two.W b h h 2=2 := by
        simp only [Two.W,z,a,t,J,T,M.three,Z,X,and_self]
      rw [B.1,B.2.1,B.2.2] at P
      have := phlt (b (h+3))
      exact ⟨.inl ⟨r,z,a,t,B⟩,by omega,by omega⟩
    have B : Two.W b h h 0=2*h+2 ∧ Two.W b h h 1=h+2 ∧ Two.W b h h 2=b (h+3) := by
      simp only [Two.W,z,a,t,J,T,M.three,Z,X,and_self]
    rw [B.1,B.2.1,B.2.2,Y] at P
    have := phlt (b (h+3))
    have q : phase (b (h+3))=1 := by omega
    have L := M.law (run (b (h+3)) (h-1)) (by have := cap (b (h+3)) (h-1); omega)
      (by rw [descend]; split <;> omega)
    unfold Law at L
    have e : phase (run (b (h+3)) (h-1))=1 := by rw [rotate,q]; omega
    rw [e,a,show phase 0=0 by decide] at L
    omega
  have Z : run 1 (h-1)=2 := Two.cycle (by decide) (by omega)
  have X : run 2 (h-1)=0 := Two.cycle (by decide) (by omega)
  have := phlt (b (h+3))
  rcases A with ⟨z,t⟩|⟨z,t⟩
  · have B : Two.W b h h 0=b (h+3) ∧ Two.W b h h 1=h+2 ∧ Two.W b h h 2=2*h+2 := by
      simp only [Two.W,z,a,t,J,T,M.three,Z,X,and_self]
    rw [B.1,B.2.1,B.2.2] at P
    exact ⟨.inr (.inl ⟨r,z,a,t,B⟩),by omega,by omega⟩
  have B : Two.W b h h 0=2 ∧ Two.W b h h 1=2*h+2 ∧ Two.W b h h 2=b (h+3) := by
    simp only [Two.W,z,a,t,J,T,M.three,Z,X,and_self]
  rw [B.1,B.2.1,B.2.2] at P
  exact ⟨.inr (.inr ⟨r,z,a,t,B⟩),by omega,by omega⟩
#print axioms narrow
end Binary.EqBlock
