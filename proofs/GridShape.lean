import GridWalk
namespace Binary.Walk
open DoubleJump
variable {h p : Nat} {b : Nat → Nat}

theorem outputs (M : Setup p h b) {x y z : Nat} (X : b x=h+2)
    (Y : run (b y) (h-1)=x) (Z : run (b z) (h-1)=y) :
    eval b (w b h p) x=b (p-h+3) ∧ eval b (w b h p) y=p+2 ∧
    eval b (w b h p) z=p-h+2 := by
  have := M.size
  have := M.many
  have G := (M.grid.prev (by omega)).2.1
  have K := (G.prev (by omega)).2.1
  refine ⟨W M M.grid (by omega) (by omega) X,?_,?_⟩
  · rw [Wstep M M.grid (by omega),Y,W M G (by omega) (by omega) X,up M M.grid (by omega) (by omega)]
  rw [Wstep M M.grid (by omega),Z,Wstep M G (by omega),Y,W M K (by omega) (by omega) X,
    up M G (by omega) (by omega)]

structure Shape (p h : Nat) (b : Nat → Nat) : Prop extends Setup p h b where
  res : h%3=2
  zero : b 0=h+2
  one : b 1=1
  two : b 2=2
  jumpPhase : phase (b (p-h+3))=phase (p+2)
  below : b (p-h+3)≤p-1
  a : eval b (w b h p) 0=b (p-h+3)
  c : eval b (w b h p) 1=p-h+2
  d : eval b (w b h p) 2=p+2

theorem reduce (M : Setup p h b) : Shape p h b := by
  have := M.size
  have := M.many
  have P := pattern M
  unfold Pattern proj at P
  have V := M.valid (p-h+3) (by omega)
  have F : (phase (p+2)+p)%3=2 := by unfold phase; split <;> omega
  have K : (phase (p-h+2)+p)%3=(2+h)%3 := by unfold phase; split <;> omega
  have U := phlt (b (p-h+3))
  have T := phlt (p+2)
  rcases form M with ⟨r,z,a,c⟩|⟨r,z,a,c⟩
  · obtain ⟨A,B,C⟩ := outputs M c (y:=0) (z:=1)
      (by rw [z]; exact Two.cycle (by decide) (by omega))
      (by rw [a]; exact Two.cycle (by decide) (by omega))
    rw [A,B,C,extra M c] at P
    have E : (phase (b (p-h+3))+p)%3=0 := by omega
    let i := run (b (p-h+3)) (h-1)
    have N : b (p-h+3)≠p+2 := by intro e; rw [e] at E; omega
    have H := ordinary M i (by unfold i; have := cap (b (p-h+3)) (h-1); omega)
      (by unfold i; rw [descend]; split <;> omega)
    have I : (phase (b i)+1)%3=phase i := by
      unfold Law at H
      rw [H]
      have := phlt i
      have : phase i=0 ∨ phase i=1 ∨ phase i=2 := by omega
      rcases this with e|e|e <;> rw [e] <;> simp [a,c,z,phase] <;> (repeat' split) <;> omega
    have G : phase i=(phase (b (p-h+3))+h-1)%3 := by unfold i; rw [rotate]; omega
    unfold i at I G; omega
  obtain ⟨A,B,C⟩ := outputs M z (y:=2) (z:=1)
    (by rw [c]; exact Two.cycle (by decide) (by omega))
    (by rw [a]; exact Two.cycle (by decide) (by omega))
  rw [A,B,C,extra M z] at P
  have E : phase (b (p-h+3))=phase (p+2) := by omega
  have N : b (p-h+3)≠p+2 := by
    intro e
    rw [e,Adjacent.fall (x:=p+2) (by omega),show p+2-(h-1)=p-h+3 by omega,e] at P
    omega
  refine ⟨M,r,z,a,c,E,?_,A,C,B⟩
  unfold phase at E; (repeat' split at E) <;> omega

theorem Shape.same (M : Shape p h b) {i : Nat} (u : i≤p+2) (n : i≠p-h+3) :
    phase (b i)=phase i := by
  have H := ordinary M.toSetup i u n
  unfold Law at H
  rw [H]
  have := phlt i
  have := M.size
  have := M.res
  have : phase i=0 ∨ phase i=1 ∨ phase i=2 := by omega
  rcases this with e|e|e <;> rw [e] <;> simp [M.zero,M.one,M.two,phase] <;> (repeat' split) <;> omega
#print axioms reduce
end Binary.Walk
