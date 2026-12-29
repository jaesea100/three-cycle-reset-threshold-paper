import GridHigh
namespace Binary.Walk
open DoubleJump
variable {h p : Nat} {b : Nat → Nat}
def B (b : Nat → Nat) (h i : Nat) := run (b i) (h-1)
def post (b : Nat → Nat) (h i : Nat) := b (run i (h-1))
theorem Shape.comm (M : Shape p h b) (x : Nat) :
    eval b (w b h p) (B b h x)=post b h (eval b (w b h p) x) := by
  have := M.many
  have := M.size
  have E : jump b (h-1) ++ blocks b h p=blocks b h p ++ jump b (h-1) := by
    conv => lhs; rw [step M.toSetup M.grid (by omega)]
    conv => rhs; rw [front M.toSetup M.grid (by omega)]
    rw [List.append_assoc]
  unfold B post w
  rw [← jumpEval (b:=b)]
  simp only [app]
  change b (eval b (blocks b h p) (eval b (jump b (h-1)) x))=_
  rw [← app,E,app,jumpEval]; rfl

theorem Shape.third (M : Shape p h b) :
    run (eval b (w b h p) (B b h (B b h (B b h 0)))) p=2 := by
  have := M.many
  have := M.size
  have := M.res
  have D := M.below
  have Q := M.top
  have F := M.jumpPhase
  let j := b (p-h+3)
  let x := run j (h-1)
  let y := run (b x) (h-1)
  let z := run (b y) (h-1)
  have X : x≤p-h := by unfold x j; rw [descend]; split <;> omega
  have f : (phase x+p)%3=0 := by unfold x j; rw [rotate,F]; omega
  have N : x≠p-h-h+3 := by intro e; rw [e] at f; unfold phase at f; split at f <;> omega
  have G := (M.grid.prev (by omega)).2.1
  have U := exitOnly M.toSetup G (by omega) (by omega) x (by omega) N
  have A := M.same (i:=x) (by omega) (by omega)
  have L : b x≤p-h := by
    have E : (phase (b x)+p)%3=0 := by rw [A,f]
    unfold phase at E; split at E <;> omega
  have Y : y≤p-h-h+1 := by unfold y; rw [descend]; split <;> omega
  have g : (phase y+p)%3=1 := by unfold y; rw [rotate,A]; omega
  have V := exitOnly M.toSetup G (by omega) (by omega) y (by omega) (by omega)
  have C := M.same (i:=y) (by omega) (by omega)
  have Z : z≤p-h-h+3 := by unfold z; rw [descend]; split <;> omega
  have H := M.same (i:=z) (by omega) (by omega)
  have := M.valid z (by omega)
  rw [M.comm,M.comm,M.comm,M.a]
  change run (b z) p=2
  rw [descend,if_neg (by omega),H]
  unfold z; rw [rotate,C]; omega

theorem Shape.simple (M : Shape p h b) (e : b 4=h+2) : False := by
  have := M.size
  have := M.many
  have := M.below
  have := M.res
  have F := M.jumpPhase
  have Q := M.top
  have E : eval b (w b h p) 4=eval b (w b h p) 0 := by
    rw [Wstep M.toSetup M.grid (by omega),Wstep M.toSetup M.grid (by omega) 0,e,M.zero]
  let A := fun q => List.replicate q false
  let v := w b h p
  apply M.no
  refine ⟨A p ++ (v ++ (A (p-2) ++ (v ++ A p))),?_,2,?_⟩
  · simp [A,v,M.len]; omega
  intro x hx
  simp only [app,A,v,descent]
  have O : run (eval b (w b h p) 0) p=2 := by rw [M.a,descend,if_neg (by omega),F]; exact Q
  have T : run (eval b (w b h p) 2) p=2 := by rw [M.d,descend,if_neg (by omega)]; exact Q
  rcases M.triple hx with y|y|y
  · rw [y,show run (b (p-h+3)) (p-2)=0 by rw [descend,if_neg (by omega),F]; omega]; exact O
  · rw [y,show run (p-h+2) (p-2)=2 by rw [Adjacent.land (by omega) (by omega)]; omega]; exact T
  rw [y,show run (p+2) (p-2)=4 by rw [Adjacent.fall (by omega)]; omega,E]; exact O

theorem Shape.firstBounds (M : Shape p h b) {i : Nat} (hi : i≤h+2) (ne : i≠3) :
    b i≤h+2 ∧ phase (b i)=phase i := by
  have := M.size
  have := M.many
  have G := M.grid.before (t:=h) (by omega) (by simp)
  exact ⟨exitOnly M.toSetup G (by omega) (by omega) _ hi (by omega),M.same (by omega) (by omega)⟩

theorem Shape.secondBounds (M : Shape p h b) {i : Nat} (hi : i≤h+h+2) (ne : i≠h+3) :
    b i≤h+h+2 ∧ phase (b i)=phase i := by
  have := M.size
  have := M.many
  have G := M.grid.before (t:=h+h) (by omega) (by rw [Nat.add_mod_right,Nat.mod_self])
  exact ⟨exitOnly M.toSetup G (by omega) (by omega) _ hi (by omega),M.same (by omega) (by omega)⟩

theorem Shape.three (M : Shape p h b) : b 3=h+h+2 := by
  have := M.size
  have := M.many
  have G := M.grid.before (t:=h+h) (by omega) (by rw [Nat.add_mod_right,Nat.mod_self])
  have E := up M.toSetup G (by omega) (by omega)
  rwa [show h+h-h-h+3=3 by omega] at E
#print axioms Shape.third
end Binary.Walk
