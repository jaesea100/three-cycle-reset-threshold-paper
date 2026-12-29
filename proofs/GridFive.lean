import GridTwo
namespace Binary.Walk
open DoubleJump
variable {p : Nat} {b : Nat → Nat}

theorem drop (M : Shape p 5 b) (J : b (p-5+3)=p-1)
    (four : b 4=0 ∨ b 4=4) (seven : b 7=0) : False := by
  have L := M.many
  let A := fun q => List.replicate q false
  let v := w b 5 p
  let t := p-5
  have j : run (b (p-5+3)) t=4 := by unfold t; rw [J,Adjacent.fall (by omega)]; omega
  have k : run (p-5+2) t=2 := by unfold t; rw [Adjacent.land (by omega) (by omega)]; omega
  have T : run (p+2) t=7 := by unfold t; rw [Adjacent.fall (by omega)]; omega
  apply M.no
  refine ⟨A p ++ (v ++ (A t ++ ([true] ++ (A 3 ++ (v ++ (A t ++ ([true] ++ A 2))))))),?_,2,?_⟩
  · simp [A,v,t,M.len]; omega
  intro x hx
  let i := run (b (run (eval b v (run x p)) t)) 3
  have I : i=0 ∨ i=2 := by
    unfold i v
    rcases M.triple hx with e|e|e
    · rcases four with f|f <;> rw [e,j,f] <;> decide
    · rw [e,k,M.two]; decide
    rw [e,T,seven]; decide
  simp only [app,A,descent]
  change run (b (run (eval b v i) t)) 2=2
  unfold v
  rcases I with e|e
  · rcases four with f|f <;> rw [e,M.a,j,f] <;> decide
  rw [e,M.d,T,seven]; decide

theorem noDrop (M : Shape p 5 b) : b 6≠3 ∧ b 7≠4 ∧ b 11≠8 := by
  have L := M.many
  have G := M.grid.before (t:=5) (by omega) (by decide)
  have H := M.grid.before (t:=10) (by omega) (by decide)
  have K := M.grid.before (t:=15) (by omega) (by decide)
  have U := up M.toSetup K (by decide) (by omega)
  change b 8=17 at U
  have V := M.three
  change b 3=12 at V
  have early (w : Word) (l : w.length≤5) (e : eval b w 0=12) : False := by
    have := fence M.valid M.sync M.no (cover M.toSetup G (by omega)) (by omega)
      (z:=12) ⟨w,l,0,by decide,e⟩
    omega
  constructor
  · intro e
    apply early [true,false,true,true] (by decide)
    change b (b (first (b 0)))=12
    rw [M.zero,show first (5+2)=6 by decide,e,V]
  constructor
  · intro e
    apply early [true,true,false,true] (by decide)
    change b (first (b (b 0)))=12
    rw [M.zero,e,show first 4=3 by decide,V]
  intro e
  let v := jump b 4 ++ (jump b 1 ++ [true,true])
  have E : eval b v 0=17 := by
    unfold v; rw [app,app,jumpEval,jumpEval,M.zero,show run (5+2) 4=3 by decide,V]
    change b (b 11)=17
    rw [e,U]
  have := fence M.valid M.sync M.no (cover M.toSetup H (by omega)) (by omega)
    (z:=17) ⟨v,by simp [v,jump],0,by decide,E⟩
  omega

theorem five (M : Shape p 5 b) (J : b (p-5+3)=p-1) : False := by
  have L := M.many
  obtain ⟨n,m,o⟩ := noDrop M
  have a : b 4=0 ∨ b 4=4 := by
    obtain ⟨l,q⟩ := M.firstBounds (i:=4) (by decide) (by decide)
    have N : b 4≠7 := M.simple
    unfold phase at q; (repeat' split at q) <;> omega
  have seven : b 7=7 := by
    obtain ⟨l,q⟩ := M.firstBounds (i:=7) (by decide) (by decide)
    have N : b 7≠0 := drop M J a
    unfold phase at q; (repeat' split at q) <;> omega
  have six : B b 5 6=2 := by
    obtain ⟨l,q⟩ := M.firstBounds (i:=6) (by decide) (by decide)
    have : b 6=1 ∨ b 6=6 := by unfold phase at q; (repeat' split at q) <;> omega
    unfold B; rcases this with e|e <;> rw [e] <;> decide
  have eleven : B b 5 11=0 ∨ B b 5 11=7 := by
    obtain ⟨l,q⟩ := M.secondBounds (i:=11) (by decide) (by decide)
    have : b 11=2 ∨ b 11=5 ∨ b 11=11 := by unfold phase at q; (repeat' split at q) <;> omega
    unfold B; rcases this with e|e|e <;> rw [e] <;> decide
  have b0 : B b 5 0=3 := by unfold B; rw [M.zero]; decide
  have b3 : B b 5 3=8 := by unfold B; rw [M.three]; decide
  have w7 : eval b (w b 5 p) 7=eval b (w b 5 p) 0 := by
    rw [Wstep M.toSetup M.grid (by omega),Wstep M.toSetup M.grid (by omega) 0,seven,M.zero]
  let A := fun q => List.replicate q false
  let v := w b 5 p
  apply M.no
  refine ⟨A p ++ (v ++ (A (p-9) ++ (jump b (5-1) ++ (v ++ A p)))),?_,2,?_⟩
  · simp [A,v,jump,M.len]; omega
  intro x hx
  let i := run (eval b v (run x p)) (p-9)
  have I : i=6 ∨ i=8 ∨ i=11 := by
    unfold i v
    rcases M.triple hx with e|e|e <;> rw [e,descend] <;> split <;> omega
  simp only [A,app,descent,jumpEval]
  change run (eval b (w b 5 p) (B b 5 i)) p=2
  have K := M.top
  have F := M.jumpPhase
  rcases I with e|e|e
  · rw [e,six,M.d,descend,if_neg (by omega)]; exact K
  · have := M.third
    rw [b0,b3] at this; rw [e]; exact this
  rw [e]
  have D : run (eval b (w b 5 p) 0) p=2 := by rw [M.a,descend,if_neg (by omega),F]; exact K
  rcases eleven with q|q
  · rw [q]; exact D
  rw [q,w7]; exact D
#print axioms five
end Binary.Walk
