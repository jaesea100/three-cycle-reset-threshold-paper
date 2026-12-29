import GridLow
namespace Binary.Walk
open DoubleJump
variable {h p : Nat} {b : Nat → Nat}

theorem Shape.asOne (M : Shape p h b) {i : Nat} (hi : i≤h+2) (n : i≠3)
    (f : phase i=1) : eval b (w b h p) i=p-h+2 := by
  have := M.size
  have := M.many
  have := M.res
  have G := M.grid.before (t:=h) (by omega) (by simp)
  have U := exitOnly M.toSetup G (by omega) (by omega) _ hi (by omega)
  have V := M.same (i:=i) (by omega) (by omega)
  have X : b i≠h+2 := by intro e; rw [e,f] at V; unfold phase at V; split at V <;> omega
  have E : run (b i) (h-1)=run (b 1) (h-1) := by
    rw [descend,if_neg (by omega),V,f,M.one,descend,if_neg (by omega)]; rfl
  rw [← M.c,Wstep M.toSetup M.grid (by omega),Wstep M.toSetup M.grid (by omega) 1,E]

theorem high (M : Shape p h b) (big : 8≤h) (large : p-h+2<b (p-h+3)) : False := by
  have L := M.many
  have R := M.res
  have F := M.jumpPhase
  have T := M.top
  have B := M.below
  let j := b (p-h+3)
  let d := j-(p-h+2)
  let k := if d=2 then 4 else 1
  have D : j=p-h+2+d ∧ 2≤d ∧ d≤h-3 ∧ d%3=2 := by
    unfold d j
    unfold phase at F; (repeat' split at F) <;> omega
  have K : k%3=1 ∧ 1≤k ∧ k≤4 ∧ d≠k+1 := by unfold k; split <;> omega
  let m := p-h+k
  have mid (i : Nat) (I : i=j ∨ i=p+2) : eval b (w b h p) (run i m)=p-h+2 := by
    have A : phase i=phase (p+2) := by rcases I with e|e <;> rw [e]; exact F
    apply M.asOne
    · unfold m; rw [descend]; split <;> omega
    · unfold m; rw [descend]; split <;> omega
    unfold m; rw [rotate,A]; omega
  let A := fun q => List.replicate q false
  let v := w b h p
  apply M.no
  refine ⟨A p ++ (v ++ (A m ++ (v ++ (A (d-1) ++ ([true] ++ A (p-h+d)))))),?_,2,?_⟩
  · simp [A,v,m,M.len]; omega
  intro x hx
  let y := eval b v (run (eval b v (run x p)) m)
  have E : y=p-h+2 ∨ y=j := by
    unfold y v
    rcases M.triple hx with e|e|e
    · left; rw [e]; exact mid _ (.inl rfl)
    · right
      have H : run (p-h+2) m=0 := by
        unfold m; rw [Adjacent.land (by omega) (by omega)]; omega
      rw [e,H,M.a]
    left; rw [e]; exact mid _ (.inr rfl)
  simp only [app,A,descent]
  change run (b (run y (d-1))) (p-h+d)=2
  rcases E with e|e
  · let i := run (p-h+2) (d-1)
    have I : i=p-h+2-(d-1) := by unfold i; rw [Adjacent.fall (by omega)]
    have G := (M.grid.prev (by omega)).2.1
    have U := exitOnly M.toSetup G (by omega) (by omega) i (by omega) (by omega)
    have H := M.same (i:=i) (by omega) (by omega)
    rw [e]
    change run (b i) _=2
    rw [descend,if_neg (by omega),H,I]
    unfold phase; split <;> omega
  rw [e,Adjacent.fall (x:=j) (by omega),show j-(d-1)=p-h+3 by omega,descend,
    if_neg (by unfold j at D; omega),F]; omega

theorem shortGrid (M : Setup p h b) : h=2 ∨ (h=5 ∧ b (p-h+3)=p-1) := by
  have S := reduce M
  have := S.res
  have := M.size
  have := M.many
  have := S.below
  by_cases e : h=2
  · exact .inl e
  have J : p-h+2<b (p-h+3) := Nat.lt_of_not_ge (low S (by omega))
  have U : h<8 := Nat.lt_of_not_ge (fun big => high S big J)
  have F := S.jumpPhase
  unfold phase at F; (repeat' split at F) <;> omega
#print axioms shortGrid
end Binary.Walk
