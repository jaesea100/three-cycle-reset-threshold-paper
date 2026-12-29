import GridFive
namespace Binary
variable {p h : Nat} {b : Nat → Nat}

theorem Walk.impossible (M : Walk.Setup p h b) : False := by
  rcases Walk.shortGrid M with e|⟨e,J⟩
  · subst h; exact Walk.two (Walk.reduce M)
  subst h; exact Walk.five (Walk.reduce M) J

theorem otherJump (hp : 3≤p) (v : Valid (p+3) b) (s : Sync (p+3) b)
    (miss : ∀ i<3, b i≠p+2) (low : b 1≤2) : Upper (p+3) b := by
  apply Classical.byContradiction
  intro no
  rcases indirectShape hp v s no miss with E|⟨d,D,_,_,_,G,Q,O⟩
  · omega
  have U := v 3 (by omega)
  have e : 2*d<p := by
    by_cases q : b 3=p+2
    · exact False.elim (no (secondPeak hp v s miss q))
    omega
  have K := (G.prev (by omega)).2.1
  have L := (K.prev (by omega)).2.1
  have := (L.prev (by omega)).1
  exact Walk.impossible (p:=p) (h:=d) (b:=b) ⟨D,by omega,G,v,s,no,O⟩

theorem sharp_after_uniform (n : Nat) (hn : 6≤n)
    (high : ∀ p b, DirectResidual p b → Upper (p+3) b)
    (many : ∀ p, 3≤p → ∀ b, IndirectResidual p b → b 3<p+2 → 3≤b 1 → Upper (p+3) b) :
    (∀ k, Universal n k → 5*n-13≤k) ∧ Universal n (5*n-13) := by
  apply sharp_after_second n hn high
  intro p hp b M q
  by_cases e : 3≤b 1
  · exact many p hp b M q e
  exact otherJump hp M.valid M.sync M.miss (by omega)
#print axioms Walk.impossible
#print axioms otherJump
#print axioms sharp_after_uniform
end Binary
