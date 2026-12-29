import GridShape
namespace Binary.Walk
open DoubleJump
variable {h p t : Nat} {b : Nat → Nat}

theorem Shape.len (M : Shape p h b) : (w b h p).length=p+1 := by
  simp [w,length M.toSetup M.grid]

theorem Shape.triple (M : Shape p h b) {x : Nat} (hx : x<p+3) :
    let y := eval b (w b h p) (run x p)
    y=b (p-h+3) ∨ y=p-h+2 ∨ y=p+2 := by
  dsimp only
  have : run x p=0 ∨ run x p=1 ∨ run x p=2 := by rw [descend]; split <;> omega
  rcases this with e|e|e <;> simp [e,M.a,M.c,M.d]

theorem Shape.top (M : Shape p h b) : (phase (p+2)+p)%3=2 := by
  have := M.many
  unfold phase; split <;> omega

theorem Shape.follow (M : Shape p h b) (G : Grid b h t) (l : 0<t) (u : t≤p)
    {x : Nat} (hx : x≤2*h+2) (n : x≠h+3) (f : phase x=2) :
    let y := eval b (blocks b h t) x
    y≤t+2 ∧ (phase y+t)%3=2 := by
  have D := M.size
  have L := M.many
  have R := M.res
  induction G with
  | start => omega
  | @step t g P ih =>
    dsimp only
    rw [step M.toSetup (.step g P) l,Nat.add_sub_cancel,app,jumpEval]
    let y := eval b (blocks b h t) x
    have K : b y≤t+2*h+2 ∧ (phase (b y)+t)%3=2 := by
      by_cases e : t=0
      · subst t
        have E : blocks b h 0=[] := by rw [blocks,if_neg (by omega)]
        unfold y; rw [E]
        change b x≤0+2*h+2 ∧ (phase (b x)+0)%3=2
        have U := M.grid.before (t:=h+h) (by omega) (by rw [Nat.add_mod_right,Nat.mod_self])
        have := exitOnly M.toSetup U (by omega) (by omega) x (by omega) (by omega)
        rw [M.same (by omega) (by omega),f]; omega
      have I : y≤t+2 ∧ (phase y+t)%3=2 := ih (by omega) (by omega)
      rw [M.same (by omega) (by omega)]
      exact ⟨by have := P.2.2 _ I.1; omega,I.2⟩
    change run (b y) (h-1)≤t+h+2 ∧ _
    have F : (phase (run (b y) (h-1))+(t+h))%3=2 := by rw [rotate]; omega
    refine ⟨?_,F⟩
    have := cap (b y) (h-1)
    unfold phase at F; split at F <;> omega

theorem Shape.finish (M : Shape p h b) {x : Nat} (hx : x≤2*h+2)
    (n : x≠h+3) (f : phase x=2) : run (eval b (w b h p) x) p=2 := by
  have := M.size
  have := M.many
  have := M.res
  let y := eval b (blocks b h p) x
  have E : y≤p+2 ∧ (phase y+p)%3=2 := M.follow M.grid (by omega) (Nat.le_refl _) hx n f
  have N : y≠p-h+3 := by
    intro e
    have F := E.2
    rw [e] at F; unfold phase at F; split at F <;> omega
  rw [w,app]
  change run (b y) p=2
  have := M.valid y (by omega)
  rw [descend,if_neg (by omega),M.same E.1 N]; exact E.2

theorem low (M : Shape p h b) (big : 5≤h) (small : b (p-h+3)≤p-h+2) : False := by
  have L := M.many
  have R := M.res
  have F := M.jumpPhase
  have T := M.top
  let k := p-2*h+1
  have zero : run (b (run (b (p-h+3)) (h-1))) k=0 := by
    let i := run (b (p-h+3)) (h-1)
    have E : (phase i+p)%3=0 := by unfold i; rw [rotate,F]; omega
    have H : i≤p-h-h+2 := by
      have U : i≤p-h-h+3 := by unfold i; rw [descend]; split <;> omega
      unfold phase at E; split at E <;> omega
    have N : i≠p-h-h-h+3 := by unfold phase at E; split at E <;> omega
    have G := ((M.grid.prev (by omega)).2.1.prev (by omega)).2.1
    have := exitOnly M.toSetup G (by omega) (by omega) i H N
    change run (b i) k=0
    unfold k; rw [descend,if_neg (by omega),M.same (by omega) (by omega)]; omega
  let A := fun d => List.replicate d false
  let v := w b h p
  apply M.no
  refine ⟨A p ++ (v ++ (A (h-1) ++ ([true] ++ (A k ++ (v ++ A p))))),?_,2,?_⟩
  · simp [A,v,k,M.len]; omega
  intro x hx
  simp only [app,A,descent]
  change run (eval b v (run (b (run (eval b v (run x p)) (h-1))) k)) p=2
  unfold v
  rcases M.triple hx with e|e|e
  · rw [e,zero,M.a,descend,if_neg (by omega),F]; exact T
  · rw [e,Adjacent.fall (x:=p-h+2) (by omega),show p-h+2-(h-1)=p-h-h+3 by omega,
      up M.toSetup M.grid (by omega) (by omega)]
    apply M.finish
    · unfold k; rw [descend]; split <;> omega
    · unfold k; rw [descend]; split <;> omega
    unfold k; rw [rotate]; omega
  rw [e,Adjacent.fall (x:=p+2) (by omega),show p+2-(h-1)=p-h+3 by omega]
  apply M.finish
  · unfold k; rw [descend]; split <;> omega
  · unfold k; rw [descend]; split <;> omega
  unfold k; rw [rotate,F]; omega
#print axioms low
end Binary.Walk
