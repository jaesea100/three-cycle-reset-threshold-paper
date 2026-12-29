import GridExtra
namespace Binary.Walk
open DoubleJump
variable {p : Nat} {b : Nat → Nat}

theorem two (M : Shape p 2 b) : False := by
  have L := M.many
  have U := M.below
  have T := M.top
  have F := M.jumpPhase
  have a : b 4=0 := by
    obtain ⟨l,q⟩ := M.firstBounds (i:=4) (by decide) (by decide)
    have n : b 4≠4 := M.simple
    unfold phase at q; (repeat' split at q) <;> omega
  have six : B b 2 6=2 ∨ B b 2 6=5 := by
    obtain ⟨l,q⟩ := M.secondBounds (i:=6) (by decide) (by decide)
    have : b 6=1 ∨ b 6=3 ∨ b 6=6 := by unfold phase at q; (repeat' split at q) <;> omega
    unfold B
    rcases this with e|e|e <;> rw [e] <;> decide
  have b0 : B b 2 0=3 := by unfold B; rw [M.zero]; decide
  have b1 : B b 2 1=2 := by unfold B; rw [M.one]; decide
  have b2 : B b 2 2=0 := by unfold B; rw [M.two]; decide
  have b3 : B b 2 3=5 := by unfold B; rw [M.three]; decide
  have b4 : B b 2 4=1 := by unfold B; rw [a]; decide
  let A := fun q => List.replicate q false
  let v := w b 2 p
  let D := jump b (2-1)
  apply M.no
  refine ⟨A p ++ (v ++ (A (p-4) ++ (D ++ (D ++ (v ++ A p))))),?_,2,?_⟩
  · simp [A,D,v,jump,M.len]; omega
  intro x hx
  let i := run (eval b v (run x p)) (p-4)
  have I : i=1 ∨ i=3 ∨ i=4 ∨ i=6 := by
    unfold i v
    rcases M.triple hx with e|e|e <;> rw [e,descend] <;> split <;> omega
  simp only [A,D,app,descent,jumpEval]
  change run (eval b v (B b 2 (B b 2 i))) p=2
  have K : B b 2 (B b 2 i)=0 ∨ B b 2 (B b 2 i)=2 ∨
      B b 2 (B b 2 i)=B b 2 (B b 2 (B b 2 0)) := by
    rw [b0,b3]
    rcases I with e|e|e|e
    · rw [e,b1,b2]; omega
    · rw [e,b3]; omega
    · rw [e,b4,b1]; omega
    rcases six with s|s <;> rw [e,s] <;> omega
  unfold v
  rcases K with e|e|e
  · rw [e,M.a,descend,if_neg (by omega),F]; exact T
  · rw [e,M.d,descend,if_neg (by omega)]; exact T
  rw [e]; exact M.third
#print axioms two
end Binary.Walk
