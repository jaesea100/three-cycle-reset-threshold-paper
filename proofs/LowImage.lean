import Defect
namespace Binary
open DoubleJump
variable {p : Nat} {b : Nat → Nat}

theorem lowImage (hp : 3≤p) (w : Word) (hw : w.length≤p+1) (bad : Bad b w)
    (lo : ∀ i<3, eval b w i<p+2) : Upper (p+3) b := by
  let A := fun k => List.replicate k false
  let F := fun x => eval b (w ++ A (p-1)) x
  have Fval (x : Nat) (hx : x<3) : F x = (phase (eval b w x)+(p-1))%3 := by
    have := lo x hx
    unfold F A
    rw [app,descent,descend,if_neg (by omega)]
  have small (x : Nat) (hx : x<3) : F x < 3 := by rw [Fval x hx]; omega
  have dup : F 0=F 1 ∨ F 0=F 2 ∨ F 1=F 2 := by
    rw [Fval 0 (by decide),Fval 1 (by decide),Fval 2 (by decide)]
    rcases duplicate bad with q|q|q <;> rw [q] <;> simp
  obtain ⟨r,u,v⟩ := table ⟨F 0,small 0 (by decide)⟩ ⟨F 1,small 1 (by decide)⟩
    ⟨F 2,small 2 (by decide)⟩ (by simpa using dup)
  let G := fun x => pick (F 0) (F 1) (F 2) ((F x+r.val)%3)
  refine ⟨A p ++ ((w ++ A (p-1)) ++ (A r.val ++ (w ++ A (p-1)))),?_,G 0,?_⟩
  · simp [A]; omega
  intro x hx
  let i := eval b (A p) x
  have hi : i<3 := by unfold i A; rw [descent,descend,if_neg (by omega)]; omega
  rw [app,app,app]
  change F (eval b (List.replicate r.val false) (F i)) = G 0
  have fi := small i hi
  rw [descent,descend,if_neg (by omega),show phase (F i)=F i from if_pos (by omega)]
  have P (z : Nat) (hz : z<3) : F z = pick (F 0) (F 1) (F 2) z := by
    have : z=0 ∨ z=1 ∨ z=2 := by omega
    rcases this with e|e|e <;> rw [e] <;> rfl
  rw [P _ (by omega)]
  change G i = G 0
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with e|e|e <;> rw [e]
  · exact u.symm
  · exact v.symm

theorem mustHitTop (hp : 3≤p) (h : Valid (p+3) b) (no : ¬Upper (p+3) b)
    (w : Word) (hw : w.length≤p+1) (bad : Bad b w) : Hits b w (p+2) := by
  apply Classical.byContradiction
  intro miss
  apply no (lowImage hp w hw bad _)
  intro i hi
  have := closed h w (x:=i) (by omega)
  have ne : eval b w i≠p+2 := fun e => miss ⟨i,hi,e⟩
  omega
#print axioms mustHitTop
end Binary
