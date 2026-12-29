import Collision
namespace Binary
open DoubleJump
variable {b : Nat → Nat} {p : Nat}
def Bound (p : Nat) (b : Nat → Nat) (l : Nat) :=
  ∃ w : Word, w.length ≤ l ∧ ∃ t, ∀ x < p+3, eval b w x = t

def pick (a b c i : Nat) := if i=0 then a else if i=1 then b else c

set_option maxRecDepth 4096 in
theorem table : ∀ a b c : Fin 3, a=b ∨ a=c ∨ b=c →
    ∃ r : Fin 3, pick a b c ((a.val+r.val)%3) = pick a b c ((b.val+r.val)%3) ∧
      pick a b c ((a.val+r.val)%3) = pick a b c ((c.val+r.val)%3) := by

  intro a b c h
  have cases3 (x : Fin 3) : x=0 ∨ x=1 ∨ x=2 := by omega
  rcases cases3 a with rfl|rfl|rfl <;> rcases cases3 b with rfl|rfl|rfl <;>
    rcases cases3 c with rfl|rfl|rfl <;>
    first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ | revert h; intro h; simp at h

theorem duplicate {w : Word} (bad : Bad b w) :
    phase (eval b w 0)=phase (eval b w 1) ∨ phase (eval b w 0)=phase (eval b w 2) ∨
    phase (eval b w 1)=phase (eval b w 2) := by
    obtain ⟨i,hi,e⟩ := bad
    have ph (x : Nat) : phase (eval b w x) < 3 := by unfold phase; split <;> omega
    have h0 := ph 0
    have h1 := ph 1
    have h2 := ph 2
    unfold test mask at e
    by_cases a : phase (eval b w 0)=i <;> by_cases c : phase (eval b w 1)=i <;>
      by_cases d : phase (eval b w 2)=i <;> simp [a,c,d] at e <;> omega

theorem compress (h : Valid (p+3) b) (w : Word) (bad : Bad b w) :
    ∃ r ≤ 2, Bound p b (3*p+2*w.length+r) := by
  let A := fun k => List.replicate k false
  let F := fun x => eval b (w ++ A p) x
  have Fval (x : Nat) (hx : x<3) : F x = (phase (eval b w x)+p)%3 := by
    have := closed h w (x:=x) (by omega)
    unfold F A
    rw [app,descent,descend,if_neg (by omega)]
  have small (x : Nat) (hx : x<3) : F x < 3 := by rw [Fval x hx]; omega
  have dup : F 0=F 1 ∨ F 0=F 2 ∨ F 1=F 2 := by
    rw [Fval 0 (by decide),Fval 1 (by decide),Fval 2 (by decide)]
    rcases duplicate bad with q|q|q <;> rw [q] <;> simp
  obtain ⟨r,u,v⟩ := table ⟨F 0,small 0 (by decide)⟩ ⟨F 1,small 1 (by decide)⟩
    ⟨F 2,small 2 (by decide)⟩ (by simpa using dup)
  let G := fun x => pick (F 0) (F 1) (F 2) ((F x+r.val)%3)
  refine ⟨r.val,by omega,A p ++ ((w ++ A p) ++ (A r.val ++ (w ++ A p))),?_,G 0,?_⟩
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

theorem shortUpper (h : Valid (p+3) b) (w : Word) (bad : Bad b w) (len : w.length ≤ p) :
    Upper (p+3) b := by
  obtain ⟨r,hr,u,hu,t,ht⟩ := compress h w bad
  exact ⟨u,by omega,t,ht⟩

theorem reduction (h : Valid (p+3) b) (s : Sync (p+3) b) :
    Upper (p+3) b ∨ ((∀ u : Word, u.length ≤ p → ¬Bad b u) ∧
      (∃ w : Word, w.length = p+1 ∧ Bad b w) ∧ Bound p b (5*p+4)) := by
  obtain ⟨w,bad,short⟩ := shortest s
  have k := dimension h w bad short
  by_cases e : w.length ≤ p
  · exact .inl (shortUpper h w bad e)
  obtain ⟨r,hr,u,hu,t,ht⟩ := compress h w bad
  exact .inr ⟨fun v hv => short v (by omega),⟨w,by omega,bad⟩,u,by omega,t,ht⟩
#print axioms shortUpper
#print axioms reduction
end Binary
