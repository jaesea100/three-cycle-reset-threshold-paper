import Rotation
namespace Binary
open DoubleJump
variable {b : Nat → Nat} {p : Nat}
def proj (p : Nat) (b : Nat → Nat) (w : Word) (x : Nat) :=
  (phase (eval b w x)+p)%3

def Pattern (F : Nat → Nat) :=
  (F 0=0 ∧ F 1=2 ∧ F 2=2 ∧ F 3≠2) ∨
  (F 0=2 ∧ F 1=0 ∧ F 2=0 ∧ F 3=1) ∨
  (F 0=2 ∧ F 1=1 ∧ F 2=2 ∧ F 3=0) ∨
  (F 0=2 ∧ F 1=2 ∧ F 2=0 ∧ F 3=1) ∨
  (F 0=2 ∧ F 1=2 ∧ F 2=1 ∧ F 3≠2)

def plan (F : Nat → Nat) (s r e d : Nat) :=
  s≤1 ∧ r≤2 ∧ (s+e<r → r=2) ∧ e≤2 ∧ (e=0 ∨ (e=1 ∧ d≠2) ∨ (e=2 ∧ d=1)) ∧
  ∀ x < 3+s, F ((F x+r)%3)=d ∧ (s+e<r → F x=2 → F 3=d)

theorem trimmed (hp : 3≤p) (h : Valid (p+3) b) (w : Word) (hw : w.length≤p+1)
    {s r e d : Nat} (pl : plan (proj p b w) s r e d) : Upper (p+3) b := by
  obtain ⟨hs,hr,hr2,he,hd,H⟩ := pl
  let m := if s+e<r then p+r-3 else p+r
  have hm : m≤p+s+e ∧ (m=p+r ∨ (s+e<r ∧ m+3=p+r)) := by unfold m; split <;> omega
  let A := fun k => List.replicate k false
  refine ⟨A (p-s) ++ (w ++ (A m ++ (w ++ A (p-e)))),?_,(d+3-e)%3,?_⟩
  · simp [A]; omega
  intro x hx
  simp only [app,A,descent]
  let i := run x (p-s)
  have hi : i < 3+s := by unfold i; rw [descend]; split <;> omega
  obtain ⟨f,g⟩ := H i hi
  have hu := closed h w (x:=i) (by omega)
  let y := run (eval b w i) m
  have hy : y < p+3 := by have := cap (eval b w i) m; unfold y; omega
  have fy : proj p b w y = d := by
    unfold y
    rw [descend]
    split
    · rename_i a
      have E : eval b w i - m = 3 := by omega
      rw [E]
      apply g (by omega)
      unfold proj phase
      split <;> omega
    · rw [show (phase (eval b w i)+m)%3 = (proj p b w i+r)%3 by unfold proj; omega]
      exact f
  have hz := closed h w hy
  change run (eval b w y) (p-e) = _
  rw [descend,if_neg]
  · unfold proj at fy; omega
  intro big
  unfold proj phase at fy
  split at fy <;> omega

def lookup (a b c d x : Nat) := if x=3 then d else pick a b c x

def plans (F : Nat → Nat) :=
  plan F 0 0 0 0 ∨ plan F 0 0 0 1 ∨ plan F 0 0 0 2 ∨
  plan F 0 1 1 0 ∨ plan F 0 1 1 1 ∨ plan F 1 1 0 2 ∨
  plan F 0 2 0 0 ∨ plan F 0 2 2 1 ∨ plan F 0 2 0 2 ∨ plan F 1 2 1 0

set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem classify : ∀ a < 3, ∀ b < 3, ∀ c < 3, ∀ d < 3,
    a=b ∨ a=c ∨ b=c → Pattern (lookup a b c d) ∨ plans (lookup a b c d) := by
  unfold Pattern plans plan
  decide +kernel

theorem realize (hp : 3≤p) (h : Valid (p+3) b) (w : Word) (hw : w.length≤p+1)
    {s r e d : Nat} (pl : plan (fun x => proj p b w (if x<4 then x else 2)) s r e d) :
    Upper (p+3) b := by
  apply trimmed hp h w hw (s:=s) (r:=r) (e:=e) (d:=d)
  obtain ⟨a,br,c,g,k,f⟩ := pl
  refine ⟨a,br,c,g,k,?_⟩
  intro x hx
  simpa only [if_pos (show x<4 by omega),if_pos (show (proj p b w x+r)%3<4 by omega),
    if_pos (show 3<4 by decide)] using f x hx

theorem restrictWord (hp : 3≤p) (h : Valid (p+3) b) (no : ¬Upper (p+3) b)
    (w : Word) (hw : w.length≤p+1) (bad : Bad b w) : Pattern (proj p b w) := by
  let F := proj p b w
  have sm (x : Nat) : F x < 3 := Nat.mod_lt _ (by decide)
  have dup : F 0=F 1 ∨ F 0=F 2 ∨ F 1=F 2 := by
    unfold F proj
    rcases duplicate bad with q|q|q <;> rw [q] <;> simp
  have cl := classify _ (sm 0) _ (sm 1) _ (sm 2) _ (sm 3) dup
  rcases cl with pat | pl
  · exact pat
  have E : lookup (F 0) (F 1) (F 2) (F 3) = (fun x => F (if x<4 then x else 2)) := by
    funext x
    by_cases q : x<4
    · have : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
      rcases this with e|e|e|e <;> subst x <;> rfl
    simp [lookup,pick,q,show x≠3 by omega,show x≠0 by omega,show x≠1 by omega]
  rw [E] at pl
  exfalso
  apply no
  rcases pl with z|z|z|z|z|z|z|z|z|z <;> exact realize hp h w hw z

theorem remaining (hp : 3≤p) (h : Valid (p+3) b) (s : Sync (p+3) b)
    (no : ¬Upper (p+3) b) :
    ∃ w : Word, w.length=p+1 ∧ Bad b w ∧ Pattern (proj p b w) := by
  obtain ⟨w,bad,short⟩ := shortest s
  have k := dimension h w bad short
  have lo : ¬w.length≤p := fun e => no (shortUpper h w bad e)
  exact ⟨w,by omega,bad,restrictWord hp h no w k bad⟩
#print axioms remaining
end Binary
