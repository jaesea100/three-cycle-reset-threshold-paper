import CloseTail
import Adjacent201
namespace Binary
open DoubleJump
variable {p : Nat} {b : Nat → Nat}

structure Neighbors (p : Nat) (b : Nat → Nat) : Prop where
  size : 12≤p
  valid : Valid (p+3) b
  sync : Sync (p+3) b
  zero : b 0=p+2
  one : b 1=p+1
  two : b 2=p

theorem images201 (H : Neighbors p b) {k : Nat} (lo : 4≤k) (hi : k≤p+2) :
    eval b (triple p k) 0=b k ∧ eval b (triple p k) 1=b (k-1) ∧
    eval b (triple p k) 2=b (k-2) := by
  have hp := H.size
  have fall (x : Nat) (l : p≤x) : run x (p+2-k)=x-(p+2-k) := by
    rw [descend]; split
    · rfl
    unfold phase; split <;> omega
  have e (i : Nat) (l : p≤b i) : eval b (triple p k) i=b (b i-(p+2-k)) := by
    change eval b (jump b (p+2-k) ++ [true]) i=_
    rw [app,jumpEval,fall _ l]; rfl
  rw [e 0 (by rw [H.zero]; omega),e 1 (by rw [H.one]; omega),e 2 (by rw [H.two]; omega)]
  rw [H.zero,H.one,H.two,show p+2-(p+2-k)=k by omega,show p-(p+2-k)=k-2 by omega,
      show p+1-(p+2-k)=k-1 by omega]
  simp

theorem perm201 (H : Neighbors p b) (no : ¬Upper (p+3) b)
    (w : Word) (l : w.length≤p) : Perm3 (proj p b w) := by
  have g := good (w:=w) (fun e => no (shortUpper H.valid w e l))
  refine ⟨fun _ _ => Nat.mod_lt _ (by decide),?_⟩
  intro x hx y hy e
  apply g.2 x hx y hy
  have A := phlt (eval b w x)
  have B := phlt (eval b w y)
  unfold proj at e
  unfold image
  omega

theorem slot201 (H : Neighbors p b) (no : ¬Upper (p+3) b) (k : Nat) (hk : k≤p+2) :
    slot p b k = (2+k)%3 := by
  have hp := H.size
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : k<4
    · have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
      rcases this with rfl|rfl|rfl|rfl
      · unfold slot; rw [H.zero]; unfold phase; split <;> omega
      · unfold slot; rw [H.one]; unfold phase; split <;> omega
      · unfold slot; rw [H.two]; unfold phase; split <;> omega
      exact (topRestriction (by omega) H.valid H.sync no ⟨0,by decide,H.zero⟩).2.1
    obtain ⟨a,c,d⟩ := images201 H (k:=k) (by omega) hk
    have P := perm201 H no (triple p k) (by simp [triple]; omega)
    have N : slot p b k ≠ slot p b (k-1) := by
      intro q
      have := P.2 0 (by decide) 1 (by decide) (by unfold proj; rw [a,c]; exact q)
      contradiction
    have M : slot p b k ≠ slot p b (k-2) := by
      intro q
      have := P.2 0 (by decide) 2 (by decide) (by unfold proj; rw [a,d]; exact q)
      contradiction
    rw [ih (k-1) (by omega) (by omega)] at N
    rw [ih (k-2) (by omega) (by omega)] at M
    have sm : slot p b k < 3 := Nat.mod_lt _ (by decide)
    have : slot p b k=0 ∨ slot p b k=1 ∨ slot p b k=2 := by omega
    have R : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
    rcases R with r|r|r <;> omega

theorem separated201 (H : Neighbors p b) (no : ¬Upper (p+3) b) (w : Word) (l : w.length<p) :
    Perm3 (fun i => eval b w i % 3) := by
  have P := perm201 H no (w ++ [true]) (by simp; omega)
  refine ⟨fun _ _ => Nat.mod_lt _ (by decide),?_⟩
  intro i hi j hj e
  apply P.2 i hi j hj
  unfold proj
  rw [app,app]
  change slot p b (eval b w i)=slot p b (eval b w j)
  have A := closed H.valid w (x:=i) (by omega)
  have B := closed H.valid w (x:=j) (by omega)
  rw [slot201 H no _ (by omega),slot201 H no _ (by omega)]
  change eval b w i % 3 = eval b w j % 3 at e
  omega


theorem type201 (H : Neighbors p b) (no : ¬Upper (p+3) b) {k : Nat} (lo : 6≤k) (hi : k≤p+2) :
    (b k≤2 ∧ b (k-2)≤2 ∧ b (k-1)≤2) ∨
    (k-3≤b k ∧ k-3≤b (k-2) ∧ k-3≤b (k-1)) := by
  obtain ⟨a,c,d⟩ := images201 H (k:=k) (by omega) hi
  have L : (triple p k).length+(k-6)+2≤p := by simp [triple]; omega
  have R : Separated p b := separated201 H no
  rcases uniformOf R (triple p k) (by omega) with q|q
  · left; rw [← a,← c,← d]; exact ⟨q 0 (by decide),q 2 (by decide),q 1 (by decide)⟩
  have G := floorOf R (k-6) _ L q
  right; rw [← a,← c,← d,show k-3=k-6+3 by omega]
  exact ⟨G 0 (by decide),G 2 (by decide),G 1 (by decide)⟩

theorem linked201 (H : Neighbors p b) (no : ¬Upper (p+3) b) (r : p%3≠0) :
    b 4≤2 ↔ b 3≤2 := by
  have hp := H.size
  have P := total (separated201 H no (triple p 5) (by simp [triple]; omega))
  obtain ⟨a,c,d⟩ := images201 H (k:=5) (by omega) (by omega)
  rw [a,c,d] at P
  change b 5%3+b 4%3+b 3%3=3 at P
  have J := slot201 H no 3 (by omega)
  have F := slot201 H no 4 (by omega)
  have G := slot201 H no 5 (by omega)
  have T := type201 H no (k:=6) (by omega) (by omega)
  change (b 6≤2 ∧ b 4≤2 ∧ b 5≤2) ∨ (3≤b 6 ∧ 3≤b 4 ∧ 3≤b 5) at T
  unfold slot phase at J F G
  split at J <;> split at F <;> split at G <;> omega

theorem neighborsUpper (H : Neighbors p b) : Upper (p+3) b := by
  apply Classical.byContradiction
  intro no
  have hp := H.size
  have T := topRestriction (by omega) H.valid H.sync no ⟨0,by decide,H.zero⟩
  have J := H.valid 3 (by omega)
  have S (i : Nat) (l : 4≤i) (u : i≤p+2) :=
    supportOf hp (b:=b) (fun {_} => type201 H no) l u
  apply no
  apply adjacent201
  refine ⟨by omega,H.valid,H.zero,H.one,H.two,by omega,T.2.1,?_,?_,?_⟩
  · intro i l u
    change slot p b i=_
    rw [slot201 H no i u]; omega
  · intro i l u
    have := S i l u; omega
  intro r i l u
  have := S i l u
  have := linked201 H no r
  omega
#print axioms neighborsUpper
end Binary
