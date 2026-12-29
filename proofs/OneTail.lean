import Top
import SingleAudit
namespace Binary
open DoubleJump
variable {p : Nat} {b : Nat → Nat}

theorem forced (no : ¬Upper (p+3) b) (h : Valid (p+3) b) (hp : 3≤p)
    (u : Word) (hu : u.length < p)
    (other : ∀ i < 3, i≠0 → phase (b (eval b u i)) = phase (b (phase (eval b u i)))) :
    phase (b (eval b u 0)) = phase (b (phase (eval b u 0))) := by
  have early (v : Word) (hv : v.length≤p) := good (b:=b) (w:=v)
    (fun e => no (shortUpper h v e hv))
  have B : Perm3 (fun x => phase (b x)) := early [true] (by simp; omega)
  have U := early u (by omega)
  have V := early (u ++ [true]) (by simp; omega)
  obtain ⟨y,hy,eq⟩ := onto V _ (phlt (b (phase (eval b u 0))))
  unfold image at eq
  rw [app] at eq
  change phase (b (eval b u y)) = phase (b (phase (eval b u 0))) at eq
  by_cases e : y=0
  · rw [e] at eq; exact eq
  rw [other y hy e] at eq
  exact False.elim (e (U.2 y hy 0 (by decide) (B.2 _ (phlt _) _ (phlt _) eq)))

theorem singleUpper (hp : 12≤p) (h : Valid (p+3) b) (s : Sync (p+3) b)
    (top : ∃ x < 3, b x=p+2) (one : b 1≤2) (two : b 2≤2) : Upper (p+3) b := by
  apply Classical.byContradiction
  intro no
  obtain ⟨z,d,ne,perm⟩ := topRestriction (by omega) h s no top
  have low (i : Nat) (hi : i<3) (n : i≠0) (k : Nat) : eval b (jump b k) i ≤ 2 := by
    have : b i≤2 := by
      have : i=1 ∨ i=2 := by omega
      rcases this with rfl|rfl <;> assumption
    rw [jumpEval,descend]; split <;> omega
  have hit (i : Nat) (hi : i≤p+2) (l : 4≤i) :
      eval b (jump b (p+2-i)) 0=i := by
    rw [jumpEval,z,descend,if_pos (by omega)]; omega
  have law (i : Nat) (hi : i≤p+2) (n : i≠3) :
      phase (b i) = phase (b (phase i)) := by
    by_cases e : i≤2
    · rw [show phase i=i from if_pos e]
    have R := forced no h (by omega) (jump b (p+2-i)) (by simp [jump]; omega) (by
      intro y hy ny
      rw [show phase (eval b (jump b (p+2-i)) y) = eval b (jump b (p+2-i)) y from
        if_pos (low y hy ny _)])
    rw [hit i hi (by omega)] at R
    exact R
  have edges (i : Nat) (hi : i≤p+2) (_ : i≠3) :
      b i≤p+2 ∧ (i≥4 → b i≤2 ∨ i≤b i+1) := by
    have bh := h i (by omega)
    refine ⟨by omega,?_⟩
    intro l
    by_cases e : b i≤2 ∨ i≤b i+1
    · exact e
    let u := jump b (p+2-i) ++ jump b (b i-3)
    have R := forced no h (by omega) u (by simp [u,jump]; omega) (by
      intro y hy ny
      apply law
      · have := closed h u (x:=y) (by omega); omega
      unfold u
      rw [app,jumpEval]
      have L := low y hy ny (p+2-i)
      have E : b (eval b (jump b (p+2-i)) y) = p+2 ∨ b (eval b (jump b (p+2-i)) y)≤2 := by
        generalize eval b (jump b (p+2-i)) y = t at *
        have : t=0 ∨ t=1 ∨ t=2 := by omega
        rcases this with rfl|rfl|rfl <;> omega
      rw [descend]; split <;> omega)
    have U : eval b u 0=3 := by
      unfold u
      rw [app,hit i hi l,jumpEval,descend,if_pos (by omega)]; omega
    rw [U,show phase 3=1 by rfl] at R
    unfold slot at d perm
    omega
  have b3 := h 3 (by omega)
  apply no
  apply transfer
  apply Single.reduced p b hp z one two (by omega) d edges
  have Z : slot p b 0=2 := by unfold slot; rw [z]; unfold phase; split <;> omega
  rcases perm with ⟨a,c⟩|⟨a,c⟩
  · left
    intro i hi n
    rw [law i hi n]
    have := phlt i
    have : phase i=0 ∨ phase i=1 ∨ phase i=2 := by omega
    rcases this with q|q|q <;> rw [q]
    · exact Z
    · exact a
    · exact c
  · right
    intro i hi n
    rw [law i hi n]
    have := phlt i
    have : phase i=0 ∨ phase i=1 ∨ phase i=2 := by omega
    rcases this with q|q|q <;> rw [q]
    · exact Z
    · exact a
    · exact c
#print axioms singleUpper
end Binary
