import Rising
namespace Binary
open DoubleJump
variable {p d t m x : Nat} {b : Nat → Nat}

inductive Grid (b : Nat → Nat) (d : Nat) : Nat → Prop
| start : Grid b d 0
| step {t : Nat} : Grid b d t → Peak b t (t+d) → Grid b d (t+d)

theorem Grid.modZero (G : Grid b d t) : t%d=0 := by
  induction G with
  | start => simp
  | step _ _ ih => rw [Nat.add_mod_right,ih]

theorem Grid.unit (G : Grid b 1 t) : ∀ i≤t+2, b i≤max 3 (i+1) ∨ i≥t+2 ∨ t=0 := by
  induction G with
  | start => intro i hi; omega
  | @step t _ P ih =>
    intro i hi
    by_cases e : i≤t+2
    · have := P.2.2 i e
      rcases ih i e with H|H <;> omega
    omega

theorem lastPath (hp : 3≤p) (h : Valid (p+3) b) (s : Sync (p+3) b)
    (no : ¬Upper (p+3) b) (miss : ∀ i<3, b i≠p+2)
    (hx : x<3) (ne : x≠1) (w : Word) (l : w.length=t)
    (C : Covered b t) (P : Peak b t p)
    (X : b (eval b w x)=p+2) (small : ∀ i<3, eval b w i≤t+2)
    (eq : phase (eval b w 3)=phase (eval b w 1))
    (O : ∀ y≤t+2, y≠eval b w x → b y≤t+2) :
    eval b w 3=t+3 := by
  have lt := P.1
  have R := exceptLast h s no C lt ⟨_,small x hx,by omega,O⟩ P
  obtain ⟨q,_,_,_,_,_,N,_⟩ := uniqueDefect h s no hp miss
  have E : q=t := by
    apply Classical.byContradiction
    intro e
    exact N (R _ (by omega) (by omega))
  subst q
  apply Classical.byContradiction
  intro away
  let v := w ++ jump b (p-t-1)
  have L : v.length=p := by simp [v,jump]; omega
  have H : eval b v x=t+3 := by
    unfold v
    rw [app,jumpEval,X,descend,if_pos (by omega)]; omega
  have A := R (eval b w 3) (by have := closed h w (x:=3) (by omega); omega) away
  have B := R (eval b w 1) (by have := small 1 (by decide); omega)
    (by have := small 1 (by decide); omega)
  have same : phase (eval b v 3)=phase (eval b v 1) := by
    unfold v
    rw [app,app,jumpEval,jumpEval,rotate,rotate,A,B,eq]
  have U := good (b:=b) (w:=v) (fun e => no (shortUpper h v e (by omega)))
  have D : eval b v 1≠t+3 := fun e => ne (U.2 x hx 1 (by decide)
    (by unfold image; rw [H,e]))
  have F := R _ (show eval b v 1≤p+2 by have := closed h v (x:=1) (by omega); omega) D
  have J := R (eval b v 3) (by have := closed h v (x:=3) (by omega); omega) (by
    intro e
    apply ne
    exact U.2 x hx 1 (by decide) (by unfold image; rw [H,← e,same]))
  have bad : Bad b (v ++ [true]) := by
    apply Classical.byContradiction
    intro g
    have V := good g
    obtain ⟨i,hi,I⟩ := onto V _ (phlt (b (phase (t+3))))
    unfold image at I
    rw [app] at I
    change phase (b (eval b v i))=_ at I
    apply N
    by_cases e : eval b v i=t+3
    · rw [e] at I; exact I
    rw [R _ (by have := closed h v (x:=i) (by omega); omega) e] at I
    have base : Perm3 (fun a => phase (b a)) :=
      good (w:=[true]) (fun a => no (shortUpper h _ a (by simp; omega)))
    have Q := base.2 _ (phlt _) _ (phlt _) I
    have := U.2 i hi x hx (by unfold image; rw [H]; exact Q)
    exact False.elim (e (this ▸ H))
  have pat := restrictWord hp h no _ (by simp [L]) bad
  have same' : proj p b (v ++ [true]) 3=proj p b (v ++ [true]) 1 := by
    unfold proj
    simp only [app]
    change (phase (b (eval b v 3))+p)%3=(phase (b (eval b v 1))+p)%3
    rw [J,F,same]
  unfold Pattern at pat
  omega

theorem pathGrid (hp : 3≤p) (h : Valid (p+3) b) (s : Sync (p+3) b)
    (no : ¬Upper (p+3) b) (miss : ∀ i<3, b i≠p+2)
    (hx : x<3) (ne : x≠1) (w : Word) (l : w.length=t)
    (C : Covered b t) (P : Peak b t m) (u : m≤p)
    (X : b (eval b w x)=m+2) (small : ∀ i<3, eval b w i≤t+2)
    (eq : phase (eval b w 3)=phase (eval b w 1))
    (O : ∀ y≤t+2, y≠eval b w x → b y≤t+2)
    (a : eval b w 3≤m+2)
    (prior : eval b w 3=t+3 → Grid b d t ∧ m=t+d) : Grid b d p := by
  induction t using WellFounded.induction (measure (fun i => p-i)).wf generalizing w m with
  | h t ih =>
    have lt := P.1
    by_cases endp : m=p
    · subst m
      obtain ⟨G,E⟩ := prior (lastPath hp h s no miss hx ne w l C P X small eq O)
      rw [E] at P ⊢
      exact .step G P
    obtain ⟨I,J,_⟩ := gate h s no C P (by omega)
    have D := extend h s no (by omega) C P
    obtain ⟨r,ur,Q⟩ := nextPeak h s no (t:=m) (by omega)
    have lr := Q.1
    have Y : b (t+3)=r+2 := by
      obtain ⟨y,hy,H⟩ := Q.2.1
      by_cases e : y=t+3
      · rwa [e] at H
      have := J y hy e; omega
    let v := w ++ jump b (m-t-1)
    have step (i) : eval b v i=run (b (eval b w i)) (m-t-1) := by
      unfold v; rw [app,jumpEval]
    have E : eval b v x=t+3 := by
      rw [step,X,descend,if_pos (by omega)]; omega
    have B := coveredLaw h no D (by omega) _ a
    have F := coveredLaw h no D (by omega) (eval b w 1)
      (by have := small 1 (by decide); omega)
    refine ih m (show p-m<p-t by omega) v (by simp [v,jump]; omega) D Q ur
      (by rw [E,Y]) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have := P.2.2 _ (small i hi)
      rw [step]; have := cap (b (eval b w i)) (m-t-1); omega
    · rw [step,step,rotate,rotate,B,F,eq]
    · rw [E]; exact J
    · have := Q.2.2 _ a
      rw [step]; have := cap (b (eval b w 3)) (m-t-1); omega
    intro hit
    rw [step,descend] at hit
    have modlt := Nat.mod_lt (phase (b (eval b w 3))+(m-t-1)) (by decide : 0<3)
    have Z : b (eval b w 3)=m+3+(m-t-1) := by split at hit <;> omega
    have R : eval b w 3=t+3 := by
      apply Classical.byContradiction
      intro e
      have := J _ a e; omega
    obtain ⟨G,H⟩ := prior R
    rw [R,Y] at Z
    exact ⟨H.symm ▸ Grid.step G (H ▸ P),by omega⟩

theorem uniformJump (hp : 3≤p) (h : Valid (p+3) b) (s : Sync (p+3) b)
    (no : ¬Upper (p+3) b) (miss : ∀ i<3, b i≠p+2)
    (low : b 1≤2) : ∃ d, 2≤d ∧ d<p ∧ p%d=0 ∧ Grid b d p ∧
      ∃ i<3, b i=d+2 ∧ ∀ j<3, j≠i → b j≤2 := by
  obtain ⟨m,pos,u,_,i,hi,H,O⟩ := indirect h s no hp miss
  have P : Peak b 0 m := by
    refine ⟨pos,⟨i,by omega,H⟩,?_⟩
    intro j hj
    by_cases e : j=i
    · simp only [e,H,Nat.le_refl]
    have := O j (by omega) e; omega
  have G : Grid b m p := pathGrid hp h s no miss hi (by intro e; subst i; omega) []
    (t:=0) rfl (by intro z l r; omega) P (by omega) H (fun _ h => Nat.le_of_lt_succ h)
    (show phase 3=phase 1 by decide) (fun y l e => O y (by omega) e) (show 3≤m+2 by omega) (fun _ => ⟨.start,by omega⟩)
  refine ⟨m,?_,u,G.modZero,G,i,hi,H,O⟩
  by_cases e : m=1
  · subst m
    exfalso
    apply no (risingUpper hp h s _)
    intro j hj
    have := h j hj
    rcases G.unit j (by omega) with H|H|H <;> omega
  omega
#print axioms uniformJump
end Binary
