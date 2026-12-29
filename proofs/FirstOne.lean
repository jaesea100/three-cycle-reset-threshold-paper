import LowImage
namespace Binary
open DoubleJump
variable {p t m : Nat} {b : Nat → Nat}

theorem defectBad (hp : 3≤p) (h : Valid (p+3) b) (s : Sync (p+3) b)
    (no : ¬Upper (p+3) b) (miss : ∀ i<3, b i≠p+2)
    (C : Covered b t) (P : Peak b t p) (S : Sole b t)
    (v : Word) (L : v.length=p) (hit : Hits b v (t+3)) :
    Bad b (v ++ [true]) := by
  obtain ⟨x,hx,H⟩ := hit
  have lt := P.1
  have R := exceptLast h s no C lt S P
  obtain ⟨q,_,_,_,_,_,N,_⟩ := uniqueDefect h s no hp miss
  have E : q=t := by
    apply Classical.byContradiction
    intro e
    exact N (R _ (by omega) (by omega))
  subst q
  have U := good (b:=b) (w:=v) (fun e => no (shortUpper h v e (by omega)))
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

theorem onePath (hp : 3≤p) (h : Valid (p+3) b) (s : Sync (p+3) b)
    (no : ¬Upper (p+3) b) (miss : ∀ i<3, b i≠p+2)
    (w : Word) (l : w.length=t) (C : Covered b t) (P : Peak b t m) (u : m≤p)
    (X : b (eval b w 1)=m+2) (small : eval b w 1≤t+2)
    (O : ∀ y≤t+2, y≠eval b w 1 → b y≤t+2)
    (tail : 3≤eval b w 1)
    (lag : ∀ i<3, i≠1 → b (eval b w i)<eval b w 1) :
    ∃ q, 0<q ∧ q<p ∧ Covered b q ∧ Sole b q ∧ Peak b q p ∧ b (q+3)=p+2 := by
  induction t using WellFounded.induction (measure (fun i => p-i)).wf generalizing w m with
  | h t ih =>
    have lt := P.1
    let v := w ++ jump b (m-t-1)
    have L : v.length=m := by simp [v,jump]; omega
    have step (i) : eval b v i=run (b (eval b w i)) (m-t-1) := by
      unfold v; rw [app,jumpEval]
    have E : eval b v 1=t+3 := by
      rw [step,X,descend,if_pos (by omega)]; omega
    have low (i) (hi : i<3) (ne : i≠1) : b (eval b v i)≤t+2 := by
      have := lag i hi ne
      have K := cap (b (eval b w i)) (m-t-1)
      apply O <;> rw [step] <;> omega
    by_cases e : m=p
    · rw [e] at P L lt
      have S : Sole b t := ⟨_,small,by omega,O⟩
      have bad := defectBad hp h s no miss C P S v L ⟨1,by decide,E⟩
      obtain ⟨i,hi,I⟩ := mustHitTop hp h no _ (by simp [L]) bad
      rw [app] at I
      change b (eval b v i)=p+2 at I
      have ii : i=1 := by
        apply Classical.byContradiction
        intro ne
        have := low i hi ne; omega
      rw [ii,E] at I
      exact ⟨t,by omega,lt,C,S,P,I⟩
    obtain ⟨_,J,_⟩ := gate h s no C P (by omega)
    have D := extend h s no (by omega) C P
    obtain ⟨r,ur,Q⟩ := nextPeak h s no (t:=m) (by omega)
    have lr := Q.1
    have Y : b (t+3)=r+2 := by
      obtain ⟨y,hy,H⟩ := Q.2.1
      by_cases e : y=t+3
      · rwa [e] at H
      have := J y hy e; omega
    exact ih m (show p-m<p-t by omega) v L D Q ur (by rw [E,Y]) (by omega)
      (by rw [E]; exact J) (by omega) (by intro i hi ne; have := low i hi ne; omega)

theorem oneDefect (hp : 3≤p) (h : Valid (p+3) b) (s : Sync (p+3) b)
    (no : ¬Upper (p+3) b) (miss : ∀ i<3, b i≠p+2) (one : 3≤b 1) :
    ∃ q, 0<q ∧ q<p ∧ Covered b q ∧ Sole b q ∧ Peak b q p ∧ b (q+3)=p+2 := by
  obtain ⟨m,pos,u,_,i,hi,H,O⟩ := indirect h s no hp miss
  have E : i=1 := by
    apply Classical.byContradiction
    intro e
    have := O 1 (by decide) (Ne.symm e); omega
  subst i
  have P : Peak b 0 m := by
    refine ⟨pos,⟨1,by omega,H⟩,?_⟩
    intro j hj
    by_cases e : j=1
    · rw [e]; omega
    have := O j (by omega) e; omega
  have C : Covered b 0 := by intro z a c; omega
  obtain ⟨_,J,_⟩ := gate h s no C P u
  obtain ⟨r,ur,Q⟩ := nextPeak h s no u
  have lr := Q.1
  have Y : b 3=r+2 := by
    obtain ⟨y,hy,A⟩ := Q.2.1
    by_cases e : y=3
    · rwa [e] at A
    have := J y hy e; omega
  let w := jump b (m-1)
  have L : w.length=m := by simp [w,jump]; omega
  have X : eval b w 1=3 := by
    unfold w; rw [jumpEval,H,descend,if_pos (by omega)]; omega
  refine onePath hp h s no miss w L (extend h s no (by omega) C P) Q ur
    (by rw [X,Y]) (by omega) (by rw [X]; exact J) (by omega) ?_
  intro j hj ne
  have U := good (b:=b) (w:=w) (fun e => no (shortUpper h w e (by omega)))
  have sm : eval b w j≤2 := by
    have := O j hj ne
    unfold w; rw [jumpEval,descend,if_neg (by omega)]; omega
  have N : eval b w j≠1 := by
    intro e
    apply ne (U.2 j hj 1 (by decide) _)
    unfold image; rw [e,X]; decide
  have := O _ (by omega : eval b w j<3) N
  omega
#print axioms oneDefect
end Binary
