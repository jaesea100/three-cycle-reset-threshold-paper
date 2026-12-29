import Blocks
namespace Binary
open DoubleJump
variable {p t : Nat} {b : Nat → Nat}

def Law (b : Nat → Nat) (z : Nat) := phase (b z)=phase (b (phase z))

theorem lawAt (h : Valid (p+3) b) (no : ¬Upper (p+3) b)
    (u : Word) (l : u.length<p) (z : Nat) (hit : Hits b u z)
    (rest : ∀ j < 3, eval b u j≠z → Law b (eval b u j)) : Law b z := by
  obtain ⟨i,hi,I⟩ := hit
  have early (v : Word) (hv : v.length≤p) := good (b:=b) (w:=v)
    (fun e => no (shortUpper h v e hv))
  have B : Perm3 (fun x => phase (b x)) := early [true] (by simp; omega)
  have U := early u (by omega)
  have V := early (u ++ [true]) (by simp; omega)
  obtain ⟨y,hy,eq⟩ := onto V _ (phlt (b (phase z)))
  unfold image at eq
  rw [app] at eq
  change phase (b (eval b u y)) = phase (b (phase z)) at eq
  by_cases e : eval b u y=z
  · rw [e] at eq; exact eq
  rw [rest y hy e] at eq
  have E := B.2 _ (phlt _) _ (phlt _) eq
  have Y := U.2 y hy i hi (by unfold image; rw [I]; exact E)
  exact False.elim (e (Y ▸ I))

theorem coveredLaw (h : Valid (p+3) b) (no : ¬Upper (p+3) b)
    (C : Covered b t) (lt : t<p) (z : Nat) (hz : z≤t+2) : Law b z := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases e : z≤2
    · unfold Law; rw [show phase z=z from if_pos e]
    obtain ⟨u,l,hit,H⟩ := C z (by omega) hz
    apply lawAt h no u (by omega) z hit
    intro j hj ne
    have := H j hj
    apply ih <;> omega

def Sole (b : Nat → Nat) (t : Nat) :=
  ∃ x ≤ t+2, t+2<b x ∧ ∀ y ≤ t+2, y≠x → b y≤t+2

theorem lastBlock (h : Valid (p+3) b) (s : Sync (p+3) b) (no : ¬Upper (p+3) b)
    (C : Covered b t) (lt : t<p) (one : Sole b t) :
    ∃ q, t≤q ∧ q<p ∧ Covered b q ∧ Sole b q ∧ Peak b q p := by
  induction t using WellFounded.induction (measure (fun i => p-i)).wf with
  | h t ih =>
    obtain ⟨m,u,P⟩ := nextPeak h s no lt
    have L := P.1
    by_cases e : m=p
    · subst m; exact ⟨t,by omega,lt,C,one,P⟩
    obtain ⟨a,b',_⟩ := gate h s no C P (by omega)
    have M : Sole b m := ⟨t+3,by omega,a,b'⟩
    obtain ⟨q,f,r,z,v,k⟩ := ih m (show p-m<p-t by omega)
      (extend h s no (by omega) C P) (by omega) M
    exact ⟨q,by omega,r,z,v,k⟩

theorem exceptLast (h : Valid (p+3) b) (s : Sync (p+3) b) (no : ¬Upper (p+3) b)
    (C : Covered b t) (lt : t<p) (one : Sole b t) (P : Peak b t p) :
    ∀ z ≤ p+2, z≠t+3 → Law b z := by
  obtain ⟨x,hx,X,O⟩ := one
  obtain ⟨_,⟨y,hy,Y⟩,_⟩ := P
  have E : y=x := by
    by_cases q : y=x
    · exact q
    have := O y hy q; omega
  subst y
  obtain ⟨w,l,i,hi,I⟩ := reachable C x hx
  have U := good (b:=b) (w:=w) (fun e => no (shortUpper h w e (by omega)))
  intro z hz ne
  by_cases e : z≤t+2
  · exact coveredLaw h no C lt z e
  let u := w ++ jump b (p+2-z)
  have hit : eval b u i=z := by
    unfold u
    rw [app,I,jumpEval,Y,descend,if_pos (by omega)]; omega
  apply lawAt h no u (by simp [u,jump]; omega) z ⟨i,hi,hit⟩
  intro j hj N
  apply coveredLaw h no C lt
  have L := fence h s no C (by omega) (z:=eval b w j) ⟨w,l,j,hj,rfl⟩
  have J : eval b w j≠x := by
    intro a
    have g := U.2 j hj i hi (by unfold image; rw [a,I])
    exact N (g ▸ hit)
  have := O _ L J
  unfold u
  rw [app,jumpEval,descend]; split <;> omega

theorem uniqueDefect (h : Valid (p+3) b) (s : Sync (p+3) b) (no : ¬Upper (p+3) b)
    (hp : 3≤p) (miss : ∀ x < 3, b x≠p+2) :
    ∃ t, 0<t ∧ t<p ∧ Covered b t ∧ Sole b t ∧ Peak b t p ∧
      ¬Law b (t+3) ∧ ∀ z ≤ p+2, z≠t+3 → Law b z := by
  obtain ⟨m,u,P⟩ := nextPeak h s no (t:=0) (by omega)
  obtain ⟨x,hx,X⟩ := P.2.1
  have a := miss x (by omega)
  have lt : m<p := by omega
  have C : Covered b 0 := by intro z l r; omega
  obtain ⟨E,O,_⟩ := gate h s no C P lt
  have pos := P.1
  obtain ⟨t,L,U,D,M,K⟩ := lastBlock h s no (extend h s no (by omega) C P) lt
    ⟨3,by omega,E,O⟩
  have rest := exceptLast h s no D U M K
  refine ⟨t,by omega,U,D,M,K,?_,rest⟩
  intro defect
  have law (i : Nat) (hi : i<p+3) : Law b i := by
    by_cases e : i=t+3
    · rw [e]; exact defect
    exact rest i (by omega) e
  have base : Perm3 (fun x => phase (b x)) :=
    good (w:=[true]) (fun e => no (shortUpper h _ e (by simp; omega)))
  have inv (w : Word) : Perm3 (image b w) := by
    rw [← List.reverse_reverse w]
    generalize w.reverse = v
    induction v with
    | nil =>
      refine ⟨fun _ _ => phlt _,?_⟩
      intro i hi j hj
      change phase i = phase j → _
      rw [show phase i=i from if_pos (by omega),show phase j=j from if_pos (by omega)]
      exact id
    | cons c v ih =>
      rw [List.reverse_cons]
      let w := v.reverse
      change Perm3 (image b (w ++ [c]))
      refine ⟨fun _ _ => phlt _,?_⟩
      intro i hi j hj eq
      apply ih.2 i hi j hj
      unfold image at eq ⊢
      rw [app,app] at eq
      cases c
      · change phase (first (eval b w i))=phase (first (eval b w j)) at eq
        rw [alpha,alpha] at eq
        change phase (run (eval b w i) 1)=phase (run (eval b w j) 1) at eq
        rw [rotate,rotate] at eq
        have A := phlt (eval b w i)
        have B := phlt (eval b w j)
        change phase (eval b w i)=phase (eval b w j)
        omega
      · change phase (b (eval b w i))=phase (b (eval b w j)) at eq
        rw [law _ (closed h w (x:=i) (by omega)),law _ (closed h w (x:=j) (by omega))] at eq
        exact base.2 _ (phlt _) _ (phlt _) eq
  obtain ⟨w,z,r⟩ := s
  have eq := (inv w).2 0 (by decide) 1 (by decide) (by
    unfold image; rw [r 0 (by omega),r 1 (by omega)])
  contradiction
#print axioms uniqueDefect
end Binary
