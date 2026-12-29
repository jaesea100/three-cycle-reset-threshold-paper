import SecondPeak
namespace Binary
open DoubleJump
variable {h p t : Nat} {b : Nat → Nat}

theorem Grid.prev (G : Grid b h t) (pos : 0<t) :
    h≤t ∧ Grid b h (t-h) ∧ Peak b (t-h) t := by
  cases G with
  | start => omega
  | step g P => rw [Nat.add_sub_cancel]; exact ⟨by omega,g,P⟩

theorem Grid.before (G : Grid b h p) (le : t≤p) (mod : t%h=0) : Grid b h t := by
  induction G with
  | start => rw [show t=0 by omega]; exact .start
  | @step q g P ih =>
    by_cases e : t=q+h
    · rw [e]; exact .step g P
    apply ih
    have hpos : 0<h := by have := P.1; omega
    have d : h ∣ t-q := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero mod) (Nat.dvd_of_mod_eq_zero g.modZero)
    by_cases a : t≤q
    · exact a
    have := Nat.le_of_dvd (by omega : 0<t-q) d; omega

namespace Walk
structure Setup (p h : Nat) (b : Nat → Nat) : Prop where
  size : 2≤h
  many : 3*h≤p
  grid : Grid b h p
  valid : Valid (p+3) b
  sync : Sync (p+3) b
  no : ¬Upper (p+3) b
  jump : ∃ i<3, i≠1 ∧ b i=h+2 ∧ ∀ j<3, j≠i → b j≤2

theorem cover (M : Setup p h b) (G : Grid b h t) (u : t≤p) : Covered b t := by
  induction G with
  | start => intro i a c; omega
  | step _ P ih =>
    exact extend M.valid M.sync M.no (by have := P.1; omega) (ih (by have := P.1; omega)) P

theorem exitOnly (M : Setup p h b) (G : Grid b h t) (l : 0<t) (u : t<p) :
    ∀ y≤t+2, y≠t-h+3 → b y≤t+2 := by
  obtain ⟨_,g,P⟩ := G.prev l
  exact (gate M.valid M.sync M.no (cover M g (by omega)) P u).2.1

theorem up (M : Setup p h b) (G : Grid b h t) (l : h<t) (u : t≤p) :
    b (t-h-h+3)=t+2 := by
  obtain ⟨_,g,_,⟨i,hi,I⟩,_⟩ := G.prev (by omega)
  by_cases e : i=t-h-h+3
  · rwa [e] at I
  have := exitOnly M g (by omega) (by have := M.size; omega) i hi e
  omega

theorem ordinary (M : Setup p h b) (i : Nat) (u : i≤p+2) (n : i≠p-h+3) : Law b i := by
  have := M.size
  have := M.many
  obtain ⟨_,g,P⟩ := M.grid.prev (by omega)
  have O := exitOnly M g (by omega) (by omega)
  have X := up M M.grid (by omega) (by omega)
  exact exceptLast M.valid M.sync M.no (cover M g (by omega)) (by omega)
    ⟨p-h-h+3,by omega,by omega,O⟩ P i u n

def blocks (b : Nat → Nat) (h : Nat) (t : Nat) : Word :=
  if 0<h ∧ h≤t then blocks b h (t-h) ++ jump b (h-1) else []
termination_by t
decreasing_by omega

theorem step (M : Setup p h b) (G : Grid b h t) (l : 0<t) :
    blocks b h t=blocks b h (t-h) ++ jump b (h-1) := by
  rw [blocks,if_pos ⟨by have := M.size; omega,(G.prev l).1⟩]

theorem length (M : Setup p h b) (G : Grid b h t) : (blocks b h t).length=t := by
  induction G with
  | start => rw [blocks,if_neg (by omega)]; rfl
  | @step t g P ih =>
    have := M.size
    rw [step M (.step g P) (by omega),Nat.add_sub_cancel]
    simp [jump,ih]; omega

theorem front (M : Setup p h b) (G : Grid b h t) (l : 0<t) :
    blocks b h t=jump b (h-1) ++ blocks b h (t-h) := by
  induction G with
  | start => omega
  | @step t g P ih =>
    rw [step M (.step g P) l,Nat.add_sub_cancel]
    by_cases e : t=0
    · subst t
      have E : blocks b h 0=[] := by rw [blocks,if_neg (by omega)]
      rw [E]; simp
    conv => lhs; rw [ih (by omega)]
    conv => rhs; rw [step M g (by omega)]
    rw [List.append_assoc]

theorem path (M : Setup p h b) (G : Grid b h t) (l : 0<t) (u : t≤p)
    {x : Nat} (X : b x=h+2) : eval b (blocks b h t) x=t-h+3 := by
  have := M.size
  induction G with
  | start => omega
  | @step t g P ih =>
    rw [step M (.step g P) l,Nat.add_sub_cancel,app,jumpEval]
    by_cases e : t=0
    · subst t
      have E : blocks b h 0=[] := by rw [blocks,if_neg (by omega)]
      rw [E]
      change run (b x) _=_
      rw [X,Adjacent.fall (by omega)]; omega
    have H := up M (.step g P) (by omega) u
    rw [Nat.add_sub_cancel] at H
    rw [ih (by omega) (by omega),H,Adjacent.fall (by omega)]; omega

def w (b : Nat → Nat) (h t : Nat) := blocks b h t ++ [true]
theorem W (M : Setup p h b) (G : Grid b h t) (l : 0<t) (u : t≤p)
    {x : Nat} (X : b x=h+2) : eval b (w b h t) x=b (t-h+3) := by
  rw [w,app,path M G l u X]; rfl
theorem Wstep (M : Setup p h b) (G : Grid b h t) (l : 0<t) (i : Nat) :
    eval b (w b h t) i=eval b (w b h (t-h)) (run (b i) (h-1)) := by
  rw [w,front M G l,List.append_assoc,app,jumpEval]; rfl

theorem pattern (M : Setup p h b) : Pattern (proj p b (w b h p)) := by
  have := M.size
  have := M.many
  obtain ⟨_,g,P⟩ := M.grid.prev (by omega)
  have O := exitOnly M g (by omega) (by omega)
  have X := up M M.grid (by omega) (by omega)
  obtain ⟨i,hi,_,I,_⟩ := M.jump
  have miss (j : Nat) (hj : j<3) : b j≠p+2 := by
    have G := M.grid.before (t:=h) (by omega) (by simp)
    have U := (G.prev (by omega)).2.2.2.2 j (by omega); omega
  have L := length M M.grid
  have bad := defectBad (by omega) M.valid M.sync M.no miss (cover M g (by omega)) P
    ⟨p-h-h+3,by omega,by omega,O⟩ (blocks b h p) L
    ⟨i,hi,path M M.grid (by omega) (by omega) I⟩
  exact restrictWord (by omega) M.valid M.no _ (by unfold w; simp [L]) bad

theorem form (M : Setup p h b) :
    (h%3=1 ∧ b 0=2 ∧ b 1=0 ∧ b 2=h+2) ∨ (h%3=2 ∧ b 0=h+2 ∧ b 1=1 ∧ b 2=2) := by
  have := M.size
  have := M.many
  have G := M.grid.before (t:=h+h) (by omega) (by rw [Nat.add_mod_right,Nat.mod_self])
  have K := M.grid.before (t:=h+h+h) (by omega) (by rw [Nat.add_mod_right,Nat.add_mod_right,Nat.mod_self])
  have A := up M G (by omega) (by omega)
  have B := up M K (by omega) (by omega)
  rw [show h+h-h-h+3=3 by omega] at A
  rw [show h+h+h-h-h+3=h+3 by omega] at B
  have V := ordinary M 3 (by omega) (by omega)
  have U := ordinary M (h+3) (by omega) (by omega)
  unfold Law at V U
  rw [A,show phase 3=1 by decide] at V
  rw [B] at U
  obtain ⟨i,hi,n,I,O⟩ := M.jump
  have L := O 1 (by decide) (Ne.symm n)
  rw [show phase (b 1)=b 1 from if_pos L,show phase (h+h+2)=(4+2*(h+h+2))%3 from if_neg (by omega)] at V
  rw [show phase (h+h+h+2)=2 by unfold phase; split <;> omega] at U
  have base : Perm3 (fun a => phase (b a)) :=
    good (w:=[true]) (fun a => M.no (shortUpper M.valid _ a (by simp; omega)))
  have D : phase (b i)≠phase (b 1) := fun e => n (base.2 i hi 1 (by decide) e)
  rw [I,show phase (b 1)=b 1 from if_pos L,
    show phase (h+2)=(4+2*(h+2))%3 from if_neg (by omega)] at D
  have R : h%3=1 ∨ h%3=2 := by omega
  rcases R with r|r
  · rw [show phase (h+3)=0 by unfold phase; split <;> omega] at U
    have N : i≠0 := by intro e; subst i; rw [I] at U; unfold phase at U; split at U <;> omega
    rw [show phase (b 0)=b 0 from if_pos (O 0 (by decide) (Ne.symm N))] at U
    rw [show i=2 by omega] at I; omega
  rw [show phase (h+3)=2 by unfold phase; split <;> omega] at U
  have N : i≠2 := by intro e; subst i; rw [I] at U; unfold phase at U; split at U <;> omega
  rw [show phase (b 2)=b 2 from if_pos (O 2 (by decide) (Ne.symm N))] at U
  rw [show i=0 by omega] at I; omega

theorem extra (M : Setup p h b) {x : Nat} (X : b x=h+2) :
    eval b (w b h p) 3=b (run (b (p-h+3)) (h-1)) := by
  have := M.size
  have := M.many
  have E : run (b x) (h-1)=3 := by rw [X,Adjacent.fall (by omega)]; omega
  have H : eval b (blocks b h p) 3=run (b (p-h+3)) (h-1) := by
    have F : eval b (jump b (h-1)) x=3 := by rw [jumpEval,E]
    rw [← F,← app]
    have comm : jump b (h-1) ++ blocks b h p=blocks b h p ++ jump b (h-1) := by
      conv => lhs; rw [step M M.grid (by omega)]
      conv => rhs; rw [front M M.grid (by omega)]
      rw [List.append_assoc]
    rw [comm,app,path M M.grid (by omega) (by omega) X,jumpEval,F]
  rw [w,app,H]; rfl
end Walk
end Binary
