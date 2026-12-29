import Top
namespace Binary
open DoubleJump
variable {b : Nat → Nat} {p : Nat}

structure Close (p : Nat) (b : Nat → Nat) : Prop where
  size : 12≤p
  valid : Valid (p+3) b
  sync : Sync (p+3) b
  zero : b 0=p+2
  one : b 1=p
  two : b 2=p+1

def triple (p k : Nat) : Word := [true] ++ List.replicate (p+2-k) false ++ [true]

theorem tripleImage (H : Close p b) {k : Nat} (lo : 4≤k) (hi : k≤p+2) :
    eval b (triple p k) 0=b k ∧ eval b (triple p k) 1=b (k-2) ∧
    eval b (triple p k) 2=b (k-1) := by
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

theorem shortPerm (H : Close p b) (no : ¬Upper (p+3) b)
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

theorem closeSlot (H : Close p b) (no : ¬Upper (p+3) b) (k : Nat) (hk : k≤p+2) :
    slot p b k = (2+2*k)%3 := by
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
    obtain ⟨a,c,d⟩ := tripleImage H (k:=k) (by omega) hk
    have P := shortPerm H no (triple p k) (by simp [triple]; omega)
    have N : slot p b k ≠ slot p b (k-2) := by
      intro q
      have := P.2 0 (by decide) 1 (by decide) (by unfold proj; rw [a,c]; exact q)
      contradiction
    have M : slot p b k ≠ slot p b (k-1) := by
      intro q
      have := P.2 0 (by decide) 2 (by decide) (by unfold proj; rw [a,d]; exact q)
      contradiction
    rw [ih (k-2) (by omega) (by omega)] at N
    rw [ih (k-1) (by omega) (by omega)] at M
    have sm : slot p b k < 3 := Nat.mod_lt _ (by decide)
    have : slot p b k=0 ∨ slot p b k=1 ∨ slot p b k=2 := by omega
    have R : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
    rcases R with r|r|r <;> omega

theorem residues (H : Close p b) (no : ¬Upper (p+3) b) (w : Word) (l : w.length<p) :
    Perm3 (fun i => eval b w i % 3) := by
  have P := shortPerm H no (w ++ [true]) (by simp; omega)
  refine ⟨fun _ _ => Nat.mod_lt _ (by decide),?_⟩
  intro i hi j hj e
  apply P.2 i hi j hj
  unfold proj
  rw [app,app]
  change slot p b (eval b w i)=slot p b (eval b w j)
  have A := closed H.valid w (x:=i) (by omega)
  have B := closed H.valid w (x:=j) (by omega)
  rw [closeSlot H no _ (by omega),closeSlot H no _ (by omega)]
  change eval b w i % 3 = eval b w j % 3 at e
  omega

theorem total {f : Nat → Nat} (P : Perm3 f) : f 0+f 1+f 2=3 := by
  have A := P.1 0 (by decide)
  have B := P.1 1 (by decide)
  have C := P.1 2 (by decide)
  have X := P.2 0 (by decide) 1 (by decide)
  have Y := P.2 0 (by decide) 2 (by decide)
  have Z := P.2 1 (by decide) 2 (by decide)
  omega

def Separated (p : Nat) (b : Nat → Nat) :=
  ∀ w : Word, w.length<p → Perm3 (fun i => eval b w i % 3)

theorem uniformOf (R : Separated p b) (w : Word) (l : w.length+2≤p) :
    (∀ i < 3, eval b w i≤2) ∨ (∀ i < 3, 3≤eval b w i) := by
  have A := total (R w (by omega))
  have B := total (R (w ++ [false]) (by simp; omega))
  have S (x : Nat) : (first x)%3 = (if x≤2 then (x+1)%3 else (x+2)%3) := by
    rw [alpha]; unfold a; (repeat' split) <;> omega
  simp only [app] at B
  change first (eval b w 0)%3 + first (eval b w 1)%3 + first (eval b w 2)%3 = 3 at B
  rw [S,S,S] at B
  have Q : (eval b w 0≤2 ∧ eval b w 1≤2 ∧ eval b w 2≤2) ∨
      (3≤eval b w 0 ∧ 3≤eval b w 1 ∧ 3≤eval b w 2) := by
    (repeat' split at B) <;> omega
  have cases3 (i : Nat) (hi : i<3) : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases Q with q|q
  · left; intro i hi; rcases cases3 i hi with rfl|rfl|rfl <;> omega
  right; intro i hi; rcases cases3 i hi with rfl|rfl|rfl <;> omega

theorem floorOf (R : Separated p b) (d : Nat)
    (w : Word) (l : w.length+d+2≤p) (high : ∀ i < 3, 3≤eval b w i) :
    ∀ i < 3, d+3≤eval b w i := by
  induction d generalizing w with
  | zero => exact high
  | succ d ih =>
    have L : (w ++ [false]).length+d+2≤p := by simp; omega
    have shift (i : Nat) (hi : i<3) : eval b (w ++ [false]) i=eval b w i-1 := by
      rw [app]; change first _ = _
      have := high i hi
      rw [alpha]; unfold a; (repeat' split) <;> omega
    rcases uniformOf R (w ++ [false]) (by omega) with c|c
    · have E (i : Nat) (hi : i<3) : eval b w i=3 := by
        have := c i hi
        rw [shift i hi] at this
        have := high i hi
        omega
      have P := R w (by omega)
      have := P.2 0 (by decide) 1 (by decide) (by
        change eval b w 0 % 3 = eval b w 1 % 3
        rw [E 0 (by decide),E 1 (by decide)])
      contradiction
    intro i hi
    have := ih _ L c i hi
    rw [shift i hi] at this
    omega

theorem uniform (H : Close p b) (no : ¬Upper (p+3) b) (w : Word) (l : w.length+2≤p) :
    (∀ i < 3, eval b w i≤2) ∨ (∀ i < 3, 3≤eval b w i) :=
  uniformOf (residues H no) w l

theorem floorHeight (H : Close p b) (no : ¬Upper (p+3) b) (d : Nat)
    (w : Word) (l : w.length+d+2≤p) (high : ∀ i < 3, 3≤eval b w i) :
    ∀ i < 3, d+3≤eval b w i :=
  floorOf (residues H no) d w l high

theorem threeType (H : Close p b) (no : ¬Upper (p+3) b) {k : Nat} (lo : 6≤k) (hi : k≤p+2) :
    (b k≤2 ∧ b (k-2)≤2 ∧ b (k-1)≤2) ∨
    (k-3≤b k ∧ k-3≤b (k-2) ∧ k-3≤b (k-1)) := by
  obtain ⟨a,c,d⟩ := tripleImage H (k:=k) (by omega) hi
  have L : (triple p k).length+(k-6)+2≤p := by simp [triple]; omega
  rcases uniform H no (triple p k) (by omega) with q|q
  · left; rw [← a,← c,← d]; exact ⟨q 0 (by decide),q 1 (by decide),q 2 (by decide)⟩
  have G := floorHeight H no (k-6) _ L q
  right; rw [← a,← c,← d,show k-3=k-6+3 by omega]
  exact ⟨G 0 (by decide),G 1 (by decide),G 2 (by decide)⟩
#print axioms threeType
end Binary
