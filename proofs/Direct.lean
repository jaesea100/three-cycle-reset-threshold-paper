import Trim
set_option synthInstance.maxSize 10000
namespace Binary
open DoubleJump
variable {b : Nat → Nat} {p : Nat}
def Perm3 (f : Nat → Nat) :=
  (∀ x < 3, f x < 3) ∧ ∀ x < 3, ∀ y < 3, f x = f y → x=y

theorem onto {f : Nat → Nat} (hf : Perm3 f) (y : Nat) (hy : y<3) :
    ∃ x < 3, f x=y := by
  have a := hf.1 0 (by decide)
  have c := hf.1 1 (by decide)
  have d := hf.1 2 (by decide)
  have e := hf.2 0 (by decide) 1 (by decide)
  have g := hf.2 0 (by decide) 2 (by decide)
  have h := hf.2 1 (by decide) 2 (by decide)
  have : f 0=y ∨ f 1=y ∨ f 2=y := by omega
  rcases this with q|q|q
  · exact ⟨0,by decide,q⟩
  · exact ⟨1,by decide,q⟩
  · exact ⟨2,by decide,q⟩

theorem phlt (x : Nat) : phase x < 3 := by unfold phase; split <;> omega

def image (b : Nat → Nat) (w : Word) (x : Nat) := phase (eval b w x)
theorem good {w : Word} (h : ¬ Bad b w) : Perm3 (image b w) := by
  refine ⟨fun _ _ => phlt _,?_⟩
  have e : ∀ i < 3, ((decide (image b w 0 ≠ i) ^^ decide (image b w 1 ≠ i) ^^
      decide (image b w 2 ≠ i)) = false) :=
    fun i hi => Bool.eq_false_iff.mpr (fun a => h ⟨i,hi,a⟩)
  have D : image b w 0 ≠ image b w 1 ∧ image b w 0 ≠ image b w 2 ∧
      image b w 1 ≠ image b w 2 := by
    have E := e 0 (by decide)
    have G := e 1 (by decide)
    have H := e 2 (by decide)
    have L := phlt (eval b w 0)
    have M := phlt (eval b w 1)
    have N := phlt (eval b w 2)
    exact (show ∀ a < 3, ∀ b < 3, ∀ c < 3,
      ((decide (a ≠ 0) ^^ decide (b ≠ 0) ^^ decide (c ≠ 0)) = false) →
      ((decide (a ≠ 1) ^^ decide (b ≠ 1) ^^ decide (c ≠ 1)) = false) →
      ((decide (a ≠ 2) ^^ decide (b ≠ 2) ^^ decide (c ≠ 2)) = false) →
      a≠b ∧ a≠c ∧ b≠c by decide) _ L _ M _ N E G H
  intro x hx y hy
  have X : x=0 ∨ x=1 ∨ x=2 := by omega
  have Y : y=0 ∨ y=1 ∨ y=2 := by omega
  rcases X with rfl|rfl|rfl <;> rcases Y with rfl|rfl|rfl <;> omega

def jump (_b : Nat → Nat) (k : Nat) := [true] ++ List.replicate k false

theorem jumpEval (k x : Nat) : eval b (jump b k) x = run (b x) k := by
  rw [jump,app,descent]; rfl

theorem directBad (hp : 3≤p) (h : Valid (p+3) b) (s : Sync (p+3) b)
    (no : ¬Upper (p+3) b) (top : ∃ x < 3, b x=p+2) :
    Bad b (jump b (p-1) ++ [true]) := by
  apply Classical.byContradiction
  intro late
  have early (u : Word) (hu : u.length≤p) := good (b:=b) (w:=u)
    (fun e => no (shortUpper h u e hu))
  have base : Perm3 (fun x => phase (b x)) := early [true] (by simp; omega)
  obtain ⟨x,hx,bx⟩ := top
  have law (z : Nat) (hz : z<p+3) : phase (b z) = phase (b (phase z)) := by
    induction z using Nat.strongRecOn with
    | ind z ih =>
      by_cases sm : z≤2
      · rw [show phase z=z from if_pos sm]
      let k := p+2-z
      have hk : k≤p-1 ∧ z+k=p+2 := by unfold k; omega
      let u := jump b k
      have U := early u (by simp [u,jump]; omega)
      have V : Perm3 (image b (u ++ [true])) := by
        by_cases e : k=p-1
        · unfold u; rw [e]; exact good late
        apply early; simp [u,jump]; omega
      have X : eval b u x = z := by
        rw [jumpEval,bx,descend,if_pos (by omega)]; omega
      obtain ⟨y,hy,eq⟩ := onto V _ (phlt (b (phase z)))
      unfold image at eq
      rw [app] at eq
      change phase (b (eval b u y)) = phase (b (phase z)) at eq
      by_cases e : y=x
      · rw [e,X] at eq; exact eq
      have lim : eval b u y < z := by
        have by' := h y (by omega)
        have N : b y ≠ p+2 := fun a => e (base.2 y hy x hx (by simp only [a,bx]))
        rw [jumpEval,descend]; split <;> omega
      rw [ih _ lim (by omega)] at eq
      have E := base.2 _ (phlt _) _ (phlt _) eq
      exact False.elim (e (U.2 y hy x hx (by unfold image; rw [X]; exact E)))
  have inj (w : Word) (x y : Nat) (hx : x<p+3) (hy : y<p+3)
      (eq : phase (eval b w x) = phase (eval b w y)) : phase x=phase y := by
    induction w generalizing x y with
    | nil => exact eq
    | cons c w ih =>
      cases c
      · have e := ih (first x) (first y) (closed h [false] hx) (closed h [false] hy) eq
        rw [alpha,alpha] at e
        change phase (run x 1) = phase (run y 1) at e
        rw [rotate,rotate] at e
        have := phlt x
        have := phlt y
        omega
      · have e := ih (b x) (b y) (h x hx) (h y hy) eq
        rw [law x hx,law y hy] at e
        exact base.2 _ (phlt _) _ (phlt _) e
  obtain ⟨w,t,r⟩ := s
  have e := inj w 0 1 (by omega) (by omega) (by rw [r 0 (by omega),r 1 (by omega)])
  contradiction
#print axioms directBad
end Binary
