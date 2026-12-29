import BinaryCore
import Rank
namespace Binary
open DoubleJump Parity
abbrev Word := List Bool
def Valid (n : Nat) (b : Nat → Nat) := ∀ x < n, b x < n
def Sync (n : Nat) (b : Nat → Nat) := ∃ w : Word, ∃ t, ∀ x < n, eval b w x = t

theorem app (b : Nat → Nat) (u v : Word) (x : Nat) :
    eval b (u ++ v) x = eval b v (eval b u x) := by simp [eval]

variable {p : Nat} {b : Nat → Nat}
theorem closed (h : Valid (p+3) b) (w : Word) {x : Nat} (hx : x < p+3) :
    eval b w x < p+3 := by
  induction w generalizing x with
  | nil => exact hx
  | cons c w ih =>
    change eval b w (if c then b x else first x) < _
    apply ih
    rw [alpha]
    unfold a
    (repeat' split) <;> first | exact h _ hx | omega

def test (b : Nat → Nat) (u : Word) (r : Row) :=
  r (eval b u 0) ^^ r (eval b u 1) ^^ r (eval b u 2)

def mask (i : Nat) : Row := fun x => decide (phase x ≠ i)
def Bad (b : Nat → Nat) (w : Word) := ∃ i < 3, test b w (mask i) = true

theorem emptyGood (b : Nat → Nat) : ¬Bad b [] := by
  rintro ⟨i,hi,e⟩
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with h|h|h <;> subst i <;> contradiction

theorem shortest (s : Sync (p+3) b) :
    ∃ w, Bad b w ∧ ∀ u, u.length < w.length → ¬Bad b u := by
  obtain ⟨v,t,h⟩ := s
  have bad : Bad b v := by
    have : ∃ i < 3, phase t ≠ i := by
      by_cases e : phase t = 0
      · exact ⟨1,by omega,by omega⟩
      exact ⟨0,by omega,e⟩
    obtain ⟨i,hi,ne⟩ := this
    exact ⟨i,hi,by simp [test,h 0 (by omega),h 1 (by omega),h 2 (by omega),mask,ne]⟩
  clear h
  induction v using WellFounded.induction (measure (List.length (α:=Bool))).wf with
  | h v ih =>
    by_cases e : ∃ u : Word, u.length < v.length ∧ Bad b u
    · obtain ⟨u,hu,bu⟩ := e
      exact ih u hu bu
    exact ⟨v,bad,fun u hu bu => e ⟨u,hu,bu⟩⟩

theorem dimension (h : Valid (p+3) b) (w : Word) (bad : Bad b w)
    (short : ∀ u : Word, u.length < w.length → ¬Bad b u) : w.length ≤ p+1 := by
  obtain ⟨d,hd,fail⟩ := bad
  let pre := fun i => w.take (w.length-(i+1))
  let post := fun i => w.drop (w.length-(i+1))
  let v : Nat → Row
    | 0 => mask 1
    | 1 => mask 0
    | i+2 => fun x => mask d (eval b (post i) x)
  let t : Nat → Row → Bool
    | 0 => fun r => r 0
    | 1 => fun r => r 1
    | i+2 => test b (pre i)
  have join (i j : Nat) : t (i+2) (v (j+2)) = test b (pre i ++ post j) (mask d) := by
    simp [t,v,test,app]
  suffices w.length+2 ≤ p+3 by omega
  apply triangular _ _ v t
  · intro i x y
    match i with
    | 0 | 1 => rfl
    | i+2 =>
      simp only [t,test,plus]
      exact (show ∀ a b c d e f : Bool, ((a ^^ b) ^^ (c ^^ d) ^^ (e ^^ f)) = ((a ^^ c ^^ e) ^^ (b ^^ d ^^ f)) by decide) _ _ _ _ _ _
  · intro i x y e
    match i with
    | 0 => exact e 0 (by omega)
    | 1 => exact e 1 (by omega)
    | i+2 =>
      simp only [t,test,e _ (closed h (pre i) (x:=0) (by omega)),
        e _ (closed h (pre i) (x:=1) (by omega)),e _ (closed h (pre i) (x:=2) (by omega))]
  · intro i hi
    match i with
    | 0 | 1 => rfl
    | i+2 => rw [join]; simpa [pre,post] using fail
  · intro i hi j hj
    apply Bool.eq_false_iff.mpr
    intro e
    match i,j with
    | 0,_ => omega
    | 1,0 => contradiction
    | 1,_+1 => omega
    | i+2,0 => exact short (pre i) (by simp [pre]; omega) ⟨1,by omega,e⟩
    | i+2,1 => exact short (pre i) (by simp [pre]; omega) ⟨0,by omega,e⟩
    | i+2,j+2 =>
      rw [join] at e
      exact short _ (by simp [pre,post]; omega) ⟨d,hd,e⟩
#print axioms dimension
end Binary
