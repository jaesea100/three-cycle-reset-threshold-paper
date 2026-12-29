import Double
namespace Binary
open DoubleJump

def first : Nat → Nat
 | 0 => 1
 | 1 => 2
 | 2 => 0
 | i+3 => i+2

def eval (b : Nat → Nat) (w : List Bool) (x : Nat) :=
  w.foldl (fun i letter => if letter then b i else first i) x

def expand : List Nat → List Bool
 | [] => []
 | [k] => List.replicate k false
 | k::l::ws => List.replicate k false ++ true :: expand (l::ws)

theorem encoding (ks : List Nat) : (expand ks).length = cost ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases ks with
    | nil => simp [expand,cost]
    | cons l ws =>
      simp only [expand,List.length_append,List.length_replicate,List.length_cons,ih]
      simp [cost]; omega

theorem alpha (x : Nat) : first x = a x := by
  match x with
  | 0 | 1 | 2 => rfl
  | i+3 => simp [first,a]; split <;> omega

theorem descent (b : Nat → Nat) (k x : Nat) :
    eval b (List.replicate k false) x = run x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ',run,← ih,← alpha]
    simp [eval]

theorem agree (b : Nat → Nat) (ks : List Nat) (x : Nat) :
    eval b (expand ks) x = act b ks x := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    cases ks with
    | nil => exact descent b k x
    | cons l ws =>
      rw [expand,act,← ih,← descent b k x]
      simp [eval]

def Upper (n : Nat) (b : Nat → Nat) :=
  ∃ w : List Bool, w.length ≤ 5*n-13 ∧ ∃ t, ∀ i < n, eval b w i=t

theorem transfer {p : Nat} {b : Nat → Nat} (h : ∃ ks t, reset p b ks t) :
    Upper (p+3) b := by
  obtain ⟨ks,t,len,r⟩ := h
  refine ⟨expand ks,?_,t,?_⟩
  · rw [encoding]; omega
  intro i hi
  rw [agree]
  apply r
  omega

end Binary
