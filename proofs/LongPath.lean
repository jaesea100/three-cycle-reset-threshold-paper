import TreeRank
namespace ThreeCycle
open Parity
variable {n : Nat} {a : Letter n}

/-- Counting by independent indicator rows. -/
private theorem count (f : Nat → State n) (m : Nat)
    (inj : ∀ i j, i < m → j < i → f i ≠ f j) : m ≤ n := by
  apply triangular m n (fun j x => decide (x=(f j).val)) (fun i r => r (f i).val)
  · intros; rfl
  · intro i x y e
    exact e _ (f i).isLt
  · intros; simp
  · intro i hi j hj
    exact decide_eq_false (fun e => inj i j hi hj (Fin.ext e))

private theorem onto (f : Nat → State n)
    (inj : ∀ i j, i < n → j < i → f i ≠ f j) (s : State n) :
    ∃ i, i<n ∧ f i=s := by
  apply Classical.byContradiction
  intro miss
  have bound := count (fun i => if i=n then s else f i) (n+1) (by
    intro i j hi hj
    dsimp only
    rw [if_neg (show j≠n by omega)]
    split
    · exact fun e => miss ⟨j,by omega,e.symm⟩
    · exact inj i j (by omega) hj)
  omega

namespace Cycle
variable (C : Cycle a)

def FirstHit (s : State n) (d : Nat) :=
  C.On (power a d s) ∧ ∀ i, i<d → ¬ C.On (power a i s)

theorem firstHit (s : State n) (reach : ∃ k, C.On (power a k s)) :
    ∃ d, C.FirstHit s d := by
  obtain ⟨k,h⟩ := reach
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases q : ∃ i, i<k ∧ C.On (power a i s)
    · obtain ⟨i,lt,e⟩ := q
      exact ih i lt e
    exact ⟨k,h,fun i hi e => q ⟨i,hi,e⟩⟩

/-- Label 2 is the entry point, 0 and 1 follow it around the cycle.
Labels 3 through d+2 trace the path in reverse. -/
def label (a : Letter n) (s : State n) (d i : Nat) : State n :=
  if i=0 then a (power a d s) else
  if i=1 then a (a (power a d s)) else power a (d+2-i) s

theorem labelHit {s : State n} {d : Nat} (H : C.FirstHit s d) (i) (hi : i≤d+2) :
    C.FirstHit (label a s d i) (i-2) := by
  by_cases u : i=0
  · subst i; exact ⟨C.next H.1,by intros; omega⟩
  by_cases v : i=1
  · subst i; exact ⟨C.next (C.next H.1),by intros; omega⟩
  simp only [label,if_neg u,if_neg v]
  constructor
  · rw [← power_add,show d+2-i+(i-2)=d by omega]
    exact H.1
  intro k hk
  rw [← power_add]
  exact H.2 _ (by omega)

theorem labelInj {s : State n} {d : Nat} (H : C.FirstHit s d) :
    ∀ i j, i<d+3 → j<i → label a s d i ≠ label a s d j := by
  intro i j hi hj eq
  have I := C.labelHit H i (by omega)
  have J := C.labelHit H j (by omega)
  rw [eq] at I
  by_cases big : 3 ≤ i
  · exact I.2 _ (by omega : j-2<i-2) J.1
  have u := C.different H.1
  have v := C.different (C.next H.1)
  have w := C.different (C.next (C.next H.1))
  rw [C.period H.1] at w
  have alt : (i=1 ∧ j=0) ∨ (i=2 ∧ j=0) ∨ (i=2 ∧ j=1) := by omega
  rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [label] at eq
  · exact v eq.symm
  · exact u eq
  · exact w eq.symm

theorem depth {s : State n} {d : Nat} (H : C.FirstHit s d) : d+3 ≤ n :=
  count _ _ (C.labelInj H)

theorem fullPath (hn : 6 ≤ n) (reach : ∀ s, ∃ k, C.On (power a k s))
    (deep : ¬ Covers C (n-4)) : ∃ s, C.FirstHit s (n-3) := by
  apply Classical.byContradiction
  intro no
  apply deep
  intro x
  obtain ⟨d,h⟩ := C.firstHit x (reach x)
  have := C.depth h
  have nd : d ≠ n-3 := fun e => no ⟨x,e ▸ h⟩
  have e := C.stay h.1 (n-4-d)
  rwa [← power_add,show d+(n-4-d)=n-4 by omega] at e

theorem relabel (hn : 6 ≤ n) {s : State n} (H : C.FirstHit s (n-3)) :
    ∃ f : Nat → State n,
      (∀ x, ∃ i, i<n ∧ f i=x) ∧
      (∀ i j, i<n → j<n → f i=f j → i=j) ∧
      (∀ i, i<n → f (Binary.first i)=a (f i)) := by
  refine ⟨label a s (n-3),onto _ (by
    intro i j hi hj; exact C.labelInj H i j (by omega) hj),?_,?_⟩
  · intro i j hi hj e
    by_cases h : j<i
    · exact False.elim (C.labelInj H i j (by omega) h e)
    by_cases g : i<j
    · exact False.elim (C.labelInj H j i (by omega) g e.symm)
    omega
  intro i hi
  match i with
  | 0 => rfl
  | 1 => simp [Binary.first,label,C.period H.1]
  | 2 => simp [Binary.first,label]
  | k+3 =>
    simp only [Binary.first,label,show k+2≠0 by omega,show k+2≠1 by omega,
      show k+3≠0 by omega,show k+3≠1 by omega,if_false]
    rw [show n-3+2-(k+2)=n-3+2-(k+3)+1 by omega,power]

#print axioms relabel
end Cycle
end ThreeCycle
