import LongPath
namespace ThreeCycle
variable {n : Nat} {a b : Letter n}

/-- A coordinate system on the given states conjugating the distinguished
letter to the standard full tail. -/
structure Coordinates (a : Letter n) where
  label : Nat → State n
  index : State n → Nat
  range : ∀ x, index x < n
  right : ∀ x, label (index x) = x
  left : ∀ i, i<n → index (label i)=i
  edge : ∀ i, i<n → label (Binary.first i)=a (label i)

theorem Cycle.coordinates (C : Cycle a) (hn : 6 ≤ n)
    (reach : ∀ s, ∃ k, C.On (power a k s)) (deep : ¬ Covers C (n-4)) :
    Nonempty (Coordinates a) := by
  obtain ⟨s,h⟩ := C.fullPath hn reach deep
  obtain ⟨f,onto,inj,edge⟩ := C.relabel hn h
  let g := fun x => Classical.choose (onto x)
  have spec (x) : g x < n ∧ f (g x) = x := Classical.choose_spec (onto x)
  exact ⟨⟨f,g,fun x => (spec x).1,fun x => (spec x).2,
    fun i hi => inj _ _ (spec (f i)).1 hi (spec (f i)).2,edge⟩⟩

namespace Coordinates
variable (D : Coordinates a)

def pull (b : Letter n) (i : Nat) := D.index (b (D.label i))
def push (g : Nat → Nat) (x : State n) := D.label (g (D.index x))

theorem valid (b : Letter n) : Binary.Valid n (D.pull b) :=
  fun _ _ => D.range _

theorem eval (hn : 6 ≤ n) {g : Nat → Nat} (v : Binary.Valid n g)
    (e : ∀ i, i<n → D.label (g i) = b (D.label i)) (w : Word)
    (i : Nat) (hi : i<n) :
    Binary.eval g w i < n ∧ D.label (Binary.eval g w i) = run a b w (D.label i) := by
  induction w generalizing i with
  | nil => exact ⟨hi,rfl⟩
  | cons c w ih =>
    cases c
    · have h : Binary.first i < n := by
        match i with
        | 0 | 1 | 2 | k+3 => simp [Binary.first]; all_goals omega
      have q := ih _ h
      rw [D.edge i hi] at q
      exact q
    · have q := ih _ (v i hi)
      rw [e i hi] at q
      exact q

theorem reset_iff (hn : 6 ≤ n) {g : Nat → Nat} (v : Binary.Valid n g)
    (e : ∀ i, i<n → D.label (g i) = b (D.label i)) (w : Word) :
    Reset a b w ↔ ∃ t, ∀ i<n, Binary.eval g w i=t := by
  have E := D.eval hn v e w
  constructor
  · intro r
    refine ⟨D.index (run a b w (D.label 0)),?_⟩
    intro i hi
    rw [← r (D.label i) (D.label 0),← (E i hi).2,D.left _ (E i hi).1]
  · rintro ⟨t,ht⟩ x y
    have P (s) : D.label t = run a b w s := by
      have q := (E (D.index s) (D.range s)).2
      rwa [ht _ (D.range s), D.right] at q
    exact (P x).symm.trans (P y)

theorem pull_iff (hn : 6 ≤ n) (b : Letter n) (w : Word) :
    Reset a b w ↔ ∃ t, ∀ i<n, Binary.eval (D.pull b) w i=t :=
  D.reset_iff hn (D.valid b) (fun _ _ => D.right _) w

theorem push_iff (hn : 6 ≤ n) {g : Nat → Nat} (v : Binary.Valid n g) (w : Word) :
    Reset a (D.push g) w ↔ ∃ t, ∀ i<n, Binary.eval g w i=t :=
  D.reset_iff hn v (fun i hi => by simp [push,D.left i hi]) w

#print axioms pull_iff
#print axioms push_iff
end Coordinates
end ThreeCycle
