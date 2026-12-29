import Cluster
namespace Audit

-- Direct transcription of the zero-based transition vectors.
def a : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 0
  | i+3 => i+2

def b (n : Nat) : Nat → Nat
  | 0 => 2
  | 1 => 0
  | i+2 => if i+3 = n then (5 - (n%3))%3 else i+3

def eval (n : Nat) (w : List Bool) (x : Nat) :=
  w.foldl (fun i letter => if letter then b n i else a i) x

theorem agree (n : Nat) (hn : 6 ≤ n) (w : List Bool) (i : Nat) :
    eval n w i = Cluster.run n w i := by
  induction w generalizing i with
  | nil => rfl
  | cons c w ih =>
    change eval n w (if c then b n i else a i) = _
    rw [ih,Cluster.run]
    apply congrArg (Cluster.run n w)
    cases c
    · match i with
      | 0 | 1 | 2 => rfl
      | i+3 => simp [a,Cluster.original]; split <;> omega
    · match i with
      | 0 | 1 => rfl
      | i+2 =>
        simp [b,Cluster.original]
        split <;> split <;> omega

theorem sharp (n : Nat) (hn : 6 ≤ n) :
    (∃ w : List Bool, w.length = 5*n-13 ∧ ∀ i < n, eval n w i = 2) ∧
    (∀ w : List Bool, w.length < 5*n-13 → ∃ i < n, ∃ j < n, eval n w i ≠ eval n w j) := by
  obtain ⟨⟨w,len,h⟩,lower⟩ := Cluster.exactFamily n hn
  constructor
  · exact ⟨w,len,fun i hi => (agree n hn w i).trans (h i hi)⟩
  · intro v short
    apply Classical.byContradiction
    intro no
    apply Nat.not_le_of_gt short
    apply lower v
    intro i hi j hj
    rw [← agree n hn v i,← agree n hn v j]
    exact Classical.byContradiction fun ne => no ⟨i,hi,j,hj,ne⟩

#print axioms sharp
end Audit
