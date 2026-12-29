import Remaining
namespace Binary
open DoubleJump
variable {p j : Nat} {b : Nat → Nat}

theorem fixedBelow (H : Adjacent.Model p j b) (high : p+3<2*j)
    (res : p%3=1) (no : ¬Upper (p+3) b) (r : Nat) (hr : r≤2) :
    ∃ y, j≤y+r ∧ y+3+r≤p+2 ∧ y%3=(j-r)%3 ∧ b y=y := by
  have hp := H.size
  have hj := H.high
  have jr := Adjacent.jr H
  have fixed : b (p+2-r)=p+2-r := by
    have := H.bounds (p+2-r) (by omega)
    have := H.lower (p+2-r) (by omega) (by omega)
    omega
  let seq := fun k => List.replicate k 0
  have keep (k : Nat) : act b (seq (k+1)) (p+2-r)=p+2-r := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change act b (0::0::seq k) (p+2-r)=_
      rw [act,run,fixed]; exact ih
  have close (k : Nat) (l : k+r≤p-1) (e : act b (seq (k+1)) (j-r)=p+2-r) : False := by
    apply no
    apply transfer
    apply Adjacent.pair H r (seq k) (p+2-r)
    · simp [cost,seq]; omega
    intro x hx
    have shift : act b (r::seq k) x=act b (seq (k+1)) (x-r) := by
      change _=act b (0::seq k) (x-r)
      have A : run x r=x-r := by rw [descend,if_pos (by omega)]
      cases h : seq k with
      | nil => simp [act,A,run]
      | cons a t => simp [act,A,run]
    rw [shift]
    rcases hx with E|E <;> rw [E]
    · exact keep k
    exact e
  have aux (y k : Nat) (a : j≤y+r) (u : y+r≤p+2) (m : y%3=(j-r)%3)
      (q : j+3*k≤y+r) (e : act b (seq (k+1)) (j-r)=y) :
      ∃ z, j≤z+r ∧ z+3+r≤p+2 ∧ z%3=(j-r)%3 ∧ b z=z := by
    induction y using WellFounded.induction (measure (fun i => p+2-i)).wf generalizing k with
    | h y ih =>
      by_cases top : y=p+2-r
      · exact False.elim (close k (by omega) (e.trans top))
      by_cases eq : b y=y
      · exact ⟨y,a,by omega,m,eq⟩
      have := H.bounds y (by omega)
      have := H.lower y (by omega) (by omega)
      refine ih (b y) (show p+2-b y<p+2-y by omega) (k+1) (by omega) (by omega)
        (by omega) (by omega) ?_
      rw [← e]
      clear e
      generalize j-r=x
      induction k generalizing x with
      | zero => rfl
      | succ k ih =>
        change act b (0::0::0::seq k) x=b (act b (0::0::seq k) x)
        exact ih (by omega) (b x)
  exact aux (j-r) 0 (by omega) (by omega) rfl (by omega) rfl
#print axioms fixedBelow
end Binary
