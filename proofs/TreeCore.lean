import Rotation

namespace ThreeCycle
variable {n : Nat}

abbrev State (n : Nat) := Fin n
abbrev Letter (n : Nat) := State n → State n
abbrev Word := List Bool

def power (a : Letter n) : Nat → Letter n
  | 0, x => x
  | k+1, x => a (power a k x)

def run (a b : Letter n) : Word → Letter n
  | [], x => x
  | false::w, x => run a b w (a x)
  | true::w, x => run a b w (b x)

def Reset (a b : Letter n) (w : Word) := ∀ x y, run a b w x = run a b w y
def Sync (a b : Letter n) := ∃ w, Reset a b w
def Within (a b : Letter n) (k : Nat) := ∃ w, Reset a b w ∧ w.length ≤ k

structure Cycle (a : Letter n) where
  x : State n
  y : State n
  z : State n
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  ax : a x = y
  ay : a y = z
  az : a z = x

variable {a b : Letter n}

def Cycle.On (C : Cycle a) (s : State n) := s=C.x ∨ s=C.y ∨ s=C.z

/-- Every state eventually enters the same three distinct cyclic states. -/
def OneCluster (a : Letter n) := ∃ C : Cycle a, ∀ s, ∃ k, C.On (power a k s)

theorem power_add (a : Letter n) (k l : Nat) (s : State n) :
    power a (k+l) s = power a l (power a k s) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Nat.add_succ,power,ih,power]

theorem run_append (a b : Letter n) (u v : Word) (s : State n) :
    run a b (u++v) s = run a b v (run a b u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons c w ih => cases c <;> simp [run,ih]

def steps (k : Nat) := List.replicate k false

theorem run_steps (a b : Letter n) (k : Nat) (s : State n) :
    run a b (steps k) s = power a k s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show steps (k+1) = steps k ++ [false] by simp [steps,List.replicate_succ'],
        run_append,ih]
    rfl

namespace Cycle
variable (C : Cycle a)

theorem next {s} (h : C.On s) : C.On (a s) := by
  rcases h with rfl|rfl|rfl <;> simp [On,C.ax,C.ay,C.az]

theorem stay {s} (h : C.On s) (k : Nat) : C.On (power a k s) := by
  induction k with
  | zero => exact h
  | succ k ih => exact C.next ih

theorem period {s} (h : C.On s) : a (a (a s)) = s := by
  rcases h with rfl|rfl|rfl <;> simp [C.ax,C.ay,C.az]

theorem different {s} (h : C.On s) : s ≠ a s := by
  rcases h with rfl|rfl|rfl <;> simp [C.ax,C.ay,C.az,C.xy,C.yz,Ne.symm C.xz]

theorem cancel {s t} (hs : C.On s) (ht : C.On t) (k : Nat)
    (e : power a k s = power a k t) : s=t := by
  induction k with
  | zero => exact e
  | succ k ih =>
    apply ih
    rw [power,power] at e
    exact (C.period (C.stay hs k)).symm.trans
      ((congrArg (fun u => a (a u)) e).trans (C.period (C.stay ht k)))

def code (s : State n) : Fin 3 := if s=C.x then 0 else if s=C.y then 1 else 2
theorem codes : C.code C.x=0 ∧ C.code C.y=1 ∧ C.code C.z=2 := by
  simp [code,Ne.symm C.xy,Ne.symm C.xz,Ne.symm C.yz]

theorem decode {s t} (hs : C.On s) (ht : C.On t) (e : C.code s = C.code t) : s=t := by
  obtain ⟨x,y,z⟩ := C.codes
  rcases hs with rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> simp_all

theorem rotate {s} (hs : C.On s) (r : Fin 3) :
    (C.code (power a r.val s)).val = ((C.code s).val+r.val)%3 := by
  obtain ⟨x,y,z⟩ := C.codes
  have hr : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases hr with rfl|rfl|rfl <;> rcases hs with rfl|rfl|rfl <;>
    simp [power,C.ax,C.ay,C.az,x,y,z] <;> decide

end Cycle
end ThreeCycle
