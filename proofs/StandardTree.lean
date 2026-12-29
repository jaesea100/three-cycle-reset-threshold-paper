import Transport
namespace ThreeCycle
variable {n : Nat} {a b : Letter n}

/-- Both choices of distinguished binary letter have the same reset lengths. -/
def flipWord (w : Word) := w.map Bool.not

theorem flipRun (a b : Letter n) (w : Word) (x : State n) :
    run b a (flipWord w) x = run a b w x := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    cases c <;> simp only [flipWord,List.map_cons,Bool.not_true,Bool.not_false,run] <;>
      apply ih

theorem flipReset {w : Word} (r : Reset a b w) : Reset b a (flipWord w) := by
  intro x y
  rw [flipRun,flipRun,r x y]

theorem flipWithin {k : Nat} (h : Within a b k) : Within b a k := by
  obtain ⟨w,r,l⟩ := h
  exact ⟨flipWord w,flipReset r,by simpa [flipWord] using l⟩

def standard (hn : 6 ≤ n) (i : State n) : State n :=
  ⟨Binary.first i.val,by
    have := i.isLt
    match h : i.val with
    | 0 | 1 | 2 | k+3 => simp [Binary.first]; all_goals omega⟩

def standardCycle (hn : 6 ≤ n) : Cycle (standard hn) where
  x := ⟨0,by omega⟩
  y := ⟨1,by omega⟩
  z := ⟨2,by omega⟩
  xy := by intro e; have := congrArg Fin.val e; simp at this
  xz := by intro e; have := congrArg Fin.val e; simp at this
  yz := by intro e; have := congrArg Fin.val e; simp at this
  ax := rfl
  ay := rfl
  az := rfl

theorem standardCluster (hn : 6 ≤ n) : OneCluster (standard hn) := by
  refine ⟨standardCycle hn,?_⟩
  intro s
  refine ⟨n,?_⟩
  have eq (k : Nat) : (power (standard hn) k s).val = DoubleJump.run s.val k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change Binary.first (power (standard hn) k s).val = _
      rw [Binary.alpha,ih,DoubleJump.run]
  have bound : (power (standard hn) n s).val < 3 := by
    rw [eq,DoubleJump.descend,if_neg (by omega)]
    exact Nat.mod_lt _ (by decide)
  change _ = (⟨0,by omega⟩ : Fin n) ∨ _ = (⟨1,by omega⟩ : Fin n) ∨ _ = (⟨2,by omega⟩ : Fin n)
  simp only [Fin.ext_iff]
  omega

def standardCoordinates (hn : 6 ≤ n) : Coordinates (standard hn) where
  label i := ⟨i%n,Nat.mod_lt _ (by omega)⟩
  index x := x.val
  range x := x.isLt
  right x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  left i hi := Nat.mod_eq_of_lt hi
  edge i hi := by
    have e : Binary.first i < n := by
      match i with
      | 0 | 1 | 2 | k+3 => simp [Binary.first]; all_goals omega
    apply Fin.ext
    change Binary.first i % n = Binary.first (i%n)
    rw [Nat.mod_eq_of_lt e,Nat.mod_eq_of_lt hi]
end ThreeCycle
