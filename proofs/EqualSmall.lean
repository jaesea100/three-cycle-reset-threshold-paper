import EqualLast
import SmallDirect
namespace Binary.EqBlock
open DoubleJump Small
variable {h : Nat} {b : Nat → Nat}

def base (h x i : Nat) := if i=0 then x else if i=1 then phase (2*h+2)
  else if x=2 then h+2 else 2

def table (h x : Nat) : Box := fun i =>
  if i<3 then [base h x i] else if i=3 then [2*h+2] else
    (List.range (2*h+3)).filter fun v =>
      if i=h+3 then decide (v<2*h+2 ∧ phase v=phase (2*h+2))
      else decide ((i≤h+2 → v≤h+2) ∧ phase v=phase (base h x (phase i)))

theorem inside (M : Model h b) : Inside b (2*h) (table h (b 0)) := by
  obtain ⟨S,V,F⟩ := narrow M
  have := M.size
  have E (i : Nat) (hi : i<3) : b i=base h (b 0) i := by
    have D : i=0 ∨ i=1 ∨ i=2 := by omega
    unfold base
    have R : phase (2*h+2)=(4+2*(2*h+2))%3 := if_neg (by omega)
    unfold Cases at S
    rcases D with rfl|rfl|rfl <;> (repeat' split) <;> omega
  intro i hi
  unfold table
  split
  · simp [E i (by omega)]
  split
  · subst i; simp [M.three]
  rw [List.mem_filter,List.mem_range]
  refine ⟨M.valid i hi,?_⟩
  split
  · subst i; exact decide_eq_true ⟨V,F⟩
  apply decide_eq_true
  refine ⟨fun u => M.bound i u (by omega),?_⟩
  rw [← E _ (phlt i)]
  exact M.law i (by omega) (by omega)

theorem useCert (M : Model h b) (x : Nat) (e : b 0=x) (c : Cert)
    (ok : check (2*h) c (table h x)=true) : Upper (2*h+3) b := by
  subst x
  exact sound M.valid (inside M) c ok
end Binary.EqBlock
