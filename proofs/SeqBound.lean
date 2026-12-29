import SeqLong
namespace Binary.Seq
open DoubleJump
variable {p m : Nat} {H b : Nat → Nat}
namespace Model
variable (M : Model p m H b)
include M

theorem spacing (i : Nat) (u : i+2≤m) : H i+4≤H (i+2) := by
  have := (M.peak i (by omega)).1
  have := (M.peak (i+1) (by omega)).1
  change H i+4≤H (i+1+1)
  by_cases e : i%2=1
  · have R := M.evenZero i (by omega) e
    unfold len at R; omega
  have R := M.evenZero (i+1) (by omega) (by omega)
  unfold len at R; omega

theorem noReach (R : ∃ k, Reach b k (lastLen H m+2) ∧ k+H (m-3)<p) : False := by
  have := M.sum
  have := M.second.1
  have := M.data
  obtain ⟨k,Q,U⟩ := R
  apply M.balanced (y:=lastLen H m) (by omega) (by omega) (by omega)
  · intro i hi n
    have := (M.middleOther hi n).1; omega
  apply M.deadline (by omega) (by unfold phase; split <;> omega)
  intro j hj
  have := M.le hj (by omega)
  exact M.time Q (by omega) (by omega)

theorem interval {i : Nat} (hi : i<m)
    (a : H i<lastLen H m) (c : lastLen H m≤H (i+1)) :
    p+lastLen H m≤H (m-3)+H i+1+H (i+1) := by
  have Q := M.peak i hi
  obtain ⟨x,hx,X⟩ := Q.2.1
  have G := climb (M.cover i hi) hx (by omega) (y:=lastLen H m+2) (by omega) (by omega)
  apply Nat.le_of_not_gt
  intro e
  exact M.noReach ⟨_,G,by omega⟩

theorem bounds : 28≤p := by
  obtain ⟨l,u,N⟩ := M.range
  have A := M.first.1
  have := M.sum
  have := M.lagTime
  have := M.data
  have := M.even
  have B : H 1+4≤H 3 := M.spacing 1 (by omega)
  have C : H 3+4≤H 5 := M.spacing 3 (by omega)
  have D : H 5+4≤H 7 := M.spacing 5 (by omega)
  by_cases high : 10≤m
  · have G : H 7+4≤H 9 := M.spacing 7 (by omega)
    have := M.le (i:=9) (j:=m-1) (by omega) (by omega)
    omega
  rw [show m-3=5 by omega] at u
  have K : H 5+4≤H (m-1) := by rwa [show 5=m-3 by omega]
  have F : (H 4-H 3)%3=0 := M.evenZero 3 (by omega) (by decide)
  have G : H 3<H 4 := M.lt (by decide) (by omega)
  have Y : H 4<H 5 := M.lt (by decide) (by omega)
  by_cases low : lastLen H m≤H 4
  · have V := M.interval (i:=3) (by omega) l low
    change p+lastLen H m≤H (m-3)+H 3+1+H 4 at V
    rw [show m-3=5 by omega] at V
    omega
  have V := M.interval (i:=4) (by omega) (by omega) u
  change p+lastLen H m≤H (m-3)+H 4+1+H 5 at V
  rw [show m-3=5 by omega] at V
  omega
#print axioms bounds
end Model
end Binary.Seq

namespace Binary
theorem sequenceOf {p : Nat} {b : Nat → Nat} (hp : 3≤p)
    (v : Valid (p+3) b) (s : Sync (p+3) b) (no : ¬Upper (p+3) b)
    (miss : ∀ i<3, b i≠p+2) : ∃ m H, Seq.Model p m H b := by
  have := v 3 (by omega)
  have E : b 3≠p+2 := fun e => no (secondPeak hp v s miss e)
  have N : ¬b 1≤2 := fun e => no (otherJump hp v s miss e)
  exact Seq.modelOf hp v s no miss (by omega) (by omega)

theorem indirectSmall {p : Nat} {b : Nat → Nat} (hp : 3≤p) (l : p<28)
    (v : Valid (p+3) b) (s : Sync (p+3) b) (miss : ∀ i<3, b i≠p+2) :
    Upper (p+3) b := by
  apply Classical.byContradiction
  intro no
  obtain ⟨m,H,M⟩ := sequenceOf hp v s no miss
  have := M.bounds; omega
#print axioms indirectSmall
end Binary
