import SeqFour
namespace Binary.Seq.Model
variable {p m : Nat} {H b : Nat → Nat} (M : Model p m H b)
include M
theorem crossing {i : Nat} (hi : i<m)
    (a : H i<lastLen H m) (c : lastLen H m≤H (i+1)) :
    lastLen H m+7≤H (i+1) := by
  have := M.lagTime
  have := M.sum
  have N := M.range
  have I := M.interval hi a c
  have Q := M.peak i hi
  obtain ⟨x,hx,X⟩ := Q.2.1
  have G := climb (M.cover i hi) hx (by omega) (y:=lastLen H m+3+2) (by omega) (by omega)
  apply Nat.le_of_not_gt
  intro e
  apply M.threeMore (lastLen H m+3) (.inr rfl)
  intro j hj
  have := M.le hj (by omega)
  exact M.time G (by omega) (by omega)

theorem manyStates : 34≤p := by
  obtain ⟨a,c,d⟩ := M.range
  have := M.first.1
  have := M.sum
  have := M.lagTime
  have := M.fourth
  have := M.data
  have B : H 1+4≤H 3 := M.spacing 1 (by omega)
  have C : H 3+4≤H 5 := M.spacing 3 (by omega)
  have F : (H 4-H 3)%3=0 := M.evenZero 3 (by omega) (by decide)
  have G : H 3<H 4 := M.lt (by decide) (by omega)
  by_cases e : H 5<lastLen H m
  · omega
  have J : lastLen H m+7≤H 5 := M.crossing (i:=4) (by omega) M.fourth (Nat.le_of_not_gt e)
  have := M.le (i:=5) (j:=m-3) (by omega) (by omega)
  omega
#print axioms manyStates
end Binary.Seq.Model
