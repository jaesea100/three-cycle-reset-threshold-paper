import SeqBudget
namespace Binary.Seq.Model
open DoubleJump
variable {p m : Nat} {H b : Nat → Nat} (M : Model p m H b)
include M

theorem tall {r : Nat} (hr : r+1≤m-3) (a : H r<lastLen H m)
    (c : lastLen H m≤H (r+1)) :
    ∃ x, x<3 ∧ x≠1 ∧ p+2<H (r+1)+middle H b m x ∧ middle H b m x≤H (m-1)+2 := by
  have N := M.range
  have := M.lagTime
  have := M.sum
  have := M.data
  have := M.second.1
  have := M.le hr (by omega)
  have := M.crossing (by omega) a c
  let y := H (r+1)-H (r+1)%3
  have A : lastLen H m≤y ∧ y≤H (r+1) ∧ H (r+1)≤y+2 ∧ y%3=0 := by unfold y; omega
  apply Classical.byContradiction
  intro no
  apply M.balanced (y:=y) (by omega) (by omega) (by omega)
  · intro i l n
    rcases (M.middleOther l n).1 with h|h
    · by_cases e : p+2<H (r+1)+middle H b m i
      · exact False.elim (no ⟨i,l,n,e,h⟩)
      exact .inl (by omega)
    exact .inr h
  apply M.deadline (by omega) (by unfold phase; split <;> omega)
  intro i hi
  have := M.le hi (by omega)
  obtain ⟨L,⟨x,hx,X⟩,_⟩ := M.peak r (by omega)
  have G := climb (M.cover r (by omega)) hx (by omega) (y:=y+2) (by omega) (by omega)
  exact M.time G (by omega) (by omega)

theorem restrictReach {x t i : Nat} (R : Reach b t x) (hi : i<m) (a : t<H i) :
    b x≤H i+2 := by
  apply fence M.valid M.sync M.no (M.cover i hi) (Nat.le_of_lt (M.ub hi))
  obtain ⟨v,hv,c,hc,F⟩ := R
  exact ⟨v++[true],by simp; omega,c,hc,by rw [app,F]; rfl⟩

theorem delay {x r k : Nat} (l : x<3) (n : x≠1) (hr : 0<r) (a : r+1≤k) (u : k≤m) :
    Reach b (H r+H k-H (r+1)) (eval b (path H b k) x) := by
  have G := M.lagTwo (i:=r-1) l n (by omega)
  rw [show r-1+2=r+1 by omega] at G
  have := M.le (i:=r-1) (j:=r) (by omega) (by omega)
  exact M.extendPath (j:=r+1) (reachable (M.cover r (by omega)) _ (by omega)) a u
#print axioms tall
end Binary.Seq.Model
