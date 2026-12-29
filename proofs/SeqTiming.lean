import SeqPeaks
namespace Binary.Seq
open DoubleJump
variable {p m : Nat} {H b : Nat → Nat}
namespace Model
variable (M : Model p m H b)
include M

theorem identity {i : Nat} (u : i≤p+2) (n : i≠q H m) : phase (b i)=phase i := by
  have := M.shift
  have := M.second.1
  have := phlt i
  rw [M.affine M.trans u n]; omega

theorem first : 4≤H 1 ∧ b (H 1+2)=1 := by
  have := M.even
  have := M.many
  have := M.long
  obtain ⟨R,S⟩ := M.second
  have Q : H 1%3=1 := R
  have := M.lt (i:=2) (j:=3) (by omega) (by omega)
  have := M.lt (i:=1) (j:=2) (by omega) (by omega)
  have E := M.evenZero 1 (by omega) (by decide)
  change (H 2-H 1)%3=0 at E
  have T : phase (H 2+2)=1 := by unfold phase; split <;> omega
  have D : 4≤H 1 := by
    by_cases e : H 1=1
    · exfalso
      apply M.pair (d:=H 2) (by omega) (by omega) [true,true] (by simp; omega)
      change b (b (H 2+2))=b (b (phase (H 2+2)))
      have A := M.advance (i:=1) (by omega)
      rw [show q H 1=3 by rw [q,M.start]] at A
      rw [S,S,T,M.one,e]; exact A.symm
    omega
  refine ⟨D,?_⟩
  have Z := M.start
  have G : phase (H 1+2)=1 := by unfold phase; split <;> omega
  have U := M.ub (i:=1) (by omega)
  have N : H 1+2≠q H m := by
    have := M.last.1
    have := M.le (i:=1) (j:=m-1) (by omega) (by omega)
    omega
  have K := M.identity (i:=H 1+2) (by omega) N
  rcases M.peakDrop (i:=0) (by omega) (by change H 0+3≤H 1; omega) with L|⟨_,L⟩
  · change b (H 1+2)≤H 0+2 at L
    rw [show phase (b (H 1+2))=b (H 1+2) from if_pos (by omega),G] at K; exact K
  exfalso
  apply M.pair (d:=H 1) (by omega) (by omega) [true] (by simp; omega)
  change b (H 1+2)=b (phase (H 1+2))
  rw [G,M.one]; exact L

theorem zero : b 0=0 := by
  have := M.last.1
  have L := M.low 0 (by decide) (by decide)
  have E := M.identity (i:=0) (by omega) (by omega)
  rw [show phase (b 0)=b 0 from if_pos L] at E; exact E

theorem two : b 2=2 := by
  have := M.last.1
  have L := M.low 2 (by decide) (by decide)
  have E := M.identity (i:=2) (by omega) (by omega)
  rw [show phase (b 2)=b 2 from if_pos L] at E; exact E

theorem time {k i x : Nat} (R : Reach b k x) (u : i≤m) (l : k+H i<p) :
    eval b (path H b i) x≠q H m := by
  obtain ⟨v,hv,c,hc,V⟩ := R
  intro E
  apply M.defect.1
  apply lawAt M.valid M.no (v ++ path H b i) (by rw [List.length_append,M.length u]; omega)
    _ ⟨c,hc,by rw [app,V,E]⟩
  intro j hj n
  exact M.law _ (by have := closed M.valid (v ++ path H b i) (x:=j) (by omega); omega) n

theorem peakReach {d : Nat} (u : d<lastLen H m) : Reach b (H (m-1)+1+d) (p+2-d) := by
  have := M.many
  have := M.sum
  obtain ⟨x,hx,X⟩ := M.last.2.2.1.2.1
  have R := climb (M.cover (m-1) (by omega)) hx (by omega) (y:=p+2-d) (by omega) (by omega)
  rwa [show b x-(p+2-d)=d by omega] at R

theorem lagTime : H (m-3)+4≤H (m-1) := by
  have := M.many
  have := M.even
  have R := M.evenZero (m-3) (by omega) (by omega)
  unfold len at R
  rw [show m-3+1=m-2 by omega] at R
  have := M.lt (i:=m-3) (j:=m-2) (by omega) (by omega)
  have := M.lt (i:=m-2) (j:=m-1) (by omega) (by omega)
  omega

theorem target {x : Nat} (u : x≤p+2) (f : phase x=2)
    (R : ∃ k, Reach b k x ∧ k+H (m-3)<p) : proj p b (w H b m) x=2 := by
  obtain ⟨k,r,l⟩ := R
  have := M.second.1
  have A : Avoid H b m x := by
    apply M.deadline u (by omega)
    intro i hi
    have := M.le hi (by omega)
    exact M.time r (by omega) (by omega)
  have := M.ordinary u (by omega) A
  have : proj p b (w H b m) x<3 := Nat.mod_lt _ (by decide)
  omega

theorem late (u : lastLen H m≤H (m-1)) : lastLen H m≤H (m-3) := by
  have := M.sum
  have := M.many
  have := M.second.1
  have := M.data
  apply Nat.le_of_not_gt
  intro n
  apply M.balanced (y:=lastLen H m) (by omega) (by omega) (by omega)
  · intro i hi ne
    have := (M.middleOther hi ne).1; omega
  apply M.deadline (by omega) (by unfold phase; split <;> omega)
  intro i hi
  have := M.le hi (by omega)
  exact M.time (reachable (M.cover (m-1) (by omega)) _ (by omega)) (by omega) (by omega)
#print axioms late
end Model
end Binary.Seq
