import Single
import Reflect
open DoubleJump
namespace Single
set_option maxHeartbeats 2500000

-- Both remaining permutations. These hypotheses are the single-tail
-- structural reduction, not an assumption about any candidate word.
theorem reduced (p : Nat) (b : Nat → Nat) (hp : 12 ≤ p)
    (b0 : b 0=p+2) (b1 : b 1≤2) (b2 : b 2≤2) (b3 : b 3<p+2)
    (fj : (phase (b 3)+p)%3=2)
    (edges : ∀ i ≤ p+2, i ≠ 3 → b i≤p+2 ∧ (i≥4 → b i≤2 ∨ i≤b i+1))
    (phases : (∀ i ≤ p+2, i ≠ 3 → (phase (b i)+p)%3=(2+phase i)%3) ∨
              (∀ i ≤ p+2, i ≠ 3 → (phase (b i)+p)%3=(5-phase i)%3)) :
    ∃ w z, reset p b w z := by
  have get1 : phase (b 1)=b 1 := by unfold phase; split <;> omega
  have get2 : phase (b 2)=b 2 := by unfold phase; split <;> omega
  have p1 : phase 1=1 := rfl
  have p2 : phase 2=2 := rfl
  have ft : phase (p+2)=(4+2*(p+2))%3 := by unfold phase; split <;> omega
  rcases phases with h|h
  · have f1:=h 1 (by omega) (by omega)
    have f2:=h 2 (by omega) (by omega)
    rw [get1,p1] at f1
    rw [get2,p2] at f2
    by_cases jt : 3 ≤ b 3
    · obtain ⟨w,hw⟩:=tail p (b 3) (b 2) (b 1) b hp jt b3 fj b2 (by omega) b1
        (by omega) b0 rfl rfl rfl (by
          intro i l n f
          have m:=h i l n
          rw [f] at m
          exact ⟨(edges i l n).1,by omega⟩)
      exact ⟨w,2,hw⟩
    have fc : phase (b 3)=b 3 := by unfold phase; split <;> omega
    rw [fc] at fj
    by_cases hz : p%3=0
    · have g:=h (p+2) (by omega) (by omega)
      rw [ft] at g
      obtain ⟨l,k⟩:=edges (p+2) (by omega) (by omega)
      specialize k (by omega)
      have bt : b (p+2)=1 := by unfold phase at g; split at g <;> omega
      exact ⟨_,_,cycleZero p b hp hz b0 (by omega) (by omega) (by omega) bt⟩
    have f4:=h 4 (by omega) (by omega)
    rw [show phase 4=0 by rfl] at f4
    apply cycle p (p%3) (b 4) b hp rfl (by omega) (edges 4 (by omega) (by omega)).1
      (by omega) b0 (by omega) (by omega) (by omega) rfl
    obtain ⟨l,k⟩:=edges (p+3-p%3) (by omega) (by omega)
    specialize k (by omega)
    have g:=h (p+3-p%3) (by omega) (by omega)
    unfold phase at g
    (repeat' split at g) <;> omega
  · have ho : Ordinary p b := by
      intro i l n
      obtain ⟨v,k⟩:=edges i l n
      refine ⟨v,?_,k,h i l n⟩
      intro hi
      have e : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases e with rfl|rfl|rfl <;> omega
    have f1:=h 1 (by omega) (by omega)
    have f2:=h 2 (by omega) (by omega)
    rw [get1,p1] at f1
    rw [get2,p2] at f2
    by_cases hz : p%3=0
    · exact ⟨_,_,reflectionZero p (b 3) b hp hz b3 fj b0 (by omega) (by omega) rfl ho⟩
    obtain ⟨w,hw⟩:=reflection p (p%3) (b 3) b hp rfl (by omega) b3 fj b0
      (by omega) (by omega) rfl ho
    exact ⟨w,2,hw⟩

#print axioms reduced
end Single
