import IndirectDone
import LastJump

namespace Binary

theorem highAdjacentDone {p : Nat} {b : Nat → Nat} (D : DirectResidual p b) :
    Upper (p+3) b :=
  transfer (Adjacent.LastJump.goal D.model D.high D.residue D.four.1 D.apart)

/-- The sharp reset threshold, for all sizes and all valid synchronizing maps. -/
theorem sharpUnrestricted (n : Nat) (hn : 6 ≤ n) :
    (∀ k, Universal n k → 5*n-13 ≤ k) ∧ Universal n (5*n-13) :=
  sharp_of_direct n hn (fun _ _ D => highAdjacentDone D)

theorem universal_iff (n k : Nat) (hn : 6 ≤ n) :
    Universal n k ↔ 5*n-13 ≤ k := by
  refine ⟨(sharpUnrestricted n hn).1 k, ?_⟩
  intro budget b v s
  obtain ⟨w,l,t,h⟩ := (sharpUnrestricted n hn).2 b v s
  exact ⟨w,Nat.le_trans l budget,t,h⟩

#print axioms highAdjacentDone
#print axioms sharpUnrestricted
#print axioms universal_iff
end Binary

/-- Statement with validity, synchronization, and the word bound expanded. -/
theorem Binary.expandedThreshold (n k : Nat) (hn : 6 ≤ n) :
    (∀ b : Nat → Nat, (∀ x < n, b x < n) →
      (∃ w : List Bool, ∃ t, ∀ x < n, Binary.eval b w x = t) →
      ∃ w : List Bool, w.length ≤ k ∧ ∃ t, ∀ x < n, Binary.eval b w x = t)
      ↔ 5*n-13 ≤ k :=
  Binary.universal_iff n k hn

/-- The maximum is attained by the specific transition map in ClusterAudit. -/
theorem Binary.exactMaximum (n : Nat) (hn : 6 ≤ n) :
    Binary.Universal n (5*n-13) ∧ Binary.Valid n (Audit.b n) ∧
    Binary.Sync n (Audit.b n) ∧
    (∀ k, Binary.AtMost n k (Audit.b n) ↔ 5*n-13 ≤ k) := by
  obtain ⟨⟨w,len,h⟩,lower⟩ := Audit.sharp n hn
  have ok : ∀ i < n, Binary.eval (Audit.b n) w i = 2 := h
  refine ⟨(Binary.sharpUnrestricted n hn).2, ?_, ⟨w,2,ok⟩, ?_⟩
  · intro i hi
    match i with
    | 0 | 1 => simp [Audit.b] <;> omega
    | i+2 => simp [Audit.b]; split <;> omega
  intro k
  constructor
  · rintro ⟨u,l,t,f⟩
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨i,hi,j,hj,ne⟩ := lower u (by omega)
    exact ne ((f i hi).trans (f j hj).symm)
  · intro budget
    exact ⟨w,by omega,2,ok⟩

#check Binary.sharpUnrestricted
#check Binary.expandedThreshold
#print axioms Binary.expandedThreshold
#print axioms Binary.exactMaximum
