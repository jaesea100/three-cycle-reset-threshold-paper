import Trim
import ClusterAudit

namespace Binary

def AtMost (n k : Nat) (b : Nat → Nat) :=
  ∃ w : Word, w.length ≤ k ∧ ∃ t, ∀ x < n, eval b w x = t

def Universal (n k : Nat) := ∀ b, Valid n b → Sync n b → AtMost n k b

theorem bounds (n : Nat) (hn : 6≤n) :
    (∀ k, Universal n k → 5*n-13 ≤ k) ∧ Universal n (5*n-11) := by
  constructor
  · intro k univ
    obtain ⟨⟨u,_,ok⟩,sharp⟩ := Audit.sharp n hn
    have valid : Valid n (Audit.b n) := by
      intro x hx
      match x with
      | 0 | 1 => simp [Audit.b]; omega
      | i+2 => simp [Audit.b]; split <;> omega
    have eq (w : Word) (i : Nat) : eval (Audit.b n) w i = Audit.eval n w i := rfl
    have sy : Sync n (Audit.b n) := ⟨u,2,fun i hi => (eq u i).trans (ok i hi)⟩
    obtain ⟨w,len,t,ht⟩ := univ _ valid sy
    apply Classical.byContradiction
    intro no
    obtain ⟨i,hi,j,hj,ne⟩ := sharp w (by omega)
    exact ne (((eq w i).symm.trans (ht i hi)).trans ((ht j hj).symm.trans (eq w j)))
  · obtain ⟨p,rfl⟩ : ∃ p, n=p+3 := ⟨n-3,by omega⟩
    intro b h s
    rcases reduction h s with ⟨w,l,t,r⟩|⟨_,_,w,l,t,r⟩ <;> exact ⟨w,by omega,t,r⟩

#print axioms bounds
end Binary
