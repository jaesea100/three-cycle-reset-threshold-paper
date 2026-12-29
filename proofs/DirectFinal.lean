import Remaining
import Exclude
namespace Binary
open DoubleJump
variable {p : Nat} {b : Nat → Nat}

theorem directHigh (hp : 12≤p) (h : Valid (p+3) b) (s : Sync (p+3) b)
    (no : ¬Upper (p+3) b) (top : ∃ x<3, b x=p+2) : HighResidual p b := by
  rcases directResidual hp h s no top with H|⟨g,e,hg,hr,L,he,z,a,c,d,l,_,hit⟩
  · exact H
  have M : Groups.Setup p g e b := ⟨h,s,no,hg,hr,L,he,z,a,c⟩
  exfalso
  rcases hit with H|H
  · exact M.miss (.inl rfl) (by omega) (by unfold phase; split <;> omega) H
  exact M.miss (.inr rfl) (by omega) d H

theorem directOutside (hp : 12≤p) (h : Valid (p+3) b) (s : Sync (p+3) b)
    (top : ∃ x<3, b x=p+2)
    (outside : b 0≠p+2 ∨ b 1≠p ∨ b 2≠p+1 ∨ 2*b 3≤p+3 ∨ p%3=2 ∨ p<b 3+4) :
    Upper (p+3) b := by
  apply Classical.byContradiction
  intro no
  have M := directHigh hp h s no top
  have := M.model.zero
  have := M.model.one
  have := M.model.two
  have := M.high
  have := M.residue
  have := M.four
  omega

theorem sharp_of_residual (n : Nat) (hn : 6≤n)
    (small : ∀ p, 3≤p → p<12 → ∀ b, Valid (p+3) b → Sync (p+3) b → Upper (p+3) b)
    (high : ∀ p b, HighResidual p b → Upper (p+3) b)
    (indirectCase : ∀ p, 12≤p → ∀ b, Valid (p+3) b → Sync (p+3) b →
      (∀ x<3, b x≠p+2) →
      (∃ t, 0<t ∧ t<p ∧ Covered b t ∧ Sole b t ∧ Peak b t p ∧
        ¬Law b (t+3) ∧ ∀ z≤p+2, z≠t+3 → Law b z) → Upper (p+3) b) :
    (∀ k, Universal n k → 5*n-13≤k) ∧ Universal n (5*n-13) := by
  apply sharp_threshold_of_cases n hn small _ indirectCase
  intro p hp b h s top
  apply Classical.byContradiction
  intro no
  exact no (high p b (directHigh hp h s no top))
#print axioms directHigh
#print axioms directOutside
#print axioms sharp_of_residual
end Binary
