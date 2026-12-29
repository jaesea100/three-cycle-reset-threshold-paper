import EqualCert
namespace Binary
variable {p h : Nat} {b : Nat → Nat}

theorem EqBlock.all (M : EqBlock.Model h b) : Upper (2*h+3) b := by
  by_cases big : 6≤h
  · exact EqBlock.large M big
  have := M.size
  have := M.res
  have S := (EqBlock.narrow M).1
  unfold EqBlock.Cases at S
  have : h=2 ∨ h=4 ∨ h=5 := by omega
  rcases this with rfl|rfl|rfl
  · by_cases e : b 0=2
    · exact EqBlock.small2_2 M e
    exact EqBlock.small2_4 M (by omega)
  · exact EqBlock.small4_6 M (by omega)
  by_cases e : b 0=2
  · exact EqBlock.small5_2 M e
  exact EqBlock.small5_7 M (by omega)

theorem secondPeak (hp : 3≤p) (v : Valid (p+3) b) (s : Sync (p+3) b)
    (miss : ∀ i<3, b i≠p+2) (T : b 3=p+2) : Upper (p+3) b := by
  by_cases one : 3≤b 1
  · exact twoFromOne hp v s miss T one
  apply Classical.byContradiction
  intro no
  rcases indirectShape hp v s no miss with E|⟨d,_,_,_,_,_,Q,_⟩
  · omega
  have e : p=2*d := by omega
  subst p
  exact no (EqBlock.all (EqBlock.build v s no miss T (by omega) hp))

theorem sharp_after_second (n : Nat) (hn : 6≤n)
    (high : ∀ p b, DirectResidual p b → Upper (p+3) b)
    (many : ∀ p, 3≤p → ∀ b, IndirectResidual p b → b 3<p+2 → Upper (p+3) b) :
    (∀ k, Universal n k → 5*n-13≤k) ∧ Universal n (5*n-13) := by
  apply sharp_of_two n hn high
  intro p hp b M
  have := M.valid 3 (by omega)
  by_cases e : b 3=p+2
  · exact secondPeak hp M.valid M.sync M.miss e
  exact many p hp b M (by omega)
#print axioms EqBlock.all
#print axioms secondPeak
#print axioms sharp_after_second
end Binary
