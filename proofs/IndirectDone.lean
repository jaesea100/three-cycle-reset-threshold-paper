import SeqConflict
namespace Binary

theorem indirectDone {p : Nat} {b : Nat → Nat} (hp : 3≤p)
    (v : Valid (p+3) b) (s : Sync (p+3) b) (miss : ∀ i<3, b i≠p+2) :
    Upper (p+3) b := by
  apply Classical.byContradiction
  intro no
  obtain ⟨m,H,M⟩ := sequenceOf hp v s no miss
  obtain ⟨r,hr,a,c⟩ := M.region
  exact M.conflict hr a c

theorem sharp_of_direct (n : Nat) (hn : 6≤n)
    (high : ∀ p b, DirectResidual p b → Upper (p+3) b) :
    (∀ k, Universal n k → 5*n-13≤k) ∧ Universal n (5*n-13) :=
  sharp_of_two n hn high (fun _ hp _ M => indirectDone hp M.valid M.sync M.miss)

#print axioms indirectDone
#print axioms sharp_of_direct
end Binary
