import Unequal
namespace Binary
open DoubleJump
variable {p h : Nat} {b : Nat → Nat}

theorem twoPeak (hp : 3≤p) (v : Valid (p+3) b) (s : Sync (p+3) b)
    (no : ¬Upper (p+3) b) (P : Peak b 0 h) (u : h<p) (T : b 3=p+2) :
    (∀ y≤h+2, y≠3 → b y≤h+2) ∧
    ¬Law b (h+3) ∧ (∀ i≤p+2, i≠h+3 → Law b i) ∧ (3≤b 1 → b (h+3)=p+2) := by
  have miss (i : Nat) (hi : i<3) : b i≠p+2 := by have := P.2.2 i (by omega); omega
  have C : Covered b 0 := by intro z a c; omega
  have D := extend v s no (by omega) C P
  obtain ⟨L,O,_⟩ := gate v s no C P u
  have pos := P.1
  have G : Peak b h p := ⟨u,⟨3,by omega,T⟩,fun y hy => by have := v y (by omega); omega⟩
  have R := exceptLast v s no D u ⟨3,by omega,L,O⟩ G
  obtain ⟨t,_,l,_,_,_,N,_,K⟩ := (indirectResidual hp v s no miss).defect
  have E : t=h := by
    apply Classical.byContradiction
    intro e
    exact N (R _ (by omega) (by omega))
  subst t
  exact ⟨O,N,R,K⟩

theorem twoFromOne (hp : 3≤p) (v : Valid (p+3) b) (s : Sync (p+3) b)
    (miss : ∀ i<3, b i≠p+2) (T : b 3=p+2) (one : 3≤b 1) : Upper (p+3) b := by
  apply Classical.byContradiction
  intro no
  obtain ⟨m,pos,u,_,i,hi,H,O⟩ := indirect v s no hp miss
  have E : i=1 := by
    apply Classical.byContradiction
    intro e
    have := O 1 (by decide) (Ne.symm e); omega
  subst i
  have A := O 0 (by decide) (by decide)
  have B := O 2 (by decide) (by decide)
  have P : Peak b 0 m := by
    refine ⟨pos,⟨1,by omega,H⟩,?_⟩
    intro j hj
    have : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases this with rfl|rfl|rfl <;> omega
  obtain ⟨bound,N,R,K⟩ := twoPeak hp v s no P u T
  have J := K one
  have L := R 3 (by omega) (by omega)
  unfold Law at L N
  rw [show phase 3=1 by decide,T,H] at L
  rw [J] at N
  have ne : m%3≠0 := by
    intro r
    rw [show phase (m+3)=1 by unfold phase; split <;> omega,H,L] at N
    contradiction
  have q : (p-m)%3=0 := by unfold phase at L; (repeat' split at L) <;> omega
  have M : Two.Model p m (p-m) b := ⟨hp,by omega,pos,by omega,q,v,H,T,J,R,bound⟩
  have base : Perm3 (fun a => phase (b a)) :=
    good (w:=[true]) (fun a => no (shortUpper v _ a (by simp; omega)))
  have a : phase (b 0)≠phase (b 1) := fun e => nomatch base.2 0 (by decide) 1 (by decide) e
  have c : phase (b 2)≠phase (b 1) := fun e => by have := base.2 2 (by decide) 1 (by decide) e; omega
  have d : phase (b 0)≠phase (b 2) := fun e => by have := base.2 0 (by decide) 2 (by decide) e; omega
  rw [H,show phase (b 0)=b 0 from if_pos A] at a
  rw [H,show phase (b 2)=b 2 from if_pos B] at c
  rw [show phase (b 0)=b 0 from if_pos A,show phase (b 2)=b 2 from if_pos B] at d
  have f : phase (m+2)=(5-m%3)%3 := by unfold phase; split <;> omega
  by_cases r : m%3=1
  · by_cases z : b 0=2
    · exact no (Two.reflectA M r z (by omega))
    exact no (Two.translation M r (.inl rfl) (by simp; omega) (by simp; omega))
  have r' : m%3=2 := by omega
  by_cases z : b 0=1
  · exact no (Two.reflectB M r' z (by omega))
  exact no (Two.translation M r' (.inr rfl) (by simp; omega) (by simp; omega))

theorem twoUnequal (hp : 3≤p) (v : Valid (p+3) b) (s : Sync (p+3) b)
    (miss : ∀ i<3, b i≠p+2) (T : b 3=p+2)
    (unequal : ∀ i<3, 2*b i≠p+4) : Upper (p+3) b := by
  by_cases one : 3≤b 1
  · exact twoFromOne hp v s miss T one
  apply Classical.byContradiction
  intro no
  rcases indirectShape hp v s no miss with E|⟨d,_,_,_,_,_,Q,i,hi,_,I,_⟩
  · omega
  have := unequal i hi; omega
#print axioms twoFromOne
#print axioms twoUnequal
end Binary
