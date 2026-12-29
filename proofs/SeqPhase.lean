import Sequence
namespace Binary.Seq
open DoubleJump
variable {p m : Nat} {H b : Nat → Nat}

def IsSign (b : Nat → Nat) (e : Nat) :=
  (e=1 ∨ e=2) ∧ ∀ i<3, phase (b i)=(phase (b 0)+e*i)%3

namespace Model
variable (M : Model p m H b)
include M

theorem perm : Perm3 (fun i => phase (b i)) :=
  good (w:=[true]) (fun e => M.no (shortUpper M.valid _ e (by simp; have := M.size; omega)))

theorem sign : IsSign b 1 ∨ IsSign b 2 := by
  have a := phlt (b 0)
  have c := phlt (b 1)
  have d := phlt (b 2)
  have i : phase (b 0)≠phase (b 1) := fun e => by have := M.perm.2 0 (by decide) 1 (by decide) e; omega
  have j : phase (b 0)≠phase (b 2) := fun e => by have := M.perm.2 0 (by decide) 2 (by decide) e; omega
  have k : phase (b 1)≠phase (b 2) := fun e => by have := M.perm.2 1 (by decide) 2 (by decide) e; omega
  by_cases e : phase (b 1)=(phase (b 0)+1)%3
  · left; refine ⟨by decide,?_⟩
    intro x hx
    have : x=0 ∨ x=1 ∨ x=2 := by omega
    rcases this with rfl|rfl|rfl <;> omega
  right; refine ⟨by decide,?_⟩
  intro x hx
  have : x=0 ∨ x=1 ∨ x=2 := by omega
  rcases this with rfl|rfl|rfl <;> omega

theorem affine {e i : Nat} (S : IsSign b e) (hi : i≤p+2) (ne : i≠q H m) :
    phase (b i)=(phase (b 0)+e*phase i)%3 := by
  rw [M.law _ hi ne,S.2 _ (phlt i)]

theorem qlt {i : Nat} (u : i<m) : q H i<q H m := by
  have := M.le (i:=i) (j:=m-1) (by omega) (by omega)
  have := M.last.1
  have := M.qBound (i:=i) (by omega); omega

theorem peakPhase {e i : Nat} (S : IsSign b e) (u : i<m) :
    (4+2*(H (i+1)+2))%3=(phase (b 0)+e*phase (q H i))%3 := by
  have := M.ub u
  have A := M.qBound (i:=i) (by omega)
  have E := M.affine S (i:=q H i) (by omega) (Nat.ne_of_lt (M.qlt u))
  rw [M.advance u] at E
  have := (M.peak i u).1
  rwa [show phase (H (i+1)+2)=(4+2*(H (i+1)+2))%3 from if_neg (by omega)] at E

theorem recurrence {e i : Nat} (S : IsSign b e) (u : i+2<m) :
    len H (i+2)%3=(e*len H i)%3 := by
  have A := M.peakPhase S (i:=i+1) (by omega)
  have B := M.peakPhase S (i:=i+2) u
  rw [q] at A B
  have := (M.peak i (by omega)).1
  have := (M.peak (i+2) u).1
  unfold len
  rw [show phase (H i+3)=(4+2*(H i+3))%3 from if_neg (by omega)] at A
  rw [show phase (H (i+1)+3)=(4+2*(H (i+1)+3))%3 from if_neg (by omega)] at B
  rw [show i+1+1=i+2 by rfl] at A
  rcases S.1 with rfl|rfl <;> omega

theorem evenZero (i : Nat) (l : i<m) (r : i%2=1) : len H i%3=0 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨e,S⟩ : ∃ e, IsSign b e := M.sign.elim (fun a => ⟨_,a⟩) (fun a => ⟨_,a⟩)
    match i with
    | 0 => omega
    | 1 =>
      have A := M.peakPhase S (i:=0) (by omega)
      have B := M.peakPhase S (i:=1) l
      have := (M.peak 1 l).1
      rw [show q H 1=3 by rw [q,M.start],show phase 3=1 by decide] at B
      rw [show phase (q H 0)=1 by rw [q]; decide] at A
      change (4+2*(H 1+2))%3=_ at A
      unfold len; omega
    | k+2 =>
      have := ih k (by omega) (by omega) (by omega)
      rw [M.recurrence S l]
      rcases S.1 with rfl|rfl <;> omega

theorem finalNonzero : len H (m-2)%3≠0 := by
  have := M.many
  have A := M.advance (i:=m-1) (by omega)
  rw [show m-1+1=m by omega,M.stop] at A
  have L := M.law (q H (m-1)) (by have := M.qlt (i:=m-1) (by omega); have := M.last; omega)
    (Nat.ne_of_lt (M.qlt (by omega)))
  intro e
  apply M.defect.1
  unfold Law at L ⊢
  rw [M.defect.2,← A,L]
  have G : q H (m-1)=H (m-2)+3 := by
    have E := q.eq_2 H (m-2)
    rwa [show (m-2).succ=m-1 by omega] at E
  have D : phase (q H (m-1))=phase (q H m) := by
    rw [G,M.last.1]
    unfold len at e
    rw [show m-2+1=m-1 by omega] at e
    have := M.lt (i:=m-2) (j:=m-1) (by omega) (by omega)
    unfold phase; (repeat' split) <;> omega
  rw [D]

theorem even : m%2=0 := by
  have := M.many
  by_cases e : m%2=0
  · exact e
  exact False.elim (M.finalNonzero (M.evenZero _ (by omega) (by omega)))

theorem lastLength : 3≤len H (m-1) ∧ len H (m-1)%3=0 := by
  have := M.even
  have := M.many
  have := M.evenZero (m-1) (by omega) (by omega)
  unfold len at *
  have := (M.peak (m-1) (by omega)).1
  omega
#print axioms even
end Model
end Binary.Seq
