import SeqTrack
namespace Binary.Seq
open DoubleJump
variable {p m : Nat} {H b : Nat → Nat}
abbrev lastLen (H : Nat → Nat) (m : Nat) := len H (m-1)
abbrev u (H : Nat → Nat) := H 1%3

namespace Model
variable (M : Model p m H b)
include M

theorem trans : IsSign b 1 := M.sign.resolve_right M.reflect

theorem alternate {i : Nat} (l : i<m) (r : i%2=0) : len H i%3=u H := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 => unfold len; rw [M.start,Nat.sub_zero]
    | 1 => omega
    | k+2 =>
      rw [M.recurrence M.trans l,Nat.one_mul]
      exact ih k (by omega) (by omega) (by omega)

theorem options : u H=1 ∨ u H=2 := by
  have := M.many
  have := M.even
  have N := M.finalNonzero
  rw [M.alternate (by omega) (by omega)] at N
  unfold u at *; omega

theorem sum : p=H (m-1)+lastLen H m := by
  have := M.many
  have := M.last.2.1
  unfold lastLen len
  rw [show m-1+1=m by omega,M.stop]; omega

theorem shift : (phase (b 0)+u H)%3=1 := by
  have F := M.trans.2 1 (by decide)
  rw [M.one] at F
  have := M.many
  have := M.start
  have := M.lt (i:=0) (j:=1) (by omega) (by omega)
  unfold phase at F ⊢
  unfold u
  rw [if_neg (by omega)] at F
  omega

theorem zPhase : (phase (q H m)+p)%3=1 := by
  have := M.sum
  have R := M.lastLength.2
  unfold lastLen at *
  rw [M.last.1]
  unfold phase; split <;> omega

theorem ordinary {x : Nat} (l : x≤p+2) (n : phase x≠1) (a : Avoid H b m x) :
    (proj p b (w H b m) x + u H)%3=(phase x+1)%3 := by
  have P := M.projection M.trans l n a
  rw [M.trans.2 _ (phlt _)] at P
  have := M.shift
  have := M.zPhase
  omega

theorem values : (proj p b (w H b m) 0+u H)%3=1 ∧ (proj p b (w H b m) 2+u H)%3=0 :=
  ⟨M.ordinary (x:=0) (by omega) (by decide) (M.early (by decide)),
   M.ordinary (x:=2) (by omega) (by decide) (M.early (by decide))⟩

theorem penultimate {i : Nat} (a : m-2≤i) (l : i<m) :
    (phase (q H i)+p)%3=(1+u H)%3 := by
  have := M.many
  have := M.even
  have S := M.sum
  have T := M.lastLength.2
  unfold lastLen at S
  have A := M.alternate (i:=m-2) (by omega) (by omega)
  have B := M.evenZero (m-3) (by omega) (by omega)
  unfold len at A B
  rw [show m-2+1=m-1 by omega] at A
  rw [show m-3+1=m-2 by omega] at B
  have := M.lt (i:=m-3) (j:=m-2) (by omega) (by omega)
  have := M.lt (i:=m-2) (j:=m-1) (by omega) (by omega)
  have E : q H i=H (i-1)+3 := by
    have F := q.eq_2 H (i-1)
    rwa [show (i-1).succ=i by omega] at F
  rw [E]
  have : i-1=m-2 ∨ i-1=m-3 := by omega
  rcases this with e|e <;> rw [e] <;> unfold phase <;> split <;> omega

theorem deadline {x : Nat} (hx : x≤p+2) (f : phase x=(1+u H)%3)
    (a : ∀ i≤m-3, eval b (path H b i) x≠q H m) : Avoid H b m x := by
  intro i l
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : i≤m-3
    · exact a _ e
    have G := M.phaseAlong M.trans hx (i:=i) (by omega) (fun j lj => ih j lj (by omega))
    intro E
    rw [E,ite_self] at G
    have := M.penultimate (i:=i) (by omega) l
    have := M.zPhase
    have := M.options
    omega

theorem avoidThird {x : Nat} (hx : x≤H 3+2) (f : phase x=(1+u H)%3) : Avoid H b m x := by
  have := M.many
  have := M.even
  have := M.ub (i:=3) (by omega)
  have K := M.evenZero 1 (by omega) (by decide)
  change (H 2-H 1)%3=0 at K
  have := M.lt (i:=1) (j:=2) (by omega) (by omega)
  have N : x≠q H 3 := by
    intro e
    have := M.options
    rw [e,q] at f
    change phase (H 2+3)=_ at f
    unfold phase at f; unfold u at *; split at f <;> omega
  have U := M.gateAt (i:=3) (by omega) x hx N
  apply M.deadline (by omega) f
  intro i hi
  have R : eval b (path H b i) x≤H (i+2)+2 ∨ (i=0 ∧ x≤H 3+2) := by
    induction i with
    | zero => exact .inr ⟨rfl,hx⟩
    | succ i ih =>
      left
      rw [path,app,jumpEval]
      have := cap (b (eval b (path H b i) x)) (len H i-1)
      rcases ih (by omega) with G|⟨e,_⟩
      · have := (M.peak (i+2) (by omega)).2.2 _ G
        rw [show i.succ+2=i+2+1 by rfl]; omega
      subst i
      change run (b x) _≤H 3+2
      have := cap (b x) (len H 0-1); omega
  have := M.last.1
  have := M.le (i:=i+2) (j:=m-1) (by omega) (by omega)
  have := M.le (i:=3) (j:=m-1) (by omega) (by omega)
  rcases R with e|⟨e,_⟩
  · omega
  subst i; change x≠_; omega
#print axioms avoidThird
end Model
end Binary.Seq
