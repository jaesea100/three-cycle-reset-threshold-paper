import SeqTranslation
namespace Binary.Seq
open DoubleJump
variable {p m : Nat} {H b : Nat → Nat}

def middle (H b : Nat → Nat) (m i : Nat) := b (run (eval b (w H b m) i) (lastLen H m-1))

namespace Model
variable (M : Model p m H b)
include M

theorem data : 3≤lastLen H m ∧ lastLen H m%3=0 ∧ lastLen H m≤p := by
  have := M.sum
  exact ⟨M.lastLength.1,M.lastLength.2,by omega⟩

theorem middleOne : middle H b m 1=p+2 := by
  have := M.data
  have := M.sum
  unfold middle
  rw [M.wOne,Adjacent.fall (by omega),show p+2-(lastLen H m-1)=q H m by rw [M.last.1]; omega]
  exact M.defect.2

theorem middleOther {i : Nat} (l : i<3) (n : i≠1) :
    (middle H b m i≤H (m-1)+2 ∨ middle H b m i=p+2) ∧
    (phase (middle H b m i)+p+u H)%3=proj p b (w H b m) i := by
  have := M.many
  have := M.data
  have := M.sum
  have := M.wLow l n
  let x := run (eval b (w H b m) i) (lastLen H m-1)
  have L : x≤H (m-1)+2 := by unfold x; have := cap (eval b (w H b m) i) (lastLen H m-1); omega
  constructor
  · by_cases e : x=q H (m-1)
    · right
      change b x=_
      rw [e,M.advance (by omega),show m-1+1=m by omega,M.stop]
    exact .inl (M.gateAt (by omega) x L e)
  have G := M.affine M.trans (i:=x) (by omega) (by rw [M.last.1]; omega)
  have := M.shift
  change (phase (b x)+p+u H)%3=_
  rw [G]
  unfold x proj
  rw [rotate]; omega

theorem endWord (v : Word) (l : v.length≤4*p+1+u H)
    (F : ∀ x<p+3, (phase (eval b v x)+p)%3=2) : False := by
  have := M.size
  apply M.no
  rcases M.options with e|e
  · refine ⟨v ++ List.replicate p false,by simp; omega,2,?_⟩
    intro x hx
    have := closed M.valid v hx
    rw [app,descent,descend,if_neg (by omega)]
    exact F _ hx
  refine ⟨v ++ ([true] ++ List.replicate (p-2) false),by simp; omega,2,?_⟩
  intro x hx
  have X := F x hx
  have := closed M.valid v hx
  have N : eval b v x≠q H m := by intro E; rw [E,M.zPhase] at X; contradiction
  have G := M.affine M.trans (i:=eval b v x) (by omega) N
  have := M.shift
  have := M.valid (eval b v x) (by omega)
  have R : (phase (b (eval b v x))+p)%3=1 := by omega
  have U : b (eval b v x)≤p := by unfold phase at R; split at R <;> omega
  rw [app,app,descent]
  change run (b (eval b v x)) (p-2)=_
  rw [descend,if_neg (by omega)]; omega

theorem balanced {y : Nat} (lo : lastLen H m+1≤y+u H) (hi : y≤p)
    (res : (y+u H)%3=1)
    (small : ∀ i<3, i≠1 → middle H b m i≤p-y+2 ∨ middle H b m i=p+2)
    (safe : Avoid H b m (y+2)) : False := by
  have D := M.data
  have S := M.options
  have Y : phase (y+2)=(1+u H)%3 := by unfold phase; split <;> omega
  have F : proj p b (w H b m) (y+2)=2 := by
    have E := M.ordinary (x:=y+2) (by omega) (by omega) safe
    have : proj p b (w H b m) (y+2)<3 := Nat.mod_lt _ (by decide)
    omega
  let A := fun d => List.replicate d false
  let v := w H b m
  apply M.endWord (A p ++ (v ++ (A (lastLen H m-1) ++ ([true] ++ (A (p-y) ++ v)))))
  · simp [v,A,M.lenW]; omega
  intro x hx
  let i := run x p
  have L : i<3 := by unfold i; rw [descend]; split <;> omega
  simp only [A,app,descent]
  change proj p b (w H b m) (run (middle H b m i) (p-y))=2
  by_cases top : middle H b m i=p+2
  · rw [top,Adjacent.fall (by omega),show p+2-(p-y)=y+2 by omega]; exact F
  have n : i≠1 := by intro e; rw [e,M.middleOne] at top; contradiction
  have U := small i L n
  rw [descend,if_neg (by omega)]
  have R := (M.middleOther L n).2
  have K := M.values
  have c : i=0 ∨ i=2 := by omega
  have G : (phase (middle H b m i)+(p-y))%3=1 ∨
      (phase (middle H b m i)+(p-y))%3=(1+u H)%3 := by
    rcases c with e|e <;> rw [e] at R ⊢ <;> omega
  rcases G with e|e
  · rw [e,M.wCenter]
  rw [e]
  have J : proj p b (w H b m) ((1+u H)%3)<3 := Nat.mod_lt _ (by decide)
  rcases S with r|r
  · rw [show (1+u H)%3=2 by omega]; have : proj p b (w H b m) 2<3 := Nat.mod_lt _ (by decide); omega
  rw [show (1+u H)%3=0 by omega]; have : proj p b (w H b m) 0<3 := Nat.mod_lt _ (by decide); omega

theorem long : H 3+u H<lastLen H m+1 := by
  have D := M.data
  have R := M.options
  apply Nat.lt_of_not_ge
  intro small
  let y := lastLen H m+1-u H
  have L : y≤H 3 ∧ y≤lastLen H m ∧ (y+u H)%3=1 := by unfold y; omega
  apply M.balanced (y:=y) (by unfold y; omega) (by omega) L.2.2
  · intro i hi n
    have := M.sum
    have := (M.middleOther hi n).1
    omega
  apply M.avoidThird (by omega)
  unfold phase; split <;> omega
#print axioms long
end Model
end Binary.Seq
