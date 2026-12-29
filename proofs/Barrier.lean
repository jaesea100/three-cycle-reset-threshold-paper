import Direct
namespace Binary
open Parity DoubleJump
variable {p m : Nat} {b : Nat → Nat}

def Hits (b : Nat → Nat) (u : Word) (x : Nat) := ∃ i < 3, eval b u i=x

theorem hitTest (u : Word) (g : ¬Bad b u) (x : Nat) :
    test b u (fun y => decide (y=x)) = true ↔ Hits b u x := by
  have I (i j : Nat) (hi : i<3) (hj : j<3) (e : eval b u i=eval b u j) : i=j :=
    (good g).2 i hi j hj (by unfold image; rw [e])
  have A := I 0 1 (by decide) (by decide)
  have B := I 0 2 (by decide) (by decide)
  have C := I 1 2 (by decide) (by decide)
  unfold test
  constructor
  · intro e
    by_cases a : eval b u 0=x
    · exact ⟨0,by decide,a⟩
    by_cases c : eval b u 1=x
    · exact ⟨1,by decide,c⟩
    exact ⟨2,by decide,by simpa [a,c] using e⟩
  rintro ⟨i,hi,rfl⟩
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  have a : eval b u 1≠eval b u 0 := by omega
  have c : eval b u 2≠eval b u 0 := by omega
  have d : eval b u 2≠eval b u 1 := by omega
  rcases this with rfl|rfl|rfl <;> simp [a,c,d,Ne.symm a,Ne.symm c,Ne.symm d]

-- No m+1 successively new tail states can be exposed by triples of depth at most m.
theorem barrier (h : Valid (p+3) b) (s : Sync (p+3) b) (no : ¬Upper (p+3) b)
    (hm : m≤p) (U : Nat → Word) (Z : Nat → Nat)
    (len : ∀ i ≤ m, (U i).length ≤ m)
    (tail : ∀ i ≤ m, 3≤Z i)
    (hit : ∀ i ≤ m, Hits b (U i) (Z i))
    (fresh : ∀ i ≤ m, ∀ j < i, ¬Hits b (U j) (Z i)) : False := by
  obtain ⟨w,⟨d,hd,fail⟩,short⟩ := shortest s
  have k : w.length=p+1 := by
    have bad : Bad b w := ⟨d,hd,fail⟩
    have := dimension h w bad short
    have lo : ¬w.length≤p := fun e => no (shortUpper h w bad e)
    omega
  let r := p-m
  have R : r+m=p := by unfold r; omega
  let pre := fun i => if i<r then w.take (p-i) else if i≤p then U (p-i) else []
  let post := fun i => w.drop (p-i)
  let v : Nat → Row
    | 0 => mask 1
    | 1 => mask 0
    | i+2 => if i<r then fun x => mask d (eval b (post i) x)
      else fun x => decide (x=(if i≤p then Z (p-i) else 0))
  let t : Nat → Row → Bool
    | 0 => fun z => z 0
    | 1 => fun z => z 1
    | i+2 => test b (pre i)
  have size (i : Nat) (_hi : i≤p+1) : (pre i).length ≤ p-i ∨ (r≤i ∧ (pre i).length ≤ m) := by
    unfold pre
    split
    · left; simp; omega
    right; refine ⟨by omega,?_⟩; split
    · exact len _ (by omega)
    simp
  have preGood (i : Nat) (hi : i≤p+1) : ¬Bad b (pre i) := by
    have := size i hi
    apply short; omega
  have join (i j : Nat) (hj : j<r) :
      t (i+2) (v (j+2)) = test b (pre i ++ post j) (mask d) := by
    simp [t,v,hj,test,app]
  suffices p+4 ≤ p+3 by omega
  apply triangular _ _ v t
  · intro i x y
    match i with
    | 0 | 1 => rfl
    | i+2 =>
      simp only [t,test,plus]
      exact (show ∀ a b c d e f : Bool, ((a ^^ b) ^^ (c ^^ d) ^^ (e ^^ f)) = ((a ^^ c ^^ e) ^^ (b ^^ d ^^ f)) by decide) _ _ _ _ _ _
  · intro i x y e
    match i with
    | 0 => exact e 0 (by omega)
    | 1 => exact e 1 (by omega)
    | i+2 =>
      simp only [t,test,e _ (closed h (pre i) (x:=0) (by omega)),
        e _ (closed h (pre i) (x:=1) (by omega)),e _ (closed h (pre i) (x:=2) (by omega))]
  · intro i hi
    match i with
    | 0 | 1 => rfl
    | i+2 =>
      by_cases e : i<r
      · rw [join _ _ e]
        simpa [pre,e,post] using fail
      simp only [t,v,if_neg e]
      by_cases a : i≤p
      · rw [if_pos a,hitTest _ (preGood i (by omega))]
        simpa [pre,e,a] using hit (p-i) (by omega)
      simp [pre,e,a,test,eval]
  · intro i hi j hj
    apply Bool.eq_false_iff.mpr
    intro e
    match i,j with
    | 0,_ => omega
    | 1,0 => contradiction
    | 1,_+1 => omega
    | i+2,0 => exact short (pre i) (by have := size i (by omega); omega) ⟨1,by omega,e⟩
    | i+2,1 => exact short (pre i) (by have := size i (by omega); omega) ⟨0,by omega,e⟩
    | i+2,j+2 =>
      by_cases E : j<r
      · rw [join _ _ E] at e
        have := size i (by omega)
        exact short _ (by simp [post]; omega) ⟨d,hd,e⟩
      have J : j≤p := by omega
      simp only [t,v,if_neg E,if_pos J] at e
      have H := (hitTest _ (preGood i (by omega)) _).mp e
      have I : ¬i<r := by omega
      by_cases a : i≤p
      · simp only [pre,if_neg I,if_pos a] at H
        exact fresh (p-j) (by omega) (p-i) (by omega) H
      simp only [pre,if_neg I,if_neg a] at H
      obtain ⟨x,hx,eq⟩ := H
      change x=Z (p-j) at eq
      have := tail (p-j) (by omega)
      omega
#print axioms barrier
end Binary
