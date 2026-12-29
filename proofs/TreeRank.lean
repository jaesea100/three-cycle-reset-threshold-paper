import TreeCore
open Parity
namespace ThreeCycle
variable {n : Nat} {a b : Letter n} {L : Nat}

/-- A uniform depth bound. -/
def Covers (C : Cycle a) (L : Nat) := ∀ i, C.On (power a L i)

namespace Cycle
variable (C : Cycle a)

def proj (b : Letter n) (L : Nat) (w : Word) (s : State n) :=
  power a L (run a b w s)

def test (b : Letter n) (w : Word) (r : Row) :=
  r (run a b w C.x).val ^^ r (run a b w C.y).val ^^ r (run a b w C.z).val

def readAt (s : State n) (i : Nat) : State n := if h : i<n then ⟨i,h⟩ else s

@[simp] theorem read_val (s x : State n) : readAt s x.val = x := by simp [readAt]

def mask (C : Cycle a) (L : Nat) (s : State n) : Row :=
  fun i => decide (power a L (readAt C.x i) ≠ s)

def Bad (b : Letter n) (L : Nat) (w : Word) :=
  ∃ s, C.On s ∧ C.test b w (C.mask L s) = true

theorem shortest (sync : Sync a b) (L : Nat) :
    ∃ w, C.Bad b L w ∧ ∀ u : Word, u.length < w.length → ¬ C.Bad b L u := by
  obtain ⟨w,r⟩ := sync
  have bad : C.Bad b L w := by
    have ex : ∃ s, C.On s ∧ power a L (run a b w C.x) ≠ s := by
      by_cases h : power a L (run a b w C.x) = C.x
      · exact ⟨C.y,.inr (.inl rfl),h.symm ▸ C.xy⟩
      exact ⟨C.x,.inl rfl,h⟩
    obtain ⟨s,on,ne⟩ := ex
    exact ⟨s,on,by simp [test,mask,r C.y C.x,r C.z C.x,ne]⟩
  clear r
  induction w using WellFounded.induction (measure (List.length (α:=Bool))).wf with
  | h w ih =>
    by_cases q : ∃ u : Word, u.length < w.length ∧ C.Bad b L u
    · obtain ⟨u,l,d⟩ := q
      exact ih u l d
    exact ⟨w,bad,fun u l d => q ⟨u,l,d⟩⟩

theorem dimension {w : Word} (bad : C.Bad b L w)
    (short : ∀ u : Word, u.length < w.length → ¬ C.Bad b L u) :
    w.length+2 ≤ n := by
  obtain ⟨s,os,fail⟩ := bad
  let pre := fun i => w.take (w.length-(i+1))
  let post := fun i => w.drop (w.length-(i+1))
  have X : C.On C.x := .inl rfl
  have Y : C.On C.y := .inr (.inl rfl)
  have ne : power a L C.x ≠ power a L C.y := fun e => C.xy (C.cancel X Y L e)
  let v : Nat → Row
    | 0 => C.mask L (power a L C.y)
    | 1 => C.mask L (power a L C.x)
    | i+2 => fun j => C.mask L s (run a b (post i) (readAt C.x j)).val
  let t : Nat → Row → Bool
    | 0 => fun r => r C.x.val
    | 1 => fun r => r C.y.val
    | i+2 => C.test b (pre i)
  have join (i j : Nat) : t (i+2) (v (j+2)) = C.test b (pre i ++ post j) (C.mask L s) := by
    simp [t,v,test,run_append]
  apply triangular _ _ v t
  · intro i x y
    match i with
    | 0 | 1 => rfl
    | i+2 =>
      simp only [t,test,plus]
      exact (show ∀ a b c d e f : Bool, ((a ^^ b) ^^ (c ^^ d) ^^ (e ^^ f)) = ((a ^^ c ^^ e) ^^ (b ^^ d ^^ f)) by decide) _ _ _ _ _ _
  · intro i x y e
    match i with
    | 0 => exact e _ C.x.isLt
    | 1 => exact e _ C.y.isLt
    | i+2 => simp only [t,test,e _ (run a b (pre i) C.x).isLt,
        e _ (run a b (pre i) C.y).isLt,e _ (run a b (pre i) C.z).isLt]
  · intro i hi
    match i with
    | 0 | 1 => simp [t,v,mask,ne,Ne.symm ne]
    | i+2 => rw [join]; simpa [pre,post] using fail
  · intro i hi j hj
    apply Bool.eq_false_iff.mpr
    intro e
    match i,j with
    | 0,_ => omega
    | 1,0 => simp [t,v,mask] at e
    | 1,_+1 => omega
    | i+2,0 => exact short (pre i) (by simp [pre]; omega) ⟨_,C.stay Y L,e⟩
    | i+2,1 => exact short (pre i) (by simp [pre]; omega) ⟨_,C.stay X L,e⟩
    | i+2,j+2 =>
      rw [join] at e
      exact short _ (by simp [pre,post]; omega) ⟨s,os,e⟩

theorem duplicate (cover : Covers C L) {w : Word} (bad : C.Bad b L w) :
    let F := fun i => C.code (proj (a:=a) b L w i)
    F C.x=F C.y ∨ F C.x=F C.z ∨ F C.y=F C.z := by
  obtain ⟨s,on,fail⟩ := bad
  simp only [test,mask,read_val] at fail
  dsimp [proj]
  have p (x) : C.code (power a L (run a b w x)) = C.code s ↔
      power a L (run a b w x) = s :=
    ⟨C.decode (cover _) on,congrArg C.code⟩
  simp only [ne_eq, ← p] at fail
  revert fail
  generalize C.code (power a L (run a b w C.x)) = i
  generalize C.code (power a L (run a b w C.y)) = j
  generalize C.code (power a L (run a b w C.z)) = k
  generalize C.code s = d
  exact (by decide : ∀ i j k d : Fin 3,
    (decide (i ≠ d) ^^ decide (j ≠ d) ^^ decide (k ≠ d)) = true →
      i=j ∨ i=k ∨ j=k) i j k d
end Cycle
end ThreeCycle
