import TreeRank
namespace ThreeCycle
variable {n L : Nat} {a b : Letter n}

namespace Cycle
variable (C : Cycle a)

/-- A short word that collapses the cycle after projection can be used
twice. At most two rotations align the surviving pair with the colliding pair. -/
theorem compress (cover : Covers C L) {w : Word} (bad : C.Bad b L w) :
    Within a b (3*L+2*w.length+2) := by
  let F := proj (a:=a) b L w
  let f := fun i => C.code (F i)
  have on (i) : C.On (F i) := cover _
  obtain ⟨r,u,v⟩ := Binary.table (f C.x) (f C.y) (f C.z) (C.duplicate cover bad)
  let G := fun i => F (power a r.val (F i))
  have P (s) (h : C.On s) :
      f s = Binary.pick (f C.x) (f C.y) (f C.z) (C.code s).val := by
    obtain ⟨x,y,z⟩ := C.codes
    rcases h with rfl|rfl|rfl <;> simp only [x,y,z] <;> rfl
  have Q (i) : C.code (G i) =
      Binary.pick (f C.x) (f C.y) (f C.z) (((f i).val+r.val)%3) := by
    change (f (power a r.val (F i))).val = _
    rw [P _ (C.stay (on i) r.val),C.rotate (on i)]
  have same (i) (hi : C.On i) : G i = G C.x := by
    apply C.decode (on _) (on _)
    apply Fin.ext
    change (C.code (G i)).val = (C.code (G C.x)).val
    rw [Q,Q]
    rcases hi with rfl|rfl|rfl
    · rfl
    · exact u.symm
    · exact v.symm
  let word := steps L ++ w ++ steps L ++ steps r.val ++ w ++ steps L
  have ok (s) : run a b word s = G C.x := by
    simp only [word,run_append,run_steps]
    exact same _ (cover s)
  exact ⟨word,fun i j => (ok i).trans (ok j).symm,by simp [word,steps]; omega⟩

/-- Three-cycle level bound, proved here without any external bound. -/
theorem levelBound (cover : Covers C L) (sync : Sync a b) :
    Within a b (2*n+3*L-2) := by
  obtain ⟨w,bad,short⟩ := C.shortest sync L
  have := C.dimension bad short
  obtain ⟨u,r,l⟩ := C.compress cover bad
  exact ⟨u,r,by omega⟩

theorem branching (hn : 6 ≤ n) (cover : Covers C (n-4)) (sync : Sync a b) :
    Within a b (5*n-14) := by
  have h := C.levelBound cover sync
  rwa [show 2*n+3*(n-4)-2=5*n-14 by omega] at h

#print axioms levelBound
#print axioms branching
end Cycle
end ThreeCycle
