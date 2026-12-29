import Unrestricted
import Branching
import StandardTree

namespace ThreeCycle
variable {n : Nat} {a b : Letter n}

def Exact (a b : Letter n) (k : Nat) :=
  (∃ w, Reset a b w ∧ w.length=k) ∧ ∀ u, Reset a b u → k ≤ u.length

theorem Coordinates.upper (D : Coordinates a) (hn : 6 ≤ n) (sync : Sync a b) :
    Within a b (5*n-13) := by
  obtain ⟨u,r⟩ := sync
  have s : Binary.Sync n (D.pull b) := ⟨u,(D.pull_iff hn b u).mp r⟩
  obtain ⟨w,l,h⟩ := (Binary.sharpUnrestricted n hn).2 _ (D.valid b) s
  exact ⟨w,(D.pull_iff hn b w).mpr h,l⟩

/-- Every relabeling of the full tail admits an attaining second letter. -/
theorem Coordinates.attain (D : Coordinates a) (hn : 6 ≤ n) :
    ∃ b, Exact a b (5*n-13) := by
  have valid := (Binary.exactMaximum n hn).2.1
  obtain ⟨⟨w,len,h⟩,low⟩ := Audit.sharp n hn
  refine ⟨D.push (Audit.b n), ⟨w,(D.push_iff hn valid w).mpr ⟨2,h⟩,len⟩,?_⟩
  intro u r
  obtain ⟨t,q⟩ := (D.push_iff hn valid u).mp r
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨i,hi,j,hj,ne⟩ := low u lt
  exact ne ((q i hi).trans (q j hj).symm)

/-- The full bound for an arbitrary first letter with a single 3-cycle. -/
theorem upper (hn : 6 ≤ n) (one : OneCluster a) (sync : Sync a b) :
    Within a b (5*n-13) := by
  obtain ⟨C,reach⟩ := one
  by_cases cover : Covers C (n-4)
  · obtain ⟨w,r,l⟩ := C.branching hn cover sync
    exact ⟨w,r,by omega⟩
  obtain ⟨D⟩ := C.coordinates hn reach cover
  exact D.upper hn sync

/-- Either binary letter can be the distinguished one. -/
theorem eitherLetter (hn : 6 ≤ n) (one : OneCluster a ∨ OneCluster b)
    (sync : Sync a b) : Within a b (5*n-13) := by
  rcases one with left|right
  · exact upper hn left sync
  obtain ⟨u,h⟩ := sync
  exact flipWithin (upper hn right ⟨_,flipReset h⟩)

/-- Characterization for a fixed distinguished letter. Full level means
some state first reaches this cycle at exactly n−3 steps. -/
theorem extremal_iff (hn : 6 ≤ n) (C : Cycle a)
    (reach : ∀ s, ∃ k, C.On (power a k s)) :
    (∃ b, Exact a b (5*n-13)) ↔ ∃ s, C.FirstHit s (n-3) := by
  constructor
  · rintro ⟨b,⟨w,r,_⟩,low⟩
    apply C.fullPath hn reach
    intro cover
    obtain ⟨u,h,l⟩ := C.branching hn cover (b:=b) ⟨w,r⟩
    have := low u h
    omega
  · rintro ⟨s,h⟩
    have deep : ¬ Covers C (n-4) := fun cover => h.2 _ (by omega : n-4<n-3) (cover s)
    obtain ⟨D⟩ := C.coordinates hn reach deep
    exact D.attain hn

/-- The maximum over the entire class, including arbitrary incoming trees. -/
theorem maximum (n : Nat) (hn : 6 ≤ n) :
    (∀ a b : Fin n → Fin n, (OneCluster a ∨ OneCluster b) →
      (∃ u, Reset a b u) → ∃ w, Reset a b w ∧ w.length ≤ 5*n-13) ∧
    (∃ a b : Fin n → Fin n, OneCluster a ∧ Exact a b (5*n-13)) := by
  obtain ⟨g,h⟩ := (standardCoordinates hn).attain hn
  exact ⟨fun _ _ one sync => eitherLetter hn one sync,standard hn,g,standardCluster hn,h⟩

theorem threshold (n k : Nat) (hn : 6 ≤ n) :
    (∀ a b : Fin n → Fin n, (OneCluster a ∨ OneCluster b) → Sync a b → Within a b k)
      ↔ 5*n-13 ≤ k := by
  constructor
  · intro H
    obtain ⟨a,b,one,⟨w,r,_⟩,low⟩ := (maximum n hn).2
    obtain ⟨u,h,l⟩ := H a b (.inl one) ⟨w,r⟩
    exact Nat.le_trans (low u h) l
  · intro l a b one sync
    obtain ⟨w,r,h⟩ := eitherLetter hn one sync
    exact ⟨w,r,Nat.le_trans h l⟩

#check maximum
#check extremal_iff
#check threshold
#print axioms upper
#print axioms eitherLetter
#print axioms extremal_iff
#print axioms maximum
#print axioms threshold
end ThreeCycle
