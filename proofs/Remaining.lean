import Assembly
import TwoTail
import Neighbors
import CloseSmall

namespace Binary
open DoubleJump
variable {p g X Y : Nat} {b : Nat → Nat}

-- A failure in the adjacent case would have to avoid both pair shortcuts.
structure HighResidual (p : Nat) (b : Nat → Nat) : Prop where
  model : Adjacent.Model p (b 3) b
  high : p+3<2*b 3
  residue : p%3=0 ∨ p%3=1
  four : b 3+1≤b 4 ∧ b 4+3≤p
  cuts : ∀ i, 4≤i → i+b 3≤p+3 → i%3=1 → b (i-1)<b i ∧ b (i+1)≤b i+1
  step : b 5+2≤b 3 → b 3-1≤b (b 4+4-b 3)
  apart : ∀ k, p+5-b 3≤k → k≤p+2 → b k ≠ b (k+b 3-(p+2))
  apart2 : ∀ k, p+5-b 3≤k → k≤p+2 → ∀ d, d+5≤k →
    b (run (b k) d) ≠ b (run (b (k+b 3-(p+2))) d)

theorem highResidual (H : Close p b) (no : ¬Upper (p+3) b) : HighResidual p b := by
  obtain ⟨M,J,a,c,D⟩ := closeReduction H no
  have j := M.low
  refine ⟨M,J,?_,⟨a,c⟩,D,?_,?_,?_⟩
  · have R : p%3≠2 := fun e => no (modTwo H no (by omega) e)
    omega
  · intro low
    apply Nat.le_of_not_gt
    intro small
    exact no (smallStep M a low (by omega))
  · intro k l u eq
    exact no (pairMerge M l u eq)
  · intro k l u d h eq
    exact no (pairMerge2 M l u h eq)

-- The landing tests in the ZIP cannot fire under the model's existing lower bound.
theorem impossibleLand {j k : Nat} (M : Adjacent.Model p j b)
    (l : p+5-j≤k) (u : k≤p+2) : k-2<b k := by
  have := M.high
  have := M.lower k u (by omega)
  omega

theorem impossibleSecondLand {j k d e : Nat} (M : Adjacent.Model p j b)
    (_l : p+5-j≤k) (u : k≤p+2) (budget : d+e+5≤k) :
    e+2 < b (run (b k) d) := by
  have := M.high
  have := M.lower k u (by omega)
  have := M.bounds k u
  rw [Adjacent.fall (by omega)]
  have := M.lower (b k-d) (by omega) (by omega)
  omega

def SpacedResidual (p : Nat) (b : Nat → Nat) :=
  ∃ g e, 4≤g ∧ g%3=1 ∧ 2*g<p ∧ (e=1 ∨ e=2) ∧
    b 0=p+2 ∧ b 1=(if e=2 then p+2-g else p+2-2*g) ∧
    b 2=(if e=2 then p+2-2*g else p+2-g) ∧
    slot p b 3=2 ∧ b 3<p+2 ∧
    (∀ i≤p+2, phase i=2 → slot p b i=e-1) ∧
    (b (run (p+2) (p%3)) = p+2-e ∨ b (run (b 3) (p%3)) = p+2-e)

theorem DirectCase.residual (H : DirectCase p b X Y) : HighResidual p b ∨ SpacedResidual p b := by
  obtain ⟨g,r,u,x,y⟩ := H.threeTail
  have hp := H.size
  by_cases q : g=1
  · have P : X=p+1 := by omega
    have Q : Y=p := by omega
    rcases H.order with ⟨a,c⟩|⟨a,c⟩
    · exact False.elim (H.no (neighborsUpper ⟨hp,H.valid,H.sync,H.zero,by omega,by omega⟩))
    exact .inl (highResidual ⟨hp,H.valid,H.sync,H.zero,by omega,by omega⟩ H.no)
  right
  have hg : 4≤g := by omega
  have build (e : Nat) (he : e=1 ∨ e=2)
      (one : b 1=(if e=2 then p+2-g else p+2-2*g))
      (two : b 2=(if e=2 then p+2-2*g else p+2-g))
      (ph : ∀ i≤p+2, phase i=2 → slot p b i=e-1) : SpacedResidual p b := by
    refine ⟨g,e,hg,r,u,he,H.zero,one,two,H.three,H.smaller,ph,?_⟩
    by_cases n : b (run (p+2) (p%3))=p+2-e
    · exact .inl n
    right
    apply Classical.byContradiction
    intro m
    exact H.no (spaced hg r u e he (fun i hi => by have := H.valid i (by omega); omega)
      H.zero one two H.three ph n m)
  have sx := H.sx
  have sy := H.sy
  rcases H.order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply build 2 (by decide) x y
    intro i hi f
    have A : slot p b 1=0 := sx
    simpa [color,A] using H.phaseTwo i hi f
  apply build 1 (by decide) y x
  intro i hi f
  have A : slot p b 1=1 := sy
  have B := H.phaseTwo i hi f
  simp [color,A] at B
  have : slot p b i<3 := Nat.mod_lt _ (by decide)
  omega

theorem directResidual (hp : 12≤p) (h : Valid (p+3) b) (s : Sync (p+3) b)
    (no : ¬Upper (p+3) b) (top : ∃ x<3, b x=p+2) :
    HighResidual p b ∨ SpacedResidual p b := by
  obtain ⟨z,j,n,P⟩ := topRestriction (by omega) h s no top
  have := h 3 (by omega)
  rcases P with ⟨a,c⟩|⟨a,c⟩
  · exact DirectCase.residual (X:=b 1) (Y:=b 2)
      ⟨hp,h,s,no,z,.inl ⟨rfl,rfl⟩,a,c,j,by omega⟩
  exact DirectCase.residual (X:=b 2) (Y:=b 1)
    ⟨hp,h,s,no,z,.inr ⟨rfl,rfl⟩,c,a,j,by omega⟩
#print axioms directResidual
end Binary
