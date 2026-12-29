import Gaps
import DoubleSupport
import OneTail
namespace Binary
open DoubleJump DoubleSupport
variable {p X Y g : Nat} {b : Nat → Nat}

theorem DirectCase.atGap (H : DirectCase p b X Y) (extra : 3≤X ∨ 3≤Y)
    (G : g=p+2-X) : color p b (g+3)=0 := by
  have D := (H.firstBand extra G).2
  unfold delta at D
  omega

theorem DirectCase.twoTail (H : DirectCase p b X Y) (extra : 3≤X ∨ 3≤Y)
    (G : g=p+2-X) (cut : p≤2*g) : False := by
  have hp := H.size
  have h := H.valid
  have s := H.sync
  have no := H.no
  have b0 := H.zero
  have sx := H.sx
  have sy := H.sy
  have hf := H.three
  have small := H.smaller
  have ⟨a,_,r⟩ := H.lead extra
  have U := H.spacing extra G
  have E := H.atGap extra G
  have hg : 4≤g := by omega
  have hr : g%3=1 := by omega
  have hl : g<p := by omega
  have two (i : Nat) (hi : i≤p+2) (f : phase i=2) := H.phaseTwo i hi f
  have ordinary (i : Nat) (hi : i≤p+2) (n : i≠3) (m : i≠g+3) :
      color p b i=(2+phase i)%3 := by
    have := H.doubleBand extra G cut i hi n m
    unfold delta at this
    omega
  have B := H.base
  rcases H.order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have b1 : b 1=p+2-g := by omega
    have b2 : b 2≤2 := by omega
    have A : slot p b 1=0 := sx
    have colorEq (i : Nat) : color p b i=slot p b i := by simp [color,A]
    rw [colorEq] at E
    have support := double201Support h s no g hg hr hl cut b0 b1 b2 sy hf E
    have jlt : b 3<p := by
      unfold slot phase at hf
      split at hf <;> omega
    apply no
    apply transfer
    refine ⟨_,_,translation p g (b 3) (b 2) b hg hr hl cut jlt hf support b2 ?_
      b0 b1 rfl rfl ?_ ?_ ?_⟩
    · rwa [show phase (b 2)=b 2 from if_pos b2] at sy
    · intro i hi; have := h i (by omega); omega
    · intro i hi f
      exact (colorEq i).symm.trans (two i hi f)
    · intro i hi f
      have n : i≠3 := by intro q; rw [q] at f; contradiction
      have q := ordinary i (by omega) n (by omega)
      rw [colorEq,f] at q
      exact q
  · have b1 : b 1≤2 := by omega
    have b2 : b 2=p+2-g := by omega
    have A : slot p b 1=1 := sy
    have D (i : Nat) : color p b i=(4+2*slot p b i)%3 := by simp [color,A]
    have S (i : Nat) : slot p b i<3 := Nat.mod_lt _ (by decide)
    rw [D] at E
    have hu : slot p b (g+3)=1 := by have := S (g+3); omega
    obtain ⟨eq,q,v,j⟩ := double210Support h s no g hg hr hl cut b0 b1 b2 small sy hf hu
    have T := ordinary (p+2) (by omega) (by omega) (by omega)
    have R := ordinary (g+2) (by omega) (by omega) (by omega)
    have t : phase (p+2)=0 := by unfold phase; split <;> omega
    have u : phase (g+2)=1 := by unfold phase; split <;> omega
    rw [D,t] at T
    rw [D,u] at R
    have hT : slot p b (p+2)=2 := by have := S (p+2); omega
    have hU : slot p b (g+2)=1 := by have := S (g+2); omega
    have ub := double210Ub h s no g hg hr eq b0 v q hT hU
    apply no
    rw [eq]
    apply transfer
    rw [eq] at b0
    unfold slot at hf
    rw [eq] at hf
    exact ⟨_,_,reflection g (b 3) b hg hr j hf b0 v q rfl ub⟩

theorem DirectCase.threeTail (H : DirectCase p b X Y) :
    ∃ g, g%3=1 ∧ 2*g<p ∧ X=p+2-g ∧ Y=p+2-2*g := by
  have hp := H.size
  have extra : 3≤X ∨ 3≤Y := by
    apply Classical.byContradiction
    intro e
    apply H.no
    apply singleUpper hp H.valid H.sync ⟨0,by decide,H.zero⟩ <;> rcases H.order with h|h <;> omega
  obtain ⟨a,_,r⟩ := H.lead extra
  rcases H.spacing extra rfl with h|h
  · exact False.elim (H.twoTail extra rfl h.1)
  exact ⟨_,r,h.1,by omega,h.2⟩
#print axioms DirectCase.threeTail
end Binary
