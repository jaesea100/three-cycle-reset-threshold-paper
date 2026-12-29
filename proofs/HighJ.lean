import Half
import BinaryCore
open DoubleJump
namespace Adjacent
set_option maxHeartbeats 1600000
variable {p j : Nat} {b : Nat → Nat}

-- After [p, p-1, p+1, p-1] and the trailing b, only {p+2, j} survive.
theorem pair (H : Model p j b) (d : Nat) (w : List Nat) (t : Nat)
    (budget : cost (p::(p-1)::(p+1)::(p-1)::d::w) ≤ 5*p+2)
    (ok : ∀ x, x = p+2 ∨ x = j → act b (d::w) x = t) : Goal p b := by
  have hp := H.size
  have hj := H.low
  have ht := H.high
  have hr := jr H
  apply first H (p+1) ((p-1)::d::w) t budget
  intro i hi
  have e : run i (p+1) = 0 ∨ run i (p+1) = 1 := by
    rcases hi with hi | hi | hi <;>
      (rw [hi, land (by omega) (by omega)]; omega)
  have a : run (p+2) (p-1) = 3 := by rw [fall (by omega)]; omega
  have c : run p (p-1) = 0 := by rw [land (by omega) (by omega)]; omega
  rw [act, act]
  apply ok
  rcases e with e | e <;> simp [e, H.zero, H.one, H.three, a, c]

-- Generalization of Cuts.gapMerge (the P k merge step) to arbitrary Model p j b.
theorem pairMerge (H : Model p j b) {k : Nat} (l : p+5-j ≤ k) (u : k ≤ p+2)
    (eq : b k = b (k+j-(p+2))) : Goal p b := by
  have hp := H.size
  have ht := H.high
  apply pair H (p+2-k) [0] (b k) (by simp [cost]; omega)
  intro x hx
  have a : run (p+2) (p+2-k) = k := by rw [fall (by omega)]; omega
  have c : run j (p+2-k) = k+j-(p+2) := by rw [fall (by omega)]; omega
  rcases hx with rfl | rfl <;> simp only [act, a, c, eq, run]

-- General small-image discharge for the residual high-j branch:
-- [p, p-3, j-4, b t - 1, p] resets whenever j+1 ≤ b 4, b 5 + 2 ≤ j, and b t + 2 ≤ j,
-- where t = b 4 + 4 - j.
theorem smallStep (H : Model p j b)
    (h4lo : j+1 ≤ b 4) (h5 : b 5 + 2 ≤ j) (ht : b (b 4 + 4 - j) + 2 ≤ j) : Goal p b := by
  have hp := H.size
  have jl := H.low
  have ht' := H.high
  have hr := jr H
  have h4b := H.bounds 4 (by omega)
  have h5b := H.bounds 5 (by omega)
  let t := b 4 + 4 - j
  have htu : b t + 2 ≤ j := ht
  have htb := H.bounds t (by unfold t; omega)
  have htr : t % 3 = 2 := by unfold t; omega
  have hbt : b t % 3 = (p + 1) % 3 := by omega
  apply start H (p-3) [j-4, b t - 1, p] 2 (by simp [cost]; omega)
  intro i lo hi
  let y := b (run i (p-3))
  have hy : y = j ∨ y = b 4 ∨ y = b 5 := by
    unfold y
    have e : run i (p-3) = 3 ∨ run i (p-3) = 4 ∨ run i (p-3) = 5 := by
      rw [fall (by omega)]
      omega
    rcases e with e | e | e <;> simp [e, H.three]
  let z := b (run y (j-4))
  have hz : z = b 4 ∨ z = b t ∨ z = p := by
    unfold z
    rcases hy with hy | hy | hy
    · left
      rw [hy, fall (by omega), show j-(j-4)=4 by omega]
    · right; left
      rw [hy, fall (by omega), show b 4 - (j-4) = t by unfold t; omega]
    · right; right
      have e : run (b 5) (j-4) = 1 := by
        rw [land (by omega) (by omega)]
        omega
      rw [hy, e, H.one]
  change run (b (run z (b t - 1))) p = 2
  apply finish0 H
  · have := cap z (b t - 1); omega
  rcases hz with hz | hz | hz
  · rw [hz, fall (by omega)]; omega
  · rw [hz, land (by omega) (by omega)]; omega
  · rw [hz, fall (by omega)]; omega

-- Corollary when b 4 = j + 1 (which is forced for j = p - 4 by TopCut.narrowed).
theorem smallFive (H : Model p j b) (h4 : b 4 = j+1) (h5 : b 5 + 2 ≤ j) : Goal p b := by
  have htb : b 4 + 4 - j = 5 := by omega
  apply smallStep H (by omega) h5
  rw [htb]
  exact h5

-- For j = p - 4 (h = 6), b 4 = j + 1, b 5 = j - 1, and b 6 ≤ min(15, j - 3),
-- the word [p-1, j, j-3, j-1, b 6 - 1, p] resets to 2.
theorem sixFiveClose (H : Model p j b) (hj : j = p-4)
    (h4 : b 4 = j+1) (h5 : b 5 = j-1)
    (h6u : b 6 ≤ 15) (h6j : b 6 + 3 ≤ j) : Goal p b := by
  have hp := H.size
  have hr := jr H
  have h6b := H.bounds 6 (by omega)
  have h7b := H.bounds 7 (by omega)
  have h7p : b 7 ≤ p := by omega
  have h4p : b 4 = p - 3 := by omega
  have h5p : b 5 = p - 5 := by omega
  refine ⟨[p-1, j, j-3, j-1, b 6 - 1, p], 2, by simp [cost]; omega, ?_⟩
  intro x hx
  have step1 : b (run x (p-1)) = p+2 ∨ b (run x (p-1)) = p ∨
      b (run x (p-1)) = p+1 ∨ b (run x (p-1)) = j := by
    have e : run x (p-1) = 0 ∨ run x (p-1) = 1 ∨ run x (p-1) = 2 ∨ run x (p-1) = 3 := by
      rw [descend]; split <;> omega
    rcases e with e | e | e | e <;> simp [e, H.zero, H.one, H.two, H.three]
  have step2 (u : Nat) (hu : u = p+2 ∨ u = p ∨ u = p+1 ∨ u = j) :
      b (run u j) = b 6 ∨ b (run u j) = p-3 ∨ b (run u j) = p-5 ∨ b (run u j) = p := by
    rcases hu with hu | hu | hu | hu
    · left; rw [hu, fall (by omega), show p+2-j=6 by omega]
    · right; left; rw [hu, fall (by omega), show p-j=4 by omega, h4p]
    · right; right; left; rw [hu, fall (by omega), show p+1-j=5 by omega, h5p]
    · right; right; right
      have e : run j j = 1 := by rw [land (by omega) (by omega)]; omega
      rw [hu, e, H.one]
  have step3 (y : Nat) (hy : y = b 6 ∨ y = p-3 ∨ y = p-5 ∨ y = p) :
      b (run y (j-3)) = p ∨ b (run y (j-3)) = p-3 ∨ b (run y (j-3)) = p+1 ∨ b (run y (j-3)) = b 7 := by
    rcases hy with hy | hy | hy | hy
    · left
      have e : run (b 6) (j-3) = 1 := by rw [land (by omega) (by omega)]; omega
      rw [hy, e, H.one]
    · right; left; rw [hy, fall (by omega), show p-3-(j-3)=4 by omega, h4p]
    · right; right; left
      have e : run (p-5) (j-3) = 2 := by rw [land (by omega) (by omega)]; omega
      rw [hy, e, H.two]
    · right; right; right; rw [hy, fall (by omega), show p-(j-3)=7 by omega]
  have step4 (z : Nat) (hz : z = p ∨ z = p-3 ∨ z = p+1 ∨ z = b 7) :
      b (run z (j-1)) = p-5 ∨ b (run z (j-1)) = p+1 ∨ b (run z (j-1)) = b 6 := by
    rcases hz with hz | hz | hz | hz
    · left; rw [hz, fall (by omega), show p-(j-1)=5 by omega, h5p]
    · right; left
      have e : run (p-3) (j-1) = 2 := by rw [land (by omega) (by omega)]; omega
      rw [hz, e, H.two]
    · right; right; rw [hz, fall (by omega), show p+1-(j-1)=6 by omega]
    · by_cases eq7 : b 7 = p
      · left; rw [hz, eq7, fall (by omega), show p-(j-1)=5 by omega, h5p]
      · right; left
        have e : run (b 7) (j-1) = 2 := by rw [land (by omega) (by omega)]; omega
        rw [hz, e, H.two]
  have step5 (w : Nat) (hw : w = p-5 ∨ w = p+1 ∨ w = b 6) :
      run (b (run w (b 6 - 1))) p = 2 := by
    apply finish0 H
    · have := cap w (b 6 - 1); omega
    rcases hw with hw | hw | hw
    · rw [hw, fall (by omega)]; omega
    · rw [hw, fall (by omega)]; omega
    · rw [hw, land (by omega) (by omega)]; omega
  exact step5 _ (step4 _ (step3 _ (step2 _ step1)))

#print axioms pairMerge
#print axioms smallStep
#print axioms smallFive
#print axioms sixFiveClose
end Adjacent

namespace Binary

theorem pairMerge {p j k : Nat} {b : Nat → Nat}
    (H : Adjacent.Model p j b) (l : p+5-j ≤ k) (u : k ≤ p+2)
    (eq : b k = b (k+j-(p+2))) : Upper (p+3) b :=
  transfer (Adjacent.pairMerge H l u eq)

theorem smallStep {p j : Nat} {b : Nat → Nat}
    (H : Adjacent.Model p j b) (h4lo : j+1 ≤ b 4)
    (h5 : b 5 + 2 ≤ j) (ht : b (b 4 + 4 - j) + 2 ≤ j) : Upper (p+3) b :=
  transfer (Adjacent.smallStep H h4lo h5 ht)

theorem smallFive {p j : Nat} {b : Nat → Nat}
    (H : Adjacent.Model p j b) (h4 : b 4 = j+1) (h5 : b 5 + 2 ≤ j) : Upper (p+3) b :=
  transfer (Adjacent.smallFive H h4 h5)

theorem sixFiveClose {p j : Nat} {b : Nat → Nat}
    (H : Adjacent.Model p j b) (hj : j = p-4)
    (h4 : b 4 = j+1) (h5 : b 5 = j-1)
    (h6u : b 6 ≤ 15) (h6j : b 6 + 3 ≤ j) : Upper (p+3) b :=
  transfer (Adjacent.sixFiveClose H hj h4 h5 h6u h6j)

end Binary
