import HighJ
import Cuts
open DoubleJump
namespace Adjacent
set_option maxHeartbeats 1600000
variable {p j : Nat} {b : Nat → Nat}

/-- General `pair`-step landing reset for `Adjacent.Model`:
after `[p, p-1, p+1, p-1]` leaves `{p+2, j}`, applying `a^(p+2-k) b` produces
`{b k, b (k + j - (p + 2))}`. Because `j % 3 = (p + 2) % 3`, both arguments have the
same residue mod 3, hence `b k % 3 = b (k + j - (p + 2)) % 3`.
When both images are at most `k - 2`, the final run `a^(k - 4)` lands both on the
exact same cycle state within budget `5*p + 2`. -/
theorem pairLand (H : Model p j b) {k : Nat}
    (lo : p + 5 - j ≤ k) (hi : k ≤ p + 2)
    (hk_ub : b k ≤ k - 2)
    (hm_ub : b (k + j - (p + 2)) ≤ k - 2) : Goal p b := by
  have hp := H.size
  have ht := H.high
  have hr := jr H
  let m := k + j - (p + 2)
  have hm_ub' : b m ≤ k - 2 := hm_ub
  have hm_le : m ≤ p + 2 := by unfold m; omega
  have hbk := H.bounds k hi
  have hbm := H.bounds m hm_le
  have hmod : b k % 3 = b m % 3 := by
    rw [hbk.2.2, hbm.2.2]
    unfold m
    omega
  apply pair H (p + 2 - k) [k - 4] ((4 + 2 * b k + (k - 4)) % 3)
    (by simp [cost]; omega)
  intro x hx
  have hT : run (p + 2) (p + 2 - k) = k := by rw [fall (by omega)]; omega
  have hJ : run j (p + 2 - k) = m := by rw [fall (by omega)]; unfold m; omega
  rcases hx with rfl | rfl
  · simp only [act, hT]
    rw [land (by omega) hbk.1]
  · simp only [act, hJ]
    have hL : run (b m) (k - 4) = (4 + 2 * b m + (k - 4)) % 3 := land (by omega) hbm.1
    rw [hL]; omega

/-- Contrapositive of `pairLand`: in any `Adjacent.Model` counterexample (`¬Goal p b`),
for every `k` with `p + 5 - j ≤ k ≤ p + 2`, at least one of `b k` or `b (k + j - (p + 2))`
is at least `k - 1`. -/
theorem pairLower (H : Model p j b) (no : ¬Goal p b) {k : Nat}
    (lo : p + 5 - j ≤ k) (hi : k ≤ p + 2) :
    k - 1 ≤ b k ∨ k - 1 ≤ b (k + j - (p + 2)) := by
  apply Classical.byContradiction
  intro hneg
  have ⟨h1, h2⟩ : b k ≤ k - 2 ∧ b (k + j - (p + 2)) ≤ k - 2 := by omega
  exact no (pairLand H lo hi h1 h2)

/-- Top specialization of `pairLower` at `k = p + 2`: in any counterexample,
either `b (p + 2) ≥ p + 1` or `b j ≥ p + 1`. -/
theorem pairTop (H : Model p j b) (no : ¬Goal p b) :
    p + 1 ≤ b (p + 2) ∨ p + 1 ≤ b j := by
  have hp := H.size
  have jl := H.low
  have ht := H.high
  have h := pairLower H no (k := p + 2) (by omega) (by omega)
  have hm : p + 2 + j - (p + 2) = j := by omega
  rw [hm] at h
  omega

/-- Two-step `pair` merge: if after `[p, p-1, p+1, p-1, p+2-k, d]` both
`b k` and `b (k + j - (p + 2))` hit states with equal `b`-image (within budget `d + 5 ≤ k`),
then `Goal p b`. -/
theorem pairMerge2 (H : Model p j b) {k d : Nat}
    (lo : p + 5 - j ≤ k) (hi : k ≤ p + 2)
    (hd : d + 5 ≤ k)
    (eq : b (run (b k) d) = b (run (b (k + j - (p + 2))) d)) : Goal p b := by
  have hp := H.size
  have jl := H.low
  have ht := H.high
  apply pair H (p + 2 - k) [d, 0] (b (run (b k) d)) (by simp [cost]; omega)
  intro x hx
  have hT : run (p + 2) (p + 2 - k) = k := by rw [fall (by omega)]; omega
  have hJ : run j (p + 2 - k) = k + j - (p + 2) := by rw [fall (by omega)]; omega
  rcases hx with rfl | rfl <;> simp only [act, hT, hJ, eq, run]

/-- General two-step `pair` landing onto the cycle: after `[p, p-1, p+1, p-1, p+2-k, d, e]`,
if `run (b k) d` and `run (b (k + j - (p + 2))) d` both fall into `≤ e + 2` with the same
image under `b` mod 3, `Goal p b`. -/
theorem pairSecondLand (H : Model p j b) {k d e : Nat}
    (lo : p + 5 - j ≤ k) (hi : k ≤ p + 2)
    (hbudget : d + e + 5 ≤ k)
    (h1 : b (run (b k) d) ≤ e + 2)
    (h2 : b (run (b (k + j - (p + 2))) d) ≤ e + 2)
    (hph : phase (b (run (b k) d)) = phase (b (run (b (k + j - (p + 2))) d))) :
    Goal p b := by
  have hp := H.size
  have ht := H.high
  let t := (phase (b (run (b k) d)) + e) % 3
  apply pair H (p + 2 - k) [d, e] t (by simp [cost]; omega)
  intro x hx
  have hT : run (p + 2) (p + 2 - k) = k := by rw [fall (by omega)]; omega
  have hJ : run j (p + 2 - k) = k + j - (p + 2) := by rw [fall (by omega)]; omega
  rcases hx with rfl | rfl
  · simp only [act, hT]
    rw [descend, if_neg (by omega)]
  · simp only [act, hJ]
    rw [descend, if_neg (by omega)]
    unfold t
    rw [hph]

/-- Structural envelope for the open high-`j` regime
(`31 ≤ p`, `2*j > p + 3`, `j + 4 ≤ p`, `p % 3 ∈ {0, 1}`):
collects the exact inequalities on `b 4`, `b 5`, and `b (p + 2)` / `b j`
implied by `TopCut.narrowed`, `Cuts.rightAll`, `Adjacent.returnCut`,
`HighJ.smallStep`, and `pairTop`. -/
theorem highJ_envelope (H : Model p j b) (no : ¬Goal p b)
    (_hp31 : 31 ≤ p) (_hhj : p + 3 < 2 * j) (_hmod : p % 3 = 0 ∨ p % 3 = 1) :
    (j + 1 ≤ b 4 ∧ b 4 + 3 ≤ p ∧ b 4 % 3 = p % 3) ∧
    (b 5 ≤ b 4 + 1) ∧
    (b 4 + j ≤ p + 4 → b (p + 5 - b 4) < j) ∧
    (b 5 + 2 ≤ j → j - 1 ≤ b (b 4 + 4 - j)) ∧
    (p + 1 ≤ b (p + 2) ∨ p + 1 ≤ b j) := by
  have hp := H.size
  have ht := H.high
  have hn := narrowed H no
  have hr4 := rightAll H no (i := 4) (by omega) (by omega) (by omega)
  have h4mod : b 4 % 3 = p % 3 := by
    have := (H.bounds 4 (by omega)).2.2
    omega
  have hret : b 4 + j ≤ p + 4 → b (p + 5 - b 4) < j := fun hbj =>
    returnCut H no (i := 4) (by omega) (by omega) (by omega) hbj
  have hsmall : b 5 + 2 ≤ j → j - 1 ≤ b (b 4 + 4 - j) := by
    intro h5
    apply Classical.byContradiction
    intro hlt
    exact no (smallStep H hn.1 h5 (by omega))
  exact ⟨⟨hn.1, hn.2, h4mod⟩, hr4, hret, hsmall, pairTop H no⟩

/-- Combined pair-exclusion corollary for the open high-`j` regime:
at every index `k ∈ [p + 5 - j, p + 2]`, in addition to `b k ≠ b (k + j - (p + 2))`
(from `pairMerge`), at least one of the two images satisfies `≥ k - 1`. -/
theorem highJ_pair_dichotomy (H : Model p j b) (no : ¬Goal p b)
    (_hp31 : 31 ≤ p) (_hhj : p + 3 < 2 * j) (_hmod : p % 3 = 0 ∨ p % 3 = 1)
    {k : Nat} (lo : p + 5 - j ≤ k) (hi : k ≤ p + 2) :
    b k ≠ b (k + j - (p + 2)) ∧ (k - 1 ≤ b k ∨ k - 1 ≤ b (k + j - (p + 2))) :=
  ⟨fun eq => no (pairMerge H lo hi eq), pairLower H no lo hi⟩

#print axioms pairLand
#print axioms pairLower
#print axioms pairTop
#print axioms pairMerge2
#print axioms pairSecondLand
#print axioms highJ_envelope
#print axioms highJ_pair_dichotomy

end Adjacent

namespace Binary

theorem pairLand {p j k : Nat} {b : Nat → Nat}
    (H : Adjacent.Model p j b) (lo : p + 5 - j ≤ k) (hi : k ≤ p + 2)
    (hk_ub : b k ≤ k - 2) (hm_ub : b (k + j - (p + 2)) ≤ k - 2) :
    Upper (p + 3) b :=
  transfer (Adjacent.pairLand H lo hi hk_ub hm_ub)

theorem pairMerge2 {p j k d : Nat} {b : Nat → Nat}
    (H : Adjacent.Model p j b) (lo : p + 5 - j ≤ k) (hi : k ≤ p + 2)
    (hd : d + 5 ≤ k) (eq : b (DoubleJump.run (b k) d) = b (DoubleJump.run (b (k + j - (p + 2))) d)) :
    Upper (p + 3) b :=
  transfer (Adjacent.pairMerge2 H lo hi hd eq)

theorem pairSecondLand {p j k d e : Nat} {b : Nat → Nat}
    (H : Adjacent.Model p j b) (lo : p + 5 - j ≤ k) (hi : k ≤ p + 2)
    (hbudget : d + e + 5 ≤ k)
    (h1 : b (DoubleJump.run (b k) d) ≤ e + 2)
    (h2 : b (DoubleJump.run (b (k + j - (p + 2))) d) ≤ e + 2)
    (hph : DoubleJump.phase (b (DoubleJump.run (b k) d)) =
           DoubleJump.phase (b (DoubleJump.run (b (k + j - (p + 2))) d))) :
    Upper (p + 3) b :=
  transfer (Adjacent.pairSecondLand H lo hi hbudget h1 h2 hph)

end Binary
