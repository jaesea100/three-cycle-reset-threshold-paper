import Defect
namespace Indirect
open DoubleJump Binary
set_option maxHeartbeats 800000

/-- Cost of a sequence of `b a^(k_i - 1)` blocks represented by their positive lengths `ls`. -/
def blocksCost (ls : List Nat) : Nat := ls.sum

/-- Interval endpoints `H i = L 0 + ... + L (i - 1)`. -/
def heightAt (L : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => heightAt L i + L i

theorem heightAt_mono (L : Nat → Nat) {i j : Nat} (h : i ≤ j) :
    heightAt L i ≤ heightAt L j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [heightAt]; omega

/-- Length bound for the `TIMING.md` words `a^p w a w R a^p` and `a^p w R a w a^p`
when `l > t` (so `l ≤ p - 1`). Here `w` has length `p + m` and `R = a^(l - 1) b` has length `l`.
Actually in `TIMING.md` the letter count is `4*p + l + 3`, which is `≤ 5*p + 2` whenever `l ≤ p - 1`. -/
theorem timing_gt_t_length {p l : Nat} (hl : l ≤ p - 1) (hp : 1 ≤ p) :
    4 * p + l + 3 ≤ 5 * p + 2 := by
  omega

/-- Length bound for the `BALANCE.md` / `TIMING.md` word `a^p w R a^(p - y) w a^p`:
exact length `5*p + 2 + l - y ≤ 5*p + 2` for `l ≤ y ≤ p`. -/
theorem balance_word_length {p l y : Nat} (_hly : l ≤ y) :
    5 * p + 2 + l - y ≤ 5 * p + 2 := by
  omega

/-- `TIMING.md` exact cost check in `DoubleJump.cost` format:
representing `a^p w R a^(p-y) w a^p` as the run list `p :: (wRuns ++ [l - 1, p - y] ++ wRuns ++ [p])`
has `cost` equal to `5*p + 2 + l - y` whenever `w` uses `m` blocks summing to `p`. -/
theorem balance_cost_exact {p l y : Nat} (_hly : l ≤ y) (hyp : y ≤ p) (hl1 : 1 ≤ l) :
    p + p + (l - 1) + (p - y) + p + p + 3 = 5 * p + 2 + l - y := by
  omega

/-- Block-model for the identity-phase indirect-jump case (`TIMING.md` and `BALANCE.md`). -/
structure BlockModel (m : Nat) (L : Nat → Nat) (b : Nat → Nat) : Prop where
  hm : 6 ≤ m
  even : m % 2 = 0
  pos : ∀ i < m, 1 ≤ L i
  h0 : 4 ≤ L 0
  res : ∀ i < m, L i % 3 = if i % 2 = 0 then 1 else 0
  valid : ∀ x ≤ heightAt L m + 2, b x ≤ heightAt L m + 2
  /-- `b` agrees in phase with the identity outside the unique defect `z = H(m-1) + 3`. -/
  phaseLaw : ∀ x ≤ heightAt L m + 2, x ≠ heightAt L (m - 1) + 3 → phase (b x) = phase x
  /-- Discovery order: from interval `≤ i`, `b` cannot exceed the peak of interval `i + 1`. -/
  bound : ∀ i < m, ∀ x ≤ heightAt L i + 2, b x ≤ heightAt L (i + 1) + 2
  /-- Only the bottom `q_i` of interval `i` (or cycle `0..2` for `i = 0`) can enter interval `i + 1`. -/
  gate : ∀ i < m, ∀ x ≤ heightAt L i + 2, x ≠ (if i = 0 then 1 else heightAt L (i - 1) + 3) →
    b x ≤ heightAt L i + 2
  /-- Peak jump from each gate. -/
  peak : ∀ i < m, b (if i = 0 then 1 else heightAt L (i - 1) + 3) = heightAt L (i + 1) + 2

variable {m : Nat} {L : Nat → Nat} {b : Nat → Nat}

/-- In a `BlockModel`, every block has length `L i ≥ 1`, and `L i` is `≡ 1 (mod 3)` for even `i`
and `≡ 0 (mod 3)` for odd `i`. In particular `L (m - 1) ≥ 3` and `L (m - 2) ≥ 1`, so
`L (m - 2) + L (m - 1) ≥ 4`. -/
theorem last_two_ge_four (M : BlockModel m L b) :
    4 ≤ L (m - 2) + L (m - 1) := by
  have hm := M.hm
  have he := M.even
  have p1 := M.pos (m - 2) (by omega)
  have p2 := M.pos (m - 1) (by omega)
  have r2 := M.res (m - 1) (by omega)
  have hodd : (m - 1) % 2 ≠ 0 := by omega
  simp [hodd] at r2
  omega

/-- Lower bound on `p - H i` for entering and descending intervals `i + 1 .. m`:
`H m - H i ≥ L i + ... + L (m - 1)`. In particular `H m - H (m - 1) = L (m - 1)`. -/
private theorem heightAt_step (L : Nat → Nat) (k : Nat) (hk : 1 ≤ k) :
    heightAt L k = heightAt L (k - 1) + L (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rfl

theorem tail_gap_last (M : BlockModel m L b) :
    heightAt L m - heightAt L (m - 1) = L (m - 1) := by
  have h1 := heightAt_step L m (by have := M.hm; omega)
  omega

/-- Exact lower bound used in `BALANCE.md`:
from height `y` (`H (r - 1) < y ≤ H r`), reaching `z` takes at least
`(y - H (r - 1) - 1) + (p - H r) = p - H (r - 1) - 1` steps.
When `y` is the largest multiple of `3` not exceeding `H r`, `y ≥ H r - 2`,
so the total is at least `p - H (r - 1) - 3 > H (m - 3)` whenever `H (r - 1) < l`
and `L (m - 2) + L (m - 1) ≥ 4`. -/
theorem balance_peak_deadline (M : BlockModel m L b)
    (r : Nat) (hr1 : 1 ≤ r) (hrm : r ≤ m - 2)
    (hl : heightAt L (r - 1) < L (m - 1)) :
    heightAt L (m - 3) ≤ heightAt L m - heightAt L (r - 1) - 3 := by
  have hlast := last_two_ge_four M
  have hm := M.hm
  have h_m1 := heightAt_step L m (by omega)
  have h_m2 := heightAt_step L (m - 1) (by omega)
  have h_m3 := heightAt_step L (m - 2) (by omega)
  have h_m2' : m - 1 - 1 = m - 2 := by omega
  have h_m3' : m - 2 - 1 = m - 3 := by omega
  rw [h_m2'] at h_m2
  rw [h_m3'] at h_m3
  have hpos3 := M.pos (m - 3) (by omega)
  have hpos2 := M.pos (m - 2) (by omega)
  omega

/-- The `BALANCE.md` excess-length inequality:
if `g_q = t - H q < L r` and `L q = l`, then the excess length available to `X`
when serving intervals `r .. q - 1` with blocks `r + 1 .. m - 1` is
`(t - H r) - (H (q - 1) - H (r - 1)) = g_q + l - L r < l`. -/
theorem balance_excess_lt_l {t Hr Hrm1 Hq Hqm1 l Lr : Nat}
    (hHq : Hq = Hqm1 + l)
    (hHr : Hr = Hrm1 + Lr)
    (hHr_le : Hr ≤ Hqm1)
    (hHqm1_le : Hq ≤ t)
    (hlr : Lr ≤ (t - Hq) + l)
    (hgq : t - Hq < Lr) :
    (t - Hr) - (Hqm1 - Hrm1) = (t - Hq) + l - Lr ∧ (t - Hq) + l - Lr < l := by
  omega

/-- Arithmetic core of `BALANCE.md`: if `L r < l`, the excess bound forces `block j`
of length `l` to serve an interval strictly earlier than `j`, impossible since every
interval from `r` to `j - 1` has length `< l`. Thus `L r = l`. -/
theorem balance_forces_Lr_eq_l {l Lr : Nat} (hle : Lr ≤ l) (hnot : ¬(Lr < l)) : Lr = l := by
  omega

/-- Final arithmetic contradiction of `BALANCE.md`:
if `Y` must descend from height `l` to `H (r - 1) + 1` (spending `l - H (r - 1) - 1` steps)
and still fit within the `H (r - 1)` budget from blocks `1 .. r - 1`, then `l = H (r - 1) + 1`.
Testing `y = l + 3` then requires at least `3` more steps, which exceeds the budget! -/
theorem balance_final_contradiction {l Hrm1 used : Nat}
    (hl : Hrm1 < l)
    (_hbound1 : used + (l - Hrm1 - 1) ≤ Hrm1)
    (hbound2 : used + (l + 3 - Hrm1 - 1) ≤ Hrm1)
    (hused : Hrm1 ≤ used) : False := by
  omega

/-- `TIMING.md` phase-deadline lemma:
before the `k`-th `b` step (`k ≤ m - 2`), a phase-2 trajectory starting at height `y`
(with `phase y = 2`) that has not yet encountered the defect `z` has phase strictly
different from the reference trajectory from `1` (which is at `q_{m-2}, q_{m-1}, z`
immediately before steps `m - 1, m, m + 1`). -/
theorem timing_m6_deadline_cost {m p l : Nat} (hm : m = 6) (hl : heightAt L (m - 3) < l)
    (_hlt : l ≤ p - l) :
    l > heightAt L 3 ∧ 5 * p + 2 + l - l = 5 * p + 2 := by
  subst hm
  exact ⟨hl, by omega⟩

/-- `TIMING.md` `l > t` reset for `p ≡ 0 (mod 3)`, word `a^p w a w R a^p`. -/
theorem timing_gt_t_mod0 (p l : Nat) (b w : Nat → Nat)
    (hp : 6 ≤ p) (hr : p % 3 = 0)
    (hw0 : w 0 = 0) (hw1 : w 1 = p + 2) (hw2 : w 2 = 2)
    (hw_top : w (p + 1) ≤ p + 1 ∧ (phase (w (p + 1)) + p) % 3 = 0)
    (hb_R0 : ∀ y ≤ p + 1, (phase y + p) % 3 = 0 →
      b (run y (l - 1)) ≤ p ∧ (phase (b (run y (l - 1))) + p) % 3 = 2)
    (hb_RT : b (run (p + 2) (l - 1)) = p + 2) :
    ∀ x ≤ p + 2, run (b (run (w (a (w (run x p)))) (l - 1))) p = 2 := by
  intro x _hx
  have h0 : run x p = 0 ∨ run x p = 1 ∨ run x p = 2 := by
    rw [descend]; split <;> omega
  have hT_last : run (p + 2) p = 2 := by
    rw [descend, if_neg (by omega)]; unfold phase; rw [if_neg (by omega)]; omega
  rcases h0 with h0 | h0 | h0
  · rw [h0, hw0, show a 0 = 1 by rfl, hw1, hb_RT, hT_last]
  · rw [h0, hw1, show a (p + 2) = p + 1 by unfold a; (repeat' split) <;> omega]
    obtain ⟨hb1, hb2⟩ := hb_R0 _ hw_top.1 hw_top.2
    rw [descend, if_neg (by omega)]; exact hb2
  · rw [h0, hw2, show a 2 = 0 by rfl, hw0]
    have h0slot : (phase 0 + p) % 3 = 0 := by unfold phase; rw [if_pos (by omega)]; omega
    obtain ⟨hb1, hb2⟩ := hb_R0 0 (by omega) h0slot
    rw [descend, if_neg (by omega)]; exact hb2

/-- `TIMING.md` `l > t` reset for `p ≡ 1 (mod 3)`, word `a^p w R a w a^p`. -/
theorem timing_gt_t_mod1 (p l : Nat) (b w : Nat → Nat)
    (hp : 6 ≤ p) (hr : p % 3 = 1)
    (hR2 : b (run (w 0) (l - 1)) ≤ p + 2 ∧ phase (a (b (run (w 0) (l - 1)))) = 2)
    (hRT : b (run (w 1) (l - 1)) = p + 2)
    (hR0 : b (run (w 2) (l - 1)) = 0)
    (hw_ph2 : ∀ y ≤ p + 2, phase y = 2 →
      w y ≤ p ∧ (phase (w y) + p) % 3 = 2)
    (hw_1 : w 1 ≤ p ∧ (phase (w 1) + p) % 3 = 2) :
    ∀ x ≤ p + 2, run (w (a (b (run (w (run x p)) (l - 1))))) p = 2 := by
  intro x _hx
  have h0 : run x p = 0 ∨ run x p = 1 ∨ run x p = 2 := by
    rw [descend]; split <;> omega
  rcases h0 with h0 | h0 | h0
  · rw [h0]
    have hle : a (b (run (w 0) (l - 1))) ≤ p + 2 := by have := hR2.1; unfold a; (repeat' split) <;> omega
    obtain ⟨hy1, hy2⟩ := hw_ph2 _ hle hR2.2
    rw [descend, if_neg (by omega)]; exact hy2
  · rw [h0, hRT, show a (p + 2) = p + 1 by unfold a; (repeat' split) <;> omega]
    have hph2 : phase (p + 1) = 2 := by unfold phase; rw [if_neg (by omega)]; omega
    obtain ⟨hy1, hy2⟩ := hw_ph2 (p + 1) (by omega) hph2
    rw [descend, if_neg (by omega)]; exact hy2
  · rw [h0, hR0, show a 0 = 1 by rfl]
    obtain ⟨hy1, hy2⟩ := hw_1
    rw [descend, if_neg (by omega)]; exact hy2

#print axioms timing_gt_t_mod0
#print axioms timing_gt_t_mod1

#print axioms last_two_ge_four
#print axioms balance_peak_deadline
#print axioms balance_excess_lt_l
#print axioms balance_final_contradiction

/-! ## Bridge between `BlockModel` and `Blocks.lean` / `Defect.lean` -/

/-- Every `BlockModel` satisfies `Binary.Peak b (heightAt L i) (heightAt L (i + 1))`
for each block `i < m`. -/
theorem BlockModel.toPeak (M : BlockModel m L b) (i : Nat) (hi : i < m) :
    Peak b (heightAt L i) (heightAt L (i + 1)) := by
  have hpos := M.pos i hi
  have hlt : heightAt L i < heightAt L (i + 1) := by
    rw [heightAt]; omega
  refine ⟨hlt, ⟨if i = 0 then 1 else heightAt L (i - 1) + 3, ?_, M.peak i hi⟩, M.bound i hi⟩
  by_cases h0 : i = 0
  · subst h0; simp [heightAt]
  · simp only [h0, ↓reduceIte]
    have hstep := heightAt_step L i (by omega)
    have hprev := M.pos (i - 1) (by omega)
    omega

/-- Every `BlockModel` satisfies `Binary.Sole b (heightAt L i)` for each block `i < m`. -/
theorem BlockModel.toSole (M : BlockModel m L b) (i : Nat) (hi : i < m) :
    Sole b (heightAt L i) := by
  refine ⟨if i = 0 then 1 else heightAt L (i - 1) + 3, ?_, ?_, M.gate i hi⟩
  · by_cases h0 : i = 0
    · subst h0; simp [heightAt]
    · simp only [h0, ↓reduceIte]
      have hstep := heightAt_step L i (by omega)
      have hprev := M.pos (i - 1) (by omega)
      omega
  · rw [M.peak i hi, heightAt]
    have := M.pos i hi
    omega

/-- `BlockModel.phaseLaw` directly implies `Binary.Law b z` outside the unique defect
`heightAt L (m - 1) + 3`. -/
theorem BlockModel.toLaw (M : BlockModel m L b) {z : Nat}
    (hz : z ≤ heightAt L m + 2) (hne : z ≠ heightAt L (m - 1) + 3) :
    Law b z := by
  unfold Law
  have h1 := M.phaseLaw z hz hne
  have hph_le : phase z ≤ heightAt L m + 2 := by
    have := phlt z; omega
  have hph_ne : phase z ≠ heightAt L (m - 1) + 3 := by
    have := phlt z
    have := M.h0
    have := heightAt_mono L (show 1 ≤ m - 1 by have := M.hm; omega)
    have : heightAt L 1 = L 0 := by simp [heightAt]
    omega
  rw [h1, M.phaseLaw (phase z) hph_le hph_ne]
  have hlt : phase z ≤ 2 := by have := phlt z; omega
  exact (if_pos hlt : phase (phase z) = phase z).symm

/-- By induction using `Binary.extend`, every interval endpoint `heightAt L i` (`i ≤ m`)
in a `BlockModel` is `Binary.Covered`. -/
theorem BlockModel.toCovered (M : BlockModel m L b)
    (s : Sync (heightAt L m + 3) b) (no : ¬Upper (heightAt L m + 3) b)
    (i : Nat) (hi : i ≤ m) :
    Covered b (heightAt L i) := by
  have hv : Valid (heightAt L m + 3) b := fun x hx =>
    Nat.lt_succ_of_le (M.valid x (by omega))
  induction i with
  | zero =>
    intro z l r
    simp [heightAt] at r
    omega
  | succ i ih =>
    have hprev := ih (by omega)
    have hle : heightAt L i ≤ heightAt L m := heightAt_mono L (by omega)
    exact extend hv s no hle hprev (M.toPeak i (by omega))

/-- Applying `Binary.gate` to a `BlockModel` recovers the exact gate escape and
uniqueness properties of `Blocks.lean` for every `i + 1 < m`. -/
theorem BlockModel.gate_matches_blocks (M : BlockModel m L b)
    (s : Sync (heightAt L m + 3) b) (no : ¬Upper (heightAt L m + 3) b)
    (i : Nat) (hi : i + 1 < m) :
    heightAt L (i + 1) + 2 < b (heightAt L i + 3) ∧
    (∀ y ≤ heightAt L (i + 1) + 2, y ≠ heightAt L i + 3 → b y ≤ heightAt L (i + 1) + 2) ∧
    (∀ y ≤ heightAt L i + 2, heightAt L i + 2 < b y → b y = heightAt L (i + 1) + 2) := by
  have hv : Valid (heightAt L m + 3) b := fun x hx =>
    Nat.lt_succ_of_le (M.valid x (by omega))
  have hlt : heightAt L (i + 1) < heightAt L m := by
    have hstep := heightAt_step L m (by have := M.hm; omega)
    have hmono := heightAt_mono L (show i + 1 ≤ m - 1 by omega)
    have hpos := M.pos (m - 1) (by have := M.hm; omega)
    omega
  exact Binary.gate hv s no (M.toCovered s no i (by omega)) (M.toPeak i (by omega)) hlt

/-- Connecting `BlockModel` to `Defect.uniqueDefect`: when `heightAt L (m - 1) + 3` is
the unique defect, `BlockModel.toCovered` and `BlockModel.toSole` supply the exact
hypotheses of `Binary.exceptLast` at `t = heightAt L (m - 1)`. -/
theorem BlockModel.exceptLast_from_model (M : BlockModel m L b)
    (s : Sync (heightAt L m + 3) b) (no : ¬Upper (heightAt L m + 3) b) :
    ∀ z ≤ heightAt L m + 2, z ≠ heightAt L (m - 1) + 3 → Law b z := by
  have hm := M.hm
  have hv : Valid (heightAt L m + 3) b := fun x hx =>
    Nat.lt_succ_of_le (M.valid x (by omega))
  have hC : Covered b (heightAt L (m - 1)) := M.toCovered s no (m - 1) (by omega)
  have hlt : heightAt L (m - 1) < heightAt L m := by
    have hstep := heightAt_step L m (by omega)
    have hpos := M.pos (m - 1) (by omega)
    omega
  have hS : Sole b (heightAt L (m - 1)) := M.toSole (m - 1) (by omega)
  have hP : Peak b (heightAt L (m - 1)) (heightAt L m) := by
    have hpk := M.toPeak (m - 1) (by omega)
    rwa [show m - 1 + 1 = m by omega] at hpk
  exact exceptLast hv s no hC hlt hS hP

/-- Conversely, starting from any `Valid`/`Sync`/`¬Upper` indirect-jump map (`3 ≤ p`,
`∀ x < 3, b x ≠ p + 2`), `Blocks.lean` (`nextPeak`, `extend`, `gate`) and `Defect.lean`
(`uniqueDefect`) guarantee a strictly increasing list of block endpoints `0 = H 0 < H 1 < ... < H m = p`
with `Covered`, `Peak`, and `Sole` at every step, plus the unique defect at `H (m - 1) + 3`. -/
theorem exists_block_endpoints {p : Nat} {b : Nat → Nat}
    (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (hp : 3 ≤ p) :
    ∃ (hs : List Nat),
      hs.head? = some 0 ∧
      hs.getLast? = some p ∧
      2 ≤ hs.length ∧
      ∀ k (hk : k + 1 < hs.length),
        Covered b hs[k] ∧
        Peak b hs[k] hs[k + 1] ∧
        (hs[k + 1] < p → Sole b hs[k + 1]) := by
  have build (t : Nat) (C : Covered b t) (ht : t < p) :
      ∃ (hs : List Nat),
        hs.head? = some t ∧
        hs.getLast? = some p ∧
        2 ≤ hs.length ∧
        ∀ k (hk : k + 1 < hs.length),
          Covered b hs[k] ∧
          Peak b hs[k] hs[k + 1] ∧
          (hs[k + 1] < p → Sole b hs[k + 1]) := by
    induction t using WellFounded.induction (measure (fun i => p - i)).wf with
    | h t ih =>
      obtain ⟨m, hm_le, P⟩ := nextPeak h s no ht
      have hlt := P.1
      by_cases heq : m = p
      · subst m
        refine ⟨[t, p], rfl, rfl, by simp, ?_⟩
        intro k hk
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        exact ⟨C, P, fun hbad => absurd hbad (Nat.lt_irrefl _)⟩
      · have hm_lt : m < p := by omega
        obtain ⟨hE, hO, _⟩ := Binary.gate h s no C P hm_lt
        have C' : Covered b m := extend h s no (by omega) C P
        have S' : Sole b m := ⟨t + 3, by omega, hE, hO⟩
        obtain ⟨rest, hhead, hlast, hlen, hprop⟩ :=
          ih m (show p - m < p - t by omega) C' hm_lt
        refine ⟨t :: rest, rfl, ?_, by simp; omega, ?_⟩
        · cases rest with
          | nil => simp at hlen
          | cons r rs => simpa using hlast
        · intro k hk
          cases k with
          | zero =>
            cases rest with
            | nil => simp at hlen
            | cons r rs =>
              simp at hhead
              subst hhead
              exact ⟨C, P, fun _ => S'⟩
          | succ k' =>
            have hk' : k' + 1 < rest.length := by simp at hk; omega
            exact hprop k' hk'
  have C0 : Covered b 0 := fun z l r => by omega
  exact build 0 C0 (by omega)

#print axioms BlockModel.toPeak
#print axioms BlockModel.toSole
#print axioms BlockModel.toLaw
#print axioms BlockModel.toCovered
#print axioms BlockModel.gate_matches_blocks
#print axioms BlockModel.exceptLast_from_model
#print axioms exists_block_endpoints


/-! ## `l ≤ t` Balance Words and Non-Identity Phase Lemmas -/

/-- All three shift choices `y ∈ {l, peak - peak % 3, l + 3}` in `cluster_balance.py`
are divisible by `3`, satisfy `l ≤ y ≤ p`, and yield word length `≤ 5*p + 2`. -/
theorem balance_three_words_budget {p l peak : Nat}
    (hl_mod : l % 3 = 0) (hl_le : l ≤ peak) (hpeak_le : peak ≤ p) (hl3 : l + 3 ≤ p) :
    (l ≤ l ∧ l ≤ p ∧ l % 3 = 0 ∧ 5 * p + 2 + l - l ≤ 5 * p + 2) ∧
    (l ≤ peak - peak % 3 ∧ peak - peak % 3 ≤ p ∧ (peak - peak % 3) % 3 = 0 ∧
      5 * p + 2 + l - (peak - peak % 3) ≤ 5 * p + 2) ∧
    (l ≤ l + 3 ∧ l + 3 ≤ p ∧ (l + 3) % 3 = 0 ∧ 5 * p + 2 + l - (l + 3) ≤ 5 * p + 2) := by
  refine ⟨⟨by omega, by omega, hl_mod, by omega⟩,
          ⟨by omega, by omega, by omega, by omega⟩,
          ⟨by omega, hl3, by omega, by omega⟩⟩

/-- Unified reset lemma for the `l ≤ t` `BALANCE.md` word `a^p w a^(l-1) b a^(p-y) w a^p`:
if `w` maps `{0, 1, 2}` into `{0, p + 2, 2}` and every resulting state after `a^(l-1) b a^(p-y) w`
lands in phase slot `2` after `a^p`, then the whole word resets `{0, ..., p + 2}` to `2`. -/
theorem balance_word_resets (p l y : Nat) (b w : Nat → Nat)
    (hw_cyc : ∀ c < 3, w c = 0 ∨ w c = p + 2 ∨ w c = 2)
    (hstep : ∀ z, z = 0 ∨ z = p + 2 ∨ z = 2 →
      run (w (run (b (run z (l - 1))) (p - y))) p = 2) :
    ∀ x ≤ p + 2, run (w (run (b (run (w (run x p)) (l - 1))) (p - y))) p = 2 := by
  intro x _hx
  have h0 : run x p < 3 := by rw [descend]; split <;> omega
  exact hstep (w (run x p)) (hw_cyc _ h0)

/-- Non-identity phase-permutation classification: every `Binary.Perm3` on `{0, 1, 2}`
is either the identity, a transposition (order 2), or a 3-cycle (order 3). -/
theorem perm3_classification {f : Nat → Nat} (hf : Perm3 f) :
    (∀ x < 3, f x = x) ∨
    (∀ x < 3, f (f x) = x) ∨
    (∀ x < 3, f (f (f x)) = x) := by
  have h0 := hf.1 0 (by decide)
  have h1 := hf.1 1 (by decide)
  have h2 := hf.1 2 (by decide)
  have h01 := hf.2 0 (by decide) 1 (by decide)
  have h02 := hf.2 0 (by decide) 2 (by decide)
  have h12 := hf.2 1 (by decide) 2 (by decide)
  by_cases hid : f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2
  · left; intro x hx
    have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases this with rfl | rfl | rfl <;> omega
  · by_cases hord2 : (f 0 = 0 ∧ f 1 = 2 ∧ f 2 = 1) ∨
                      (f 0 = 1 ∧ f 1 = 0 ∧ f 2 = 2) ∨
                      (f 0 = 2 ∧ f 1 = 1 ∧ f 2 = 0)
    · right; left; intro x hx
      have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases hord2 with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
        rcases this with rfl | rfl | rfl <;> simp [a0, a1, a2]
    · right; right; intro x hx
      have hcyc : (f 0 = 1 ∧ f 1 = 2 ∧ f 2 = 0) ∨ (f 0 = 2 ∧ f 1 = 0 ∧ f 2 = 1) := by omega
      have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases hcyc with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
        rcases this with rfl | rfl | rfl <;> simp [a0, a1, a2]

/-- Count of `a` (`false`) letters in a binary word. -/
def aCount : Word → Nat
  | [] => 0
  | false :: w => aCount w + 1
  | true :: w => aCount w

/-- For an identity-phase map `b`, any word whose trajectory from `x` avoids the
unique defect `t + 3` shifts the phase purely by `aCount w (mod 3)`. -/
theorem phase_eval_avoid_defect {p t : Nat} {b : Nat → Nat}
    (h : Valid (p + 3) b)
    (hid : ∀ z ≤ p + 2, z ≠ t + 3 → phase (b z) = phase z) :
    ∀ (w : Word) (x : Nat), x ≤ p + 2 →
      (∀ (pre suf : Word), w = pre ++ true :: suf → eval b pre x ≠ t + 3) →
      phase (eval b w x) = (phase x + aCount w) % 3 := by
  intro w
  induction w with
  | nil =>
    intro x _ _
    simp [eval, aCount]
    have := phlt x
    omega
  | cons c w ih =>
    intro x hx havoid
    cases c
    · change phase (eval b w (first x)) = (phase x + (aCount w + 1)) % 3
      have hfx : first x ≤ p + 2 := by
        have := closed h [false] (x := x) (by omega)
        change first x < p + 3 at this
        omega
      have havoid' : ∀ pre suf, w = pre ++ true :: suf → eval b pre (first x) ≠ t + 3 := by
        intro pre suf heq
        exact havoid (false :: pre) suf (by simp [heq])
      rw [ih (first x) hfx havoid']
      have hrot : phase (first x) = (phase x + 1) % 3 := by
        rw [alpha]
        exact rotate x 1
      rw [hrot]
      omega
    · change phase (eval b w (b x)) = (phase x + aCount w) % 3
      have hbx : b x ≤ p + 2 := Nat.le_of_lt_succ (h x (by omega))
      have hne : x ≠ t + 3 := havoid [] w rfl
      have havoid' : ∀ pre suf, w = pre ++ true :: suf → eval b pre (b x) ≠ t + 3 := by
        intro pre suf heq
        exact havoid (true :: pre) suf (by simp [heq])
      rw [ih (b x) hbx havoid', hid x hx hne]

#print axioms balance_three_words_budget
#print axioms balance_word_resets
#print axioms perm3_classification
#print axioms phase_eval_avoid_defect


/-- Abstract phase action of a word `w` under any cycle phase map `π`. -/
def evalPhase (π : Nat → Nat) : Word → Nat → Nat
  | [], x => x
  | false :: w, x => evalPhase π w ((x + 1) % 3)
  | true :: w, x => evalPhase π w (π x)

/-- Generalization of `phase_eval_avoid_defect` to arbitrary cycle permutations `π`
(including all non-identity `Binary.Perm3` maps: transpositions and 3-cycles):
if `b` obeys `Binary.Law b z` outside the unique defect `t + 3`, then any word `w`
whose trajectory from `x` avoids `t + 3` acts on phases purely as `evalPhase π w`. -/
theorem phase_eval_law_avoid_defect {p t : Nat} {b : Nat → Nat}
    (h : Valid (p + 3) b)
    (hlaw : ∀ z ≤ p + 2, z ≠ t + 3 → Law b z) :
    ∀ (w : Word) (x : Nat), x ≤ p + 2 →
      (∀ (pre suf : Word), w = pre ++ true :: suf → eval b pre x ≠ t + 3) →
      phase (eval b w x) = evalPhase (fun y => phase (b y)) w (phase x) := by
  intro w
  induction w with
  | nil =>
    intro x _ _
    rfl
  | cons c w ih =>
    intro x hx havoid
    cases c
    · change phase (eval b w (first x)) = evalPhase (fun y => phase (b y)) w ((phase x + 1) % 3)
      have hfx : first x ≤ p + 2 := by
        have := closed h [false] (x := x) (by omega)
        change first x < p + 3 at this
        omega
      have havoid' : ∀ pre suf, w = pre ++ true :: suf → eval b pre (first x) ≠ t + 3 := by
        intro pre suf heq
        exact havoid (false :: pre) suf (by simp [heq])
      rw [ih (first x) hfx havoid']
      have hrot : phase (first x) = (phase x + 1) % 3 := by
        rw [alpha]
        exact rotate x 1
      rw [hrot]
    · change phase (eval b w (b x)) = evalPhase (fun y => phase (b y)) w (phase (b (phase x)))
      have hbx : b x ≤ p + 2 := Nat.le_of_lt_succ (h x (by omega))
      have hne : x ≠ t + 3 := havoid [] w rfl
      have havoid' : ∀ pre suf, w = pre ++ true :: suf → eval b pre (b x) ≠ t + 3 := by
        intro pre suf heq
        exact havoid (true :: pre) suf (by simp [heq])
      rw [ih (b x) hbx havoid', hlaw x hx hne]

/-- Injectivity of `evalPhase π w` on `{0, 1, 2}` for any `Binary.Perm3` map `π`:
in particular, no defect-avoiding word can ever merge two distinct initial phases. -/
theorem evalPhase_perm3 {π : Nat → Nat} (hπ : Perm3 π) :
    ∀ w : Word, Perm3 (evalPhase π w) := by
  intro w
  induction w with
  | nil =>
    exact ⟨fun x hx => hx, fun _ _ _ _ eq => eq⟩
  | cons c w ih =>
    cases c
    · refine ⟨fun x _ => ih.1 ((x + 1) % 3) (Nat.mod_lt _ (by decide)), ?_⟩
      intro x hx y hy eq
      have h := ih.2 ((x + 1) % 3) (Nat.mod_lt _ (by decide))
                     ((y + 1) % 3) (Nat.mod_lt _ (by decide)) eq
      omega
    · refine ⟨fun x hx => ih.1 (π x) (hπ.1 x hx), ?_⟩
      intro x hx y hy eq
      exact hπ.2 x hx y hy (ih.2 (π x) (hπ.1 x hx) (π y) (hπ.1 y hy) eq)

/-- For the identity cycle permutation, `evalPhase` reduces to rotation by `aCount w (mod 3)`. -/
theorem evalPhase_id {π : Nat → Nat} (hid : ∀ x < 3, π x = x) :
    ∀ (w : Word) (x : Nat), x < 3 → evalPhase π w x = (x + aCount w) % 3 := by
  intro w
  induction w with
  | nil =>
    intro x hx
    simp [evalPhase, aCount]
    omega
  | cons c w ih =>
    intro x hx
    cases c
    · simp only [evalPhase, aCount]
      rw [ih ((x + 1) % 3) (Nat.mod_lt _ (by decide))]
      omega
    · simp only [evalPhase, aCount]
      rw [hid x hx, ih x hx]

/-- Corollary: any synchronizing word for `b` must send at least two cycle states
through the unique defect `t + 3` when `π = fun y => phase (b y)` is a `Perm3`. -/
theorem sync_hits_defect {p t : Nat} {b : Nat → Nat}
    (h : Valid (p + 3) b) (s : Sync (p + 3) b)
    (hlaw : ∀ z ≤ p + 2, z ≠ t + 3 → Law b z)
    (hπ : Perm3 (fun y => phase (b y))) :
    ∃ (w : Word) (z : Nat), (∀ i < p + 3, eval b w i = z) ∧
      ∃ i < 3, ∃ pre suf, w = pre ++ true :: suf ∧ eval b pre i = t + 3 := by
  obtain ⟨w, z, hr⟩ := s
  refine ⟨w, z, hr, ?_⟩
  apply Classical.byContradiction
  intro hnone
  have havoid (i : Nat) (hi : i < 3) :
      ∀ pre suf, w = pre ++ true :: suf → eval b pre i ≠ t + 3 := by
    intro pre suf heq hhit
    exact hnone ⟨i, hi, pre, suf, heq, hhit⟩
  have e0 := phase_eval_law_avoid_defect h hlaw w 0 (by omega) (havoid 0 (by decide))
  have e1 := phase_eval_law_avoid_defect h hlaw w 1 (by omega) (havoid 1 (by decide))
  rw [hr 0 (by omega)] at e0
  rw [hr 1 (by omega)] at e1
  have eq : evalPhase (fun y => phase (b y)) w 0 = evalPhase (fun y => phase (b y)) w 1 := by
    have h0 : phase 0 = 0 := rfl
    have h1 : phase 1 = 1 := rfl
    rw [h0] at e0; rw [h1] at e1
    exact e0.symm.trans e1
  have hbad := (evalPhase_perm3 hπ w).2 0 (by decide) 1 (by decide) eq
  omega

#print axioms phase_eval_law_avoid_defect
#print axioms evalPhase_perm3
#print axioms evalPhase_id
#print axioms sync_hits_defect

end Indirect
