import Direct
import Barrier
import Double
namespace DoubleSupport
open Parity Binary DoubleJump
variable {p m : Nat} {b : Nat → Nat}

/-- General parity-span vanishing lemma from `Parity.triangular` and a shortest bad word.
If `U 0, ..., U m` are `m + 1` words of length `≤ i + 1` exposing successively fresh tail
states `Z 0, ..., Z m`, and a parity functional `f` vanishes on `{0, 1, 2}` and on every
`U i`, then `f` vanishes on every word `W` of length `≤ m + 1`. -/
theorem spanZero (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (hm : m < p) (U : Nat → Word) (Z : Nat → Nat)
    (len : ∀ i ≤ m, (U i).length ≤ m + 1)
    (tail : ∀ i ≤ m, 3 ≤ Z i)
    (hit : ∀ i ≤ m, Hits b (U i) (Z i))
    (fresh : ∀ i ≤ m, ∀ j < i, ¬Hits b (U j) (Z i))
    (W : Word) (hW : W.length ≤ m + 1)
    (f : Row)
    (vanish : ∀ i ≤ m, test b (U i) f = false)
    (vanish0 : ∀ x < 3, f x = false) :
    test b W f = false := by
  apply Bool.eq_false_iff.mpr
  intro hWt
  obtain ⟨w, ⟨d, hd, fail⟩, short⟩ := shortest s
  have k : w.length = p + 1 := by
    have bad : Bad b w := ⟨d, hd, fail⟩
    have := dimension h w bad short
    have lo : ¬w.length ≤ p := fun e => no (shortUpper h w bad e)
    omega
  let r := p - (m + 1)
  have R : r + (m + 1) = p := by unfold r; omega
  let pre := fun i =>
    if i < r then w.take (p - i)
    else if i = r then W
    else if i ≤ p then U (p - i)
    else []
  let post := fun i => w.drop (p - i)
  let v : Nat → Row
    | 0 => mask 1
    | 1 => mask 0
    | i + 2 =>
      if i < r then fun x => mask d (eval b (post i) x)
      else if i = r then f
      else if i ≤ p then fun x => decide (x = Z (p - i))
      else fun x => decide (x = 2)
  let t : Nat → Row → Bool
    | 0 => fun z => z 0
    | 1 => fun z => z 1
    | i + 2 => test b (pre i)
  have preLen (i : Nat) (hi : i ≤ p + 1) : (pre i).length ≤ if i < r then p - i else if i ≤ p then m + 1 else 0 := by
    unfold pre
    by_cases h1 : i < r
    · simp [h1]; omega
    by_cases h2 : i = r
    · simp [h1, h2, show r ≤ p by omega]; exact hW
    by_cases h3 : i ≤ p
    · simp [h1, h2, h3]
      exact len (p - i) (by omega)
    · simp [h1, h2, h3]
  have preGood (i : Nat) (hi : i ≤ p + 1) : ¬Bad b (pre i) := by
    apply short
    have hl := preLen i hi
    by_cases h1 : i < r
    · simp [h1] at hl; omega
    by_cases h2 : i ≤ p
    · rw [if_neg h1, if_pos h2] at hl; omega
    · rw [if_neg h1, if_neg h2] at hl; omega
  have join (i j : Nat) (hj : j < r) :
      t (i + 2) (v (j + 2)) = test b (pre i ++ post j) (mask d) := by
    simp [t, v, hj, test, app]
  suffices p + 4 ≤ p + 3 by omega
  apply triangular _ _ v t
  · intro i x y
    match i with
    | 0 | 1 => rfl
    | i + 2 =>
      simp only [t, test, plus]
      exact (show ∀ a b c d e f : Bool,
        ((a ^^ b) ^^ (c ^^ d) ^^ (e ^^ f)) = ((a ^^ c ^^ e) ^^ (b ^^ d ^^ f)) by decide) _ _ _ _ _ _
  · intro i x y e
    match i with
    | 0 => exact e 0 (by omega)
    | 1 => exact e 1 (by omega)
    | i + 2 =>
      simp only [t, test,
        e _ (closed h (pre i) (x := 0) (by omega)),
        e _ (closed h (pre i) (x := 1) (by omega)),
        e _ (closed h (pre i) (x := 2) (by omega))]
  · intro i hi
    match i with
    | 0 | 1 => rfl
    | i + 2 =>
      by_cases e1 : i < r
      · rw [join _ _ e1]
        simpa [pre, e1, post] using fail
      by_cases e2 : i = r
      · simpa [t, v, pre, e1, e2] using hWt
      by_cases e3 : i ≤ p
      · simp only [t, v, if_neg e1, if_neg e2, if_pos e3]
        rw [hitTest _ (preGood i (by omega))]
        simpa [pre, e1, e2, e3] using hit (p - i) (by omega)
      · simp [t, v, pre, e1, e2, e3, test, eval]
  · intro i hi j hj
    apply Bool.eq_false_iff.mpr
    intro e
    match i, j with
    | 0, _ => omega
    | 1, 0 => contradiction
    | 1, _ + 1 => omega
    | i + 2, 0 => exact preGood i (by omega) ⟨1, by omega, e⟩
    | i + 2, 1 => exact preGood i (by omega) ⟨0, by omega, e⟩
    | i + 2, j + 2 =>
      have hji : j < i := by omega
      by_cases j1 : j < r
      · rw [join i j j1] at e
        have hlen : (pre i ++ post j).length < w.length := by
          have hp_len := preLen i (by omega)
          have hpost_len : (post j).length = j + 1 := by
            simp [post, k]; omega
          rw [List.length_append, hpost_len]
          by_cases hi1 : i < r
          · simp [hi1] at hp_len; omega
          by_cases hi2 : i ≤ p
          · rw [if_neg hi1, if_pos hi2] at hp_len; omega
          · rw [if_neg hi1, if_neg hi2] at hp_len; omega
        exact short (pre i ++ post j) hlen ⟨d, hd, e⟩
      by_cases j2 : j = r
      · subst j
        have e1 : ¬(i < r) := by omega
        have e2 : i ≠ r := by omega
        by_cases e3 : i ≤ p
        · have : test b (U (p - i)) f = true := by
            simpa [t, v, pre, e1, e2, e3] using e
          rw [vanish (p - i) (by omega)] at this
          contradiction
        · have : test b [] f = true := by
            simpa [t, v, pre, e1, e2, e3] using e
          simp [test, eval, vanish0 0 (by omega), vanish0 1 (by omega), vanish0 2 (by omega)] at this
      · have j3 : j ≤ p := by omega
        have i1 : ¬(i < r) := by omega
        have i2 : i ≠ r := by omega
        by_cases i3 : i ≤ p
        · have : test b (U (p - i)) (fun x => decide (x = Z (p - j))) = true := by
            simpa [t, v, pre, i1, i2, i3, j1, j2, j3] using e
          have hpg : ¬Bad b (U (p - i)) := by simpa [pre, i1, i2, i3] using preGood i (by omega)
          rw [hitTest _ hpg] at this
          exact fresh (p - j) (by omega) (p - i) (by omega) this
        · have : test b [] (fun x => decide (x = Z (p - j))) = true := by
            simpa [t, v, pre, i1, i2, i3, j1, j2, j3] using e
          have ht := tail (p - j) (by omega)
          have h0 : decide (0 = Z (p - j)) = false := decide_eq_false (by omega)
          have h1 : decide (1 = Z (p - j)) = false := decide_eq_false (by omega)
          have h2 : decide (2 = Z (p - j)) = false := decide_eq_false (by omega)
          simp [test, eval, h0, h1, h2] at this

#print axioms spanZero

section DoubleSupportTheorems

private theorem run_a_comm (x k : Nat) : run (a x) k = a (run x k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run, run, ih]

private theorem eval_rep_false (b : Nat → Nat) (k x : Nat) :
    eval b (List.replicate k false) x = run x k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change eval b (List.replicate k false) (first x) = run x (k + 1)
    rw [ih, alpha, run_a_comm, run]

private theorem eval_cons_true (b : Nat → Nat) (u : Word) (x : Nat) :
    eval b (true :: u) x = eval b u (b x) := by
  simp [eval]

private theorem test_pair_false {b : Nat → Nat} {u : Word} {x y : Nat}
    (g : ¬Bad b u) (heq : Hits b u x ↔ Hits b u y) :
    test b u (fun z => decide (z = x) ^^ decide (z = y)) = false := by
  have hx := hitTest u g x
  have hy := hitTest u g y
  have hxor : ∀ a c : Bool, (a ^^ c) = false ↔ a = c := by decide
  change test b u (plus (fun z => decide (z = x)) (fun z => decide (z = y))) = false
  have hadd : test b u (plus (fun z => decide (z = x)) (fun z => decide (z = y))) =
      (test b u (fun z => decide (z = x)) ^^ test b u (fun z => decide (z = y))) := by
    simp only [test, plus]
    exact (show ∀ a1 a2 c1 c2 e1 e2 : Bool,
      ((a1 ^^ a2) ^^ (c1 ^^ c2) ^^ (e1 ^^ e2)) =
      ((a1 ^^ c1 ^^ e1) ^^ (a2 ^^ c2 ^^ e2)) by decide) _ _ _ _ _ _
  rw [hadd, hxor]
  apply Bool.eq_iff_iff.mpr
  rw [hx, hy]
  exact heq

private theorem test_pair_iff {b : Nat → Nat} {u : Word} {x y : Nat}
    (g : ¬Bad b u) (h0 : test b u (fun z => decide (z = x) ^^ decide (z = y)) = false) :
    Hits b u x ↔ Hits b u y := by
  have hadd : test b u (fun z => decide (z = x) ^^ decide (z = y)) =
      (test b u (fun z => decide (z = x)) ^^ test b u (fun z => decide (z = y))) := by
    simp only [test, plus]
    exact (show ∀ a1 a2 c1 c2 e1 e2 : Bool,
      ((a1 ^^ a2) ^^ (c1 ^^ c2) ^^ (e1 ^^ e2)) =
      ((a1 ^^ c1 ^^ e1) ^^ (a2 ^^ c2 ^^ e2)) by decide) _ _ _ _ _ _
  have hxor : ∀ a c : Bool, (a ^^ c) = false ↔ a = c := by decide
  rw [hadd, hxor] at h0
  rw [← hitTest u g x, ← hitTest u g y, h0]

private theorem ph_lt3' {x : Nat} (h : x ≤ 2) : phase x = x := by
  unfold phase; rw [if_pos h]

private theorem ph_ge3' {x : Nat} (h : 3 ≤ x) : phase x = (4 + 2 * x) % 3 := by
  unfold phase; rw [if_neg (by omega)]

private theorem not_bad_of_len (h : Valid (p + 3) b) (s : Sync (p + 3) b)
    (no : ¬Upper (p + 3) b) {u : Word} (hu : u.length ≤ p) : ¬Bad b u := by
  obtain ⟨w, bad, short⟩ := shortest s
  have k : w.length = p + 1 := by
    have := dimension h w bad short
    have lo : ¬w.length ≤ p := fun e => no (shortUpper h w bad e)
    omega
  exact short u (by omega)

/-- For any double-tail map with gap `g` (`4 ≤ g`, `g % 3 = 1`, `g < p ≤ 2*g`),
every word `W` of length `≤ g + 1` hits `x` (`3 ≤ x ≤ g + 1`) iff it hits `x + g`. -/
theorem pairEq (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (g : Nat) (hg : 4 ≤ g) (hr : g % 3 = 1) (hl : g < p) (hh : p ≤ 2 * g)
    (b0 : b 0 = p + 2)
    (h12 : (b 1 = p + 2 - g ∧ b 2 ≤ 2) ∨ (b 1 ≤ 2 ∧ b 2 = p + 2 - g))
    (W : Word) (hW : W.length ≤ p - g + 1)
    (x : Nat) (hx1 : 3 ≤ x) (hx2 : x ≤ g + 1) :
    Hits b W x ↔ Hits b W (x + g) := by
  let m := p - g
  let U : Nat → Word := fun i => true :: List.replicate (m - i) false
  let Z : Nat → Nat := fun i => p + 2 - (m - i)
  have evalU (i k : Nat) : eval b (U i) k = run (b k) (m - i) := by
    simp [U, eval_cons_true, eval_rep_false]
  have hit_iff (i z : Nat) (hi : i ≤ m) (hz : 3 ≤ z) :
      Hits b (U i) z ↔ (z = p + 2 - (m - i) ∨ ((m - i) + 3 ≤ p + 2 - g ∧ z = p + 2 - g - (m - i))) := by
    unfold Hits
    constructor
    · rintro ⟨k, hk, he⟩
      rw [evalU] at he
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases h12 with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · rcases this with rfl | rfl | rfl
        · rw [b0, descend, if_pos (by omega)] at he; left; omega
        · rw [hb1, descend] at he
          split at he
          · right; exact ⟨by omega, by omega⟩
          · omega
        · rw [descend] at he; split at he <;> omega
      · rcases this with rfl | rfl | rfl
        · rw [b0, descend, if_pos (by omega)] at he; left; omega
        · rw [descend] at he; split at he <;> omega
        · rw [hb2, descend] at he
          split at he
          · right; exact ⟨by omega, by omega⟩
          · omega
    · rintro (rfl | ⟨hge, rfl⟩)
      · refine ⟨0, by decide, ?_⟩
        rw [evalU, b0, descend, if_pos (by omega)]
      · rcases h12 with ⟨hb1, _⟩ | ⟨_, hb2⟩
        · refine ⟨1, by decide, ?_⟩
          rw [evalU, hb1, descend, if_pos (by omega)]
        · refine ⟨2, by decide, ?_⟩
          rw [evalU, hb2, descend, if_pos (by omega)]
  have hzero : test b W (fun z => decide (z = x) ^^ decide (z = x + g)) = false := by
    apply spanZero h s no (m := m) (by omega) U Z
    · intro i hi; simp [U]
    · intro i hi; unfold Z; omega
    · intro i hi; exact (hit_iff i (Z i) hi (by unfold Z; omega)).mpr (Or.inl rfl)
    · intro i hi j hj hhit
      have := (hit_iff j (Z i) (by omega) (by unfold Z; omega)).mp hhit
      unfold Z at this; rcases this with e | ⟨_, e⟩ <;> omega
    · exact hW
    · intro i hi
      have hpg := not_bad_of_len h s no (u := U i) (by simp [U]; omega)
      apply test_pair_false hpg
      rw [hit_iff i x hi (by omega), hit_iff i (x + g) hi (by omega)]
      constructor
      · rintro (e | ⟨hge, e⟩)
        · omega
        · exact Or.inl (by omega)
      · rintro (e | ⟨hge, e⟩)
        · exact Or.inr ⟨by omega, by omega⟩
        · omega
    · intro y hy
      simp [decide_eq_false (by omega : y ≠ x), decide_eq_false (by omega : y ≠ x + g)]
  exact test_pair_iff (not_bad_of_len h s no (by omega)) hzero

/-- Support deduction for direct jump `201` with two tail images (`DOUBLE.md`):
if `u = b (g + 3)` has `F(u) = 0`, then `j ≤ 2 ∨ g + 2 ≤ j`. -/
theorem double201Support (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (g : Nat) (hg : 4 ≤ g) (hr : g % 3 = 1) (hl : g < p) (hh : p ≤ 2 * g)
    (b0 : b 0 = p + 2) (b1 : b 1 = p + 2 - g) (b2 : b 2 ≤ 2)
    (hf2 : (phase (b 2) + p) % 3 = 1)
    (hf : (phase (b 3) + p) % 3 = 2)
    (hu : (phase (b (g + 3)) + p) % 3 = 0) :
    b 3 ≤ 2 ∨ g + 2 ≤ b 3 := by
  apply Classical.byContradiction
  intro hnot
  have hlo : 3 ≤ b 3 := by omega
  have hhi : b 3 ≤ g + 1 := by omega
  let W : Word := true :: (List.replicate (p - g - 1) false ++ [true])
  have hWlen : W.length ≤ p - g + 1 := by simp [W]; omega
  have evalW (k : Nat) : eval b W k = b (run (b k) (p - g - 1)) := by
    simp only [W, eval_cons_true, app]; rw [eval_rep_false]; rfl
  have hhit_j : Hits b W (b 3) := by
    refine ⟨1, by decide, ?_⟩
    rw [evalW, b1, descend, if_pos (by omega), show p + 2 - g - (p - g - 1) = 3 by omega]
  have hhit_jg : Hits b W (b 3 + g) :=
    (pairEq h s no g hg hr hl hh b0 (Or.inl ⟨b1, b2⟩) W hWlen (b 3) hlo hhi).mp hhit_j
  obtain ⟨k, hk, he⟩ := hhit_jg
  rw [evalW] at he
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · rw [b0, descend, if_pos (by omega), show p + 2 - (p - g - 1) = g + 3 by omega] at he
    rw [he, ph_ge3' (by omega)] at hu
    rw [ph_ge3' hlo] at hf
    omega
  · rw [b1, descend, if_pos (by omega), show p + 2 - g - (p - g - 1) = 3 by omega] at he
    omega
  · have hc_run : run (b 2) (p - g - 1) = 2 := by
      rw [descend, if_neg (by omega), ph_lt3' b2]
      rw [ph_lt3' b2] at hf2
      omega
    rw [hc_run] at he
    omega

/-- Partial support deduction for direct jump `210` with two tail images (`DOUBLE.md`):
`p = 2 * g`, `U = g + 2`, `b 1 = 2`, and `b 3 ≤ g + 1`. -/
theorem double210Support (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (g : Nat) (hg : 4 ≤ g) (hr : g % 3 = 1) (hl : g < p) (hh : p ≤ 2 * g)
    (b0 : b 0 = p + 2) (b1 : b 1 ≤ 2) (b2 : b 2 = p + 2 - g)
    (hjlt : b 3 < p + 2)
    (hf1 : (phase (b 1) + p) % 3 = 1)
    (hf : (phase (b 3) + p) % 3 = 2)
    (hu : (phase (b (g + 3)) + p) % 3 = 1) :
    p = 2 * g ∧ b 2 = g + 2 ∧ b 1 = 2 ∧ b 3 ≤ g + 1 := by
  let W : Word := true :: (List.replicate (p - g - 1) false ++ [true])
  have hWlen : W.length ≤ p - g + 1 := by simp [W]; omega
  have evalW (k : Nat) : eval b W k = b (run (b k) (p - g - 1)) := by
    simp only [W, eval_cons_true, app]; rw [eval_rep_false]; rfl
  have hU_hit : Hits b W (p + 2 - g) := by
    refine ⟨1, by decide, ?_⟩
    rw [evalW]
    have hr1 : run (b 1) (p - g - 1) = 2 := by
      rw [descend, if_neg (by omega), ph_lt3' b1]
      rw [ph_lt3' b1] at hf1
      omega
    rw [hr1, b2]
  have hp_eq : p = 2 * g := by
    apply Classical.byContradiction
    intro hne
    have hlt : p < 2 * g := by omega
    have hU_lo : 3 ≤ p + 2 - g := by omega
    have hU_hi : p + 2 - g ≤ g + 1 := by omega
    have hT_hit : Hits b W (p + 2 - g + g) :=
      (pairEq h s no g hg hr hl hh b0 (Or.inr ⟨b1, b2⟩) W hWlen (p + 2 - g) hU_lo hU_hi).mp hU_hit
    have hTeq : p + 2 - g + g = p + 2 := by omega
    rw [hTeq] at hT_hit
    obtain ⟨k, hk, he⟩ := hT_hit
    rw [evalW] at he
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · rw [b0, descend, if_pos (by omega), show p + 2 - (p - g - 1) = g + 3 by omega] at he
      rw [he, ph_ge3' (by omega)] at hu
      omega
    · have hr1 : run (b 1) (p - g - 1) = 2 := by
        rw [descend, if_neg (by omega), ph_lt3' b1]
        rw [ph_lt3' b1] at hf1; omega
      rw [hr1, b2] at he; omega
    · rw [b2, descend, if_pos (by omega), show p + 2 - g - (p - g - 1) = 3 by omega] at he
      omega
  have hb2_eq : b 2 = g + 2 := by omega
  have hb1_eq : b 1 = 2 := by
    rw [ph_lt3' b1] at hf1; omega
  have hle : b 3 ≤ g + 1 := by
    apply Classical.byContradiction
    intro hgt
    by_cases heq : b 3 = g + 2
    · rw [heq, ph_ge3' (by omega)] at hf; omega
    have hj_lo : 3 ≤ b 3 - g := by omega
    have hj_hi : b 3 - g ≤ g + 1 := by omega
    have hj_hit : Hits b W (b 3 - g + g) := by
      refine ⟨2, by decide, ?_⟩
      rw [evalW, b2, descend, if_pos (by omega),
          show p + 2 - g - (p - g - 1) = 3 by omega]
      omega
    have hsub_hit : Hits b W (b 3 - g) :=
      (pairEq h s no g hg hr hl hh b0 (Or.inr ⟨b1, b2⟩) W hWlen (b 3 - g) hj_lo hj_hi).mpr hj_hit
    obtain ⟨k, hk, he⟩ := hsub_hit
    rw [evalW] at he
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · rw [b0, descend, if_pos (by omega), show p + 2 - (p - g - 1) = g + 3 by omega] at he
      rw [he, ph_ge3' hj_lo] at hu
      rw [ph_ge3' (by omega)] at hf
      omega
    · have hr1 : run (b 1) (p - g - 1) = 2 := by
        rw [descend, if_neg (by omega), hb1_eq, ph_lt3' (by decide)]; omega
      rw [hr1, hb2_eq] at he; omega
    · rw [b2, descend, if_pos (by omega), show p + 2 - g - (p - g - 1) = 3 by omega] at he
      omega
  exact ⟨hp_eq, hb2_eq, hb1_eq, hle⟩

#print axioms pairEq
#print axioms double201Support
#print axioms double210Support


/-- Final assertion of `DOUBLE.md` for direct jump `210`: `b (g + 2) = 2`. -/
theorem double210Ub (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (g : Nat) (hg : 4 ≤ g) (hr : g % 3 = 1) (hp : p = 2 * g)
    (b0 : b 0 = p + 2) (b1 : b 1 = 2) (b2 : b 2 = g + 2)
    (hT : (phase (b (p + 2)) + p) % 3 = 2)
    (hU : (phase (b (g + 2)) + p) % 3 = 1) :
    b (g + 2) = 2 := by
  let U : Nat → Word
    | 0 => [true, false]
    | _ => [true]
  let Z : Nat → Nat
    | 0 => 2 * g + 1
    | _ => 2 * g + 2
  let W : Word := [true, true]
  have evalU0 (k : Nat) : eval b (U 0) k = run (b k) 1 := by
    simp [U, eval, alpha, run]
  have evalU1 (k : Nat) : eval b (U 1) k = b k := rfl
  have hit0 (z : Nat) (hz : 3 ≤ z) : Hits b (U 0) z ↔ z = 2 * g + 1 ∨ z = g + 1 := by
    unfold Hits
    constructor
    · rintro ⟨k, hk, he⟩
      rw [evalU0] at he
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · rw [b0, descend, if_pos (by omega)] at he; left; omega
      · rw [b1, descend, if_neg (by omega)] at he; omega
      · rw [b2, descend, if_pos (by omega)] at he; right; omega
    · rintro (rfl | rfl)
      · refine ⟨0, by decide, ?_⟩; rw [evalU0, b0, descend, if_pos (by omega)]; omega
      · refine ⟨2, by decide, ?_⟩; rw [evalU0, b2, descend, if_pos (by omega)]; omega
  have hit1 (z : Nat) (hz : 3 ≤ z) : Hits b (U 1) z ↔ z = 2 * g + 2 ∨ z = g + 2 := by
    unfold Hits
    constructor
    · rintro ⟨k, hk, he⟩
      rw [evalU1] at he
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, by rw [evalU1, b0]; omega⟩
      · exact ⟨2, by decide, by rw [evalU1, b2]⟩
  have hlen : ∀ i ≤ 1, (U i).length ≤ 1 + 1 := by
    intro i hi; match i with | 0 => simp [U] | 1 => simp [U]
  have htail : ∀ i ≤ 1, 3 ≤ Z i := by
    intro i hi; match i with | 0 => simp [Z]; omega | 1 => simp [Z]; omega
  have hhit : ∀ i ≤ 1, Hits b (U i) (Z i) := by
    intro i hi
    match i with
    | 0 => exact (hit0 (Z 0) (by simp [Z]; omega)).mpr (Or.inl rfl)
    | 1 => exact (hit1 (Z 1) (by simp [Z]; omega)).mpr (Or.inl rfl)
  have hfresh : ∀ i ≤ 1, ∀ j < i, ¬Hits b (U j) (Z i) := by
    intro i hi j hj hh
    match i, j with
    | 1, 0 =>
      have := (hit0 (Z 1) (by simp [Z]; omega)).mp hh
      simp [Z] at this; omega
  have hW_mem : b (g + 2) ≤ 2 ∨ b (g + 2) = g + 1 ∨ b (g + 2) = g + 2 ∨
      b (g + 2) = 2 * g + 1 ∨ b (g + 2) = 2 * g + 2 := by
    apply Classical.byContradiction
    intro hno
    have hz : 3 ≤ b (g + 2) := by omega
    have hzero : test b W (fun y => decide (y = b (g + 2))) = false := by
      apply spanZero h s no (m := 1) (by omega) U Z hlen htail hhit hfresh W (by simp [W])
      · intro i hi
        have hpg := not_bad_of_len h s no (u := U i) (by have := hlen i hi; omega)
        apply Bool.eq_false_iff.mpr
        intro ht
        rw [hitTest _ hpg] at ht
        match i with
        | 0 => have := (hit0 _ hz).mp ht; omega
        | 1 => have := (hit1 _ hz).mp ht; omega
      · intro y hy; exact decide_eq_false (by omega)
    have hpgW := not_bad_of_len h s no (u := W) (by simp [W]; omega)
    have : Hits b W (b (g + 2)) := ⟨2, by decide, by simp [W, eval, b2]⟩
    have := (hitTest W hpgW (b (g + 2))).mpr this
    rw [hzero] at this; contradiction
  have hnot_g1 : b (g + 2) ≠ g + 1 := by
    intro heq
    have hzero : test b W (fun y => decide (y = g + 1) ^^ decide (y = 2 * g + 1)) = false := by
      apply spanZero h s no (m := 1) (by omega) U Z hlen htail hhit hfresh W (by simp [W])
      · intro i hi
        have hpg := not_bad_of_len h s no (u := U i) (by have := hlen i hi; omega)
        apply test_pair_false hpg
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · rw [hit0 _ (by omega), hit0 _ (by omega)]
          exact ⟨fun _ => Or.inl rfl, fun _ => Or.inr rfl⟩
        · rw [hit1 _ (by omega), hit1 _ (by omega)]
          exact ⟨fun e => by rcases e with e | e <;> omega, fun e => by rcases e with e | e <;> omega⟩
      · intro y hy; simp [decide_eq_false (by omega : y ≠ g + 1), decide_eq_false (by omega : y ≠ 2 * g + 1)]
    have hpgW := not_bad_of_len h s no (u := W) (by simp [W]; omega)
    have h1 : Hits b W (g + 1) := ⟨2, by decide, by simp [W, eval, b2, heq]⟩
    have h2 : Hits b W (2 * g + 1) := (test_pair_iff hpgW hzero).mp h1
    obtain ⟨k, hk, he⟩ := h2
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · change b (b 0) = 2 * g + 1 at he
      rw [b0] at he; rw [he, ph_ge3' (by omega)] at hT; omega
    · change b (b 1) = 2 * g + 1 at he
      rw [b1, b2] at he; omega
    · change b (b 2) = 2 * g + 1 at he
      rw [b2, heq] at he; omega
  have hle2 : b (g + 2) ≤ 2 := by
    rcases hW_mem with hle | heq | heq | heq | heq
    · exact hle
    · exact absurd heq hnot_g1
    · rw [heq, ph_ge3' (by omega)] at hU; omega
    · rw [heq, ph_ge3' (by omega)] at hU; omega
    · rw [heq, ph_ge3' (by omega)] at hU; omega
  rw [ph_lt3' hle2] at hU; omega

#print axioms double210Ub

end DoubleSupportTheorems
end DoubleSupport
