import DoubleSupport
namespace Spaced
open Parity Binary DoubleJump DoubleSupport
variable {p g : Nat} {b : Nat → Nat}

private theorem ph_lt3 {x : Nat} (h : x ≤ 2) : phase x = x := by
  unfold phase; rw [if_pos h]

private theorem ph_ge3 {x : Nat} (h : 3 ≤ x) : phase x = (4 + 2 * x) % 3 := by
  unfold phase; rw [if_neg (by omega)]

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

private theorem not_bad_of_len (h : Valid (p + 3) b) (s : Sync (p + 3) b)
    (no : ¬Upper (p + 3) b) {u : Word} (hu : u.length ≤ p) : ¬Bad b u := by
  obtain ⟨w, bad, short⟩ := shortest s
  have k : w.length = p + 1 := by
    have := dimension h w bad short
    have lo : ¬w.length ≤ p := fun e => no (shortUpper h w bad e)
    omega
  exact short u (by omega)

/-- The spaced three-tail reset word `[p, p-1, p+1, p-1, d, p-d-2]` (`d = p % 3`)
has cost `5*p + 2` and resets `{0, ..., p+2}` to `e ∈ {1, 2}` once the top label
`p + 2 - e` of `F`-value `e - 1` is avoided at the final `b` step.
Here `e = 2` corresponds to `s = 201` and `e = 1` corresponds to `s = 210`. -/
theorem resetWord (hg : 4 ≤ g) (hr : g % 3 = 1) (hp : 2 * g + 1 ≤ p)
    (e : Nat) (he : e = 1 ∨ e = 2)
    (valid : ∀ i ≤ p + 2, b i ≤ p + 2)
    (b0 : b 0 = p + 2)
    (b1 : b 1 = if e = 2 then p + 2 - g else p + 2 - 2 * g)
    (b2 : b 2 = if e = 2 then p + 2 - 2 * g else p + 2 - g)
    (hf3 : (phase (b 3) + p) % 3 = 2)
    (hphase2 : ∀ i ≤ p + 2, phase i = 2 → (phase (b i) + p) % 3 = e - 1)
    (hnoT : b (run (p + 2) (p % 3)) ≠ p + 2 - e)
    (hnoj : b (run (b 3) (p % 3)) ≠ p + 2 - e) :
    reset p b [p, p - 1, p + 1, p - 1, p % 3, p - p % 3 - 2] ((e + 3 - p % 3) % 3) := by
  have hd_le : p % 3 ≤ 2 := by omega
  constructor
  · simp [cost]; omega
  intro x _hx
  have hstep1 : run x p = 0 ∨ run x p = 1 ∨ run x p = 2 := by
    rw [descend]; split <;> omega
  have hT_pm1 : run (p + 2) (p - 1) = 3 := by
    rw [descend, if_pos (by omega)]; omega
  have hTg_pm1 : run (p + 2 - g) (p - 1) = 2 := by
    rw [descend, if_neg (by omega), ph_ge3 (by omega)]; omega
  have hT2g_pm1 : run (p + 2 - 2 * g) (p - 1) = 0 := by
    rw [descend, if_neg (by omega), ph_ge3 (by omega)]; omega
  have hT_pp1 : run (p + 2) (p + 1) = 0 := by
    rw [descend, if_neg (by omega), ph_ge3 (by omega)]; omega
  have hj_pp1 : run (b 3) (p + 1) = 0 := by
    have hb3 := valid 3 (by omega)
    rw [descend, if_neg (by omega)]; omega
  have hTg_pp1 : run (p + 2 - g) (p + 1) = 1 := by
    rw [descend, if_neg (by omega), ph_ge3 (by omega)]; omega
  have hT2g_pp1 : run (p + 2 - 2 * g) (p + 1) = 2 := by
    rw [descend, if_neg (by omega), ph_ge3 (by omega)]; omega
  have h_after_w1 :
      b (run (b (run x p)) (p - 1)) = p + 2 ∨
      b (run (b (run x p)) (p - 1)) = b 3 ∨
      b (run (b (run x p)) (p - 1)) = p + 2 - (if e = 2 then 2 * g else g) := by
    rcases he with rfl | rfl <;> rcases hstep1 with h0 | h0 | h0
    · right; left; simp [h0, b0, hT_pm1]
    · left; simp [h0, b1, hT2g_pm1, b0]
    · right; right; simp [h0, b2, hTg_pm1]
    · right; left; simp [h0, b0, hT_pm1]
    · right; right; simp [h0, b1, hTg_pm1, b2]
    · left; simp [h0, b2, hT2g_pm1, b0]
  have h_after_w2 :
      b (run (b (run (b (run x p)) (p - 1))) (p + 1)) = p + 2 ∨
      b (run (b (run (b (run x p)) (p - 1))) (p + 1)) = p + 2 - 2 * g := by
    rcases h_after_w1 with h1 | h1 | h1
    · left; rw [h1, hT_pp1, b0]
    · left; rw [h1, hj_pp1, b0]
    · right
      rcases he with rfl | rfl
      · simp at h1; rw [h1, hTg_pp1, b1]; simp
      · simp at h1; rw [h1, hT2g_pp1, b2]; simp
  have h_after_w3 :
      b (run (b (run (b (run (b (run x p)) (p - 1))) (p + 1))) (p - 1)) = p + 2 ∨
      b (run (b (run (b (run (b (run x p)) (p - 1))) (p + 1))) (p - 1)) = b 3 := by
    rcases h_after_w2 with h2 | h2
    · right; rw [h2, hT_pm1]
    · left; rw [h2, hT2g_pm1, b0]
  have act_eq :
      act b [p, p - 1, p + 1, p - 1, p % 3, p - p % 3 - 2] x =
      run (b (run (b (run (b (run (b (run (b (run x p)) (p - 1))) (p + 1))) (p - 1))) (p % 3)))
        (p - p % 3 - 2) := rfl
  rw [act_eq]
  have hfinal (y : Nat) (hy : y = p + 2 ∨ y = b 3) :
      run (b (run y (p % 3))) (p - p % 3 - 2) = (e + 3 - p % 3) % 3 := by
    have hyslot : (phase y + p) % 3 = 2 := by
      rcases hy with rfl | rfl
      · rw [ph_ge3 (by omega)]; omega
      · exact hf3
    have hph2 : phase (run y (p % 3)) = 2 := by
      rw [rotate]; omega
    have hle : run y (p % 3) ≤ p + 2 := by
      have hy_le : y ≤ p + 2 := by
        rcases hy with rfl | rfl
        · omega
        · exact valid 3 (by omega)
      have := cap y (p % 3); omega
    have hF : (phase (b (run y (p % 3))) + p) % 3 = e - 1 := hphase2 _ hle hph2
    have hne : b (run y (p % 3)) ≠ p + 2 - e := by
      rcases hy with rfl | rfl
      · exact hnoT
      · exact hnoj
    have hb_le : b (run y (p % 3)) ≤ p + 2 := valid _ hle
    have hsmall : b (run y (p % 3)) ≤ p - 2 := by
      by_cases hgt : p - 2 < b (run y (p % 3))
      · have hge3 : 3 ≤ b (run y (p % 3)) := by omega
        rw [ph_ge3 hge3] at hF
        rcases he with rfl | rfl <;> omega
      · omega
    rw [descend, if_neg (by omega)]
    rcases he with rfl | rfl <;> omega
  exact hfinal _ h_after_w3

/-- Any word `W` of length `≤ p - k + 3` lies in the span of `C` and `R_i` (`i ≥ k - 1`),
so if a parity functional `f` vanishes on `{0, 1, 2}` and on every `R_i` for `k - 1 ≤ i ≤ p + 2`,
then `f` vanishes on `W`. This formalizes the generator condition of `SPACED.md`. -/
theorem rowVanish (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (_hg : 4 ≤ g) (_hp : 2 * g + 1 ≤ p)
    (_b0 : b 0 = p + 2)
    (k : Nat) (hk4 : 4 ≤ k) (hkT : k ≤ p + 2)
    (W : Word) (hW : W.length ≤ p + 4 - k)
    (f : Row)
    (vanish : ∀ t ≤ p + 3 - k, test b (true :: List.replicate t false) f = false)
    (vanish0 : ∀ x < 3, f x = false)
    (hdist : ∀ i ≤ p + 3 - k,
      Hits b (true :: List.replicate i false) (p + 2 - i) ∧
      ∀ j, i < j → j ≤ p + 3 - k → ¬Hits b (true :: List.replicate j false) (p + 2 - i)) :
    test b W f = false := by
  let m := p + 3 - k
  let U : Nat → Word := fun i => true :: List.replicate (m - i) false
  let Z : Nat → Nat := fun i => p + 2 - (m - i)
  apply spanZero h s no (m := m) (by omega) U Z
  · intro i hi; simp [U]
  · intro i hi; unfold Z; omega
  · intro i hi; exact (hdist (m - i) (by omega)).1
  · intro i hi j hj; exact (hdist (m - i) (by omega)).2 (m - j) (by omega) (by omega)
  · change W.length ≤ m + 1; unfold m; omega
  · intro i hi; exact vanish (m - i) (by omega)
  · exact vanish0

/-- Helper: for a spaced three-tail head `Cb = {T, T-g, T-2g}`, `R_(T-t)` hits `z ≥ 3`
iff `z ∈ {T-t, T-g-t, T-2g-t}` (truncated below 3). -/
theorem spacedHits (hg : 4 ≤ g) (hp : 2 * g + 1 ≤ p)
    (e : Nat) (he : e = 1 ∨ e = 2)
    (b0 : b 0 = p + 2)
    (b1 : b 1 = if e = 2 then p + 2 - g else p + 2 - 2 * g)
    (b2 : b 2 = if e = 2 then p + 2 - 2 * g else p + 2 - g)
    (t z : Nat) (ht : t ≤ p - 1) (hz : 3 ≤ z) :
    Hits b (true :: List.replicate t false) z ↔
      z = p + 2 - t ∨ (t + g + 3 ≤ p + 2 ∧ z = p + 2 - g - t) ∨
      (t + 2 * g + 3 ≤ p + 2 ∧ z = p + 2 - 2 * g - t) := by
  have eval_t (k : Nat) : eval b (true :: List.replicate t false) k = run (b k) t := by
    change eval b (List.replicate t false) (b k) = run (b k) t
    exact eval_rep_false b t (b k)
  unfold Hits
  constructor
  · rintro ⟨k, hk, heq⟩
    rw [eval_t] at heq
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases he with rfl | rfl <;> rcases this with rfl | rfl | rfl
    · rw [b0, descend, if_pos (by omega)] at heq; left; omega
    · simp at b1; rw [b1, descend] at heq; split at heq
      · right; right; exact ⟨by omega, by omega⟩
      · omega
    · simp at b2; rw [b2, descend] at heq; split at heq
      · right; left; exact ⟨by omega, by omega⟩
      · omega
    · rw [b0, descend, if_pos (by omega)] at heq; left; omega
    · simp at b1; rw [b1, descend] at heq; split at heq
      · right; left; exact ⟨by omega, by omega⟩
      · omega
    · simp at b2; rw [b2, descend] at heq; split at heq
      · right; right; exact ⟨by omega, by omega⟩
      · omega
  · rintro (rfl | ⟨hge, rfl⟩ | ⟨hge, rfl⟩)
    · refine ⟨0, by decide, ?_⟩; rw [eval_t, b0, descend, if_pos (by omega)]
    · rcases he with rfl | rfl
      · refine ⟨2, by decide, ?_⟩; rw [eval_t, b2]; simp; rw [descend, if_pos (by omega)]
      · refine ⟨1, by decide, ?_⟩; rw [eval_t, b1]; simp; rw [descend, if_pos (by omega)]
    · rcases he with rfl | rfl
      · refine ⟨1, by decide, ?_⟩; rw [eval_t, b1]; simp; rw [descend, if_pos (by omega)]
      · refine ⟨2, by decide, ?_⟩; rw [eval_t, b2]; simp; rw [descend, if_pos (by omega)]

/-- The residue-group parity test of `SPACED.md`: for `k ≥ 2*g + 4`, every generator
`R_i` (`i ≥ k - 1`) is a full three-tail row in a single residue class modulo `g`, so
the sum of any residue group `S_R = {z ≥ 3 : (z - 3) % g = R}` vanishes on `R_k b`.
In particular, `R_k b` cannot have exactly 1 or 3 entries? Wait: a triple has odd
parity (1 or 3) in a group, so in fact for each level class `c ∈ {0, 1, 2}` modulo 3,
the parity of `{z ≥ 3 : (z - 3) % g = R ∧ ((z - 3) / g) % 3 = c}` matches across classes! -/
theorem groupClassEq (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (hg : 4 ≤ g) (hp : 2 * g + 1 ≤ p)
    (e : Nat) (he : e = 1 ∨ e = 2)
    (b0 : b 0 = p + 2)
    (b1 : b 1 = if e = 2 then p + 2 - g else p + 2 - 2 * g)
    (b2 : b 2 = if e = 2 then p + 2 - 2 * g else p + 2 - g)
    (k : Nat) (hk : 2 * g + 4 ≤ k) (hkT : k ≤ p + 2)
    (R c1 c2 : Nat) (hc1 : c1 < 3) (hc2 : c2 < 3) :
    test b (true :: (List.replicate (p + 2 - k) false ++ [true]))
      (fun z =>
        let ok := decide (3 ≤ z ∧ (z - 3) % g = R)
        (ok && decide (((z - 3) / g) % 3 = c1)) ^^
        (ok && decide (((z - 3) / g) % 3 = c2))) = false := by
  let W : Word := true :: (List.replicate (p + 2 - k) false ++ [true])
  apply rowVanish h s no hg hp b0 k (by omega) hkT W (by simp [W]; omega)
  · intro t ht
    have hpg := not_bad_of_len h s no (u := true :: List.replicate t false) (by simp; omega)
    let f : Row := fun z =>
      let ok := decide (3 ≤ z ∧ (z - 3) % g = R)
      (ok && decide (((z - 3) / g) % 3 = c1)) ^^
      (ok && decide (((z - 3) / g) % 3 = c2))
    change test b (true :: List.replicate t false) f = false
    have hfull : t + 2 * g + 3 ≤ p + 2 := by omega
    have _ := hpg
    have eval_t (x : Nat) : eval b (true :: List.replicate t false) x = run (b x) t := by
      change eval b (List.replicate t false) (b x) = run (b x) t
      exact eval_rep_false b t (b x)
    have h0 : eval b (true :: List.replicate t false) 0 = p + 2 - t := by
      rw [eval_t, b0, descend, if_pos (by omega)]
    have h1g : run (p + 2 - g) t = p + 2 - g - t := by
      rw [descend, if_pos (by omega)]
    have h2g : run (p + 2 - 2 * g) t = p + 2 - 2 * g - t := by
      rw [descend, if_pos (by omega)]
    let z0 := p + 2 - 2 * g - t
    have hdiv1 : (p + 2 - g - t - 3) / g = (z0 - 3) / g + 1 := by
      rw [show p + 2 - g - t - 3 = (z0 - 3) + 1 * g by unfold z0; omega,
          Nat.add_mul_div_right _ _ (by omega)]
    have hdiv2 : (p + 2 - t - 3) / g = (z0 - 3) / g + 2 := by
      rw [show p + 2 - t - 3 = (z0 - 3) + 2 * g by unfold z0; omega,
          Nat.add_mul_div_right _ _ (by omega)]
    have hmod1 : (p + 2 - g - t - 3) % g = (z0 - 3) % g := by
      rw [show p + 2 - g - t - 3 = (z0 - 3) + 1 * g by unfold z0; omega,
          Nat.add_mul_mod_self_right]
    have hmod2 : (p + 2 - t - 3) % g = (z0 - 3) % g := by
      rw [show p + 2 - t - 3 = (z0 - 3) + 2 * g by unfold z0; omega,
          Nat.add_mul_mod_self_right]
    have htriple (q c1' c2' : Nat) (hc1' : c1' < 3) (hc2' : c2' < 3) :
        ((decide (q % 3 = c1') ^^ decide (q % 3 = c2')) ^^
        (decide ((q + 1) % 3 = c1') ^^ decide ((q + 1) % 3 = c2')) ^^
        (decide ((q + 2) % 3 = c1') ^^ decide ((q + 2) % 3 = c2'))) = false := by
      have : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      have : c1' = 0 ∨ c1' = 1 ∨ c1' = 2 := by omega
      have : c2' = 0 ∨ c2' = 1 ∨ c2' = 2 := by omega
      have h1 : (q + 1) % 3 = (q % 3 + 1) % 3 := by omega
      have h2 : (q + 2) % 3 = (q % 3 + 2) % 3 := by omega
      rw [h1, h2]
      rcases ‹q % 3 = _ ∨ _› with hq | hq | hq <;>
      rcases ‹c1' = _ ∨ _› with ha | ha | ha <;>
      rcases ‹c2' = _ ∨ _› with hc | hc | hc <;>
      simp [hq, ha, hc]
    have hfz (x : Nat) (hx : 3 ≤ x) (hxm : (x - 3) % g = (z0 - 3) % g) :
        f x = (decide ((z0 - 3) % g = R) &&
          (decide (((x - 3) / g) % 3 = c1) ^^ decide (((x - 3) / g) % 3 = c2))) := by
      unfold f
      by_cases hR : (z0 - 3) % g = R <;> simp [hx, hxm, hR]
    change (f (eval b (true :: List.replicate t false) 0) ^^
            f (eval b (true :: List.replicate t false) 1) ^^
            f (eval b (true :: List.replicate t false) 2)) = false
    rcases he with rfl | rfl
    · have h1 : eval b (true :: List.replicate t false) 1 = z0 := by
        rw [eval_t, b1, if_neg (by omega)]; exact h2g
      have h2 : eval b (true :: List.replicate t false) 2 = p + 2 - g - t := by
        rw [eval_t, b2, if_neg (by omega)]; exact h1g
      rw [h0, h1, h2, hfz (p + 2 - t) (by omega) hmod2, hfz z0 (by unfold z0; omega) rfl,
          hfz (p + 2 - g - t) (by omega) hmod1, hdiv2, hdiv1]
      by_cases hR : (z0 - 3) % g = R
      · simp only [hR, decide_true, Bool.true_and]
        have ht := htriple ((z0 - 3) / g) c1 c2 hc1 hc2
        exact (show ∀ a b c : Bool, (c ^^ a ^^ b) = (a ^^ b ^^ c) by decide) _ _ _ |>.trans ht
      · simp only [hR, decide_false, Bool.false_and, Bool.xor_false]
    · have h1 : eval b (true :: List.replicate t false) 1 = p + 2 - g - t := by
        rw [eval_t, b1, if_pos rfl]; exact h1g
      have h2 : eval b (true :: List.replicate t false) 2 = z0 := by
        rw [eval_t, b2, if_pos rfl]; exact h2g
      rw [h0, h1, h2, hfz (p + 2 - t) (by omega) hmod2, hfz (p + 2 - g - t) (by omega) hmod1,
          hfz z0 (by unfold z0; omega) rfl, hdiv2, hdiv1]
      by_cases hR : (z0 - 3) % g = R
      · simp only [hR, decide_true, Bool.true_and]
        have ht := htriple ((z0 - 3) / g) c1 c2 hc1 hc2
        exact (show ∀ a b c : Bool, (c ^^ b ^^ a) = (a ^^ b ^^ c) by decide) _ _ _ |>.trans ht
      · simp only [hR, decide_false, Bool.false_and, Bool.xor_false]
  · intro x hx
    simp [show ¬(3 ≤ x) by omega]
  · intro i hi
    constructor
    · exact (spacedHits hg hp e he b0 b1 b2 i (p + 2 - i) (by omega) (by omega)).mpr (Or.inl rfl)
    · intro j hj hjle hhit
      have := (spacedHits hg hp e he b0 b1 b2 j (p + 2 - i) (by omega) (by omega)).mp hhit
      rcases this with e | ⟨_, e⟩ | ⟨_, e⟩ <;> omega

#print axioms resetWord
#print axioms rowVanish

/-- The GF(2) bottom-level coefficient functional of `SPACED.md` for residue group `R` mod `g`.
A tail state `z = 3 + R + q * g` contributes `true` iff `q % 3 ≠ 2`. -/
def bottomTest (g R : Nat) : Row :=
  fun z => decide (3 ≤ z ∧ (z - 3) % g = R ∧ ((z - 3) / g) % 3 ≠ 2)

/-- Second coordinate test of `SPACED.md`: for any `4 ≤ k ≤ p + 2` and any residue
group `R < g` whose bottom `3 + R` lies strictly below `k - 1`, `bottomTest g R`
vanishes on `R_k b` (since every generator `R_i`, `i ≥ k - 1`, has either 0, 2, or 3
entries in group `R`, with levels `{1, 0}` in the 2-entry case). -/
theorem bottomVanish (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (hg : 4 ≤ g) (hp : 2 * g + 1 ≤ p)
    (e : Nat) (he : e = 1 ∨ e = 2)
    (b0 : b 0 = p + 2)
    (b1 : b 1 = if e = 2 then p + 2 - g else p + 2 - 2 * g)
    (b2 : b 2 = if e = 2 then p + 2 - 2 * g else p + 2 - g)
    (k : Nat) (hk4 : 4 ≤ k) (hkT : k ≤ p + 2)
    (R : Nat) (hR : R < g) (hbelow : 3 + R < k - 1) :
    test b (true :: (List.replicate (p + 2 - k) false ++ [true])) (bottomTest g R) = false := by
  let W : Word := true :: (List.replicate (p + 2 - k) false ++ [true])
  apply rowVanish h s no hg hp b0 k hk4 hkT W (by simp [W]; omega)
  · intro t ht
    have eval_t (x : Nat) : eval b (true :: List.replicate t false) x = run (b x) t := by
      change eval b (List.replicate t false) (b x) = run (b x) t
      exact eval_rep_false b t (b x)
    have h0 : eval b (true :: List.replicate t false) 0 = p + 2 - t := by
      rw [eval_t, b0, descend, if_pos (by omega)]
    have h1_val : run (p + 2 - g) t = if t + g + 3 ≤ p + 2 then p + 2 - g - t else (phase (p + 2 - g) + t) % 3 := by
      rw [descend]; by_cases hc : t + g + 3 ≤ p + 2
      · rw [if_pos (by omega), if_pos hc]
      · rw [if_neg (by omega), if_neg hc]
    have h2_val : run (p + 2 - 2 * g) t = if t + 2 * g + 3 ≤ p + 2 then p + 2 - 2 * g - t else (phase (p + 2 - 2 * g) + t) % 3 := by
      rw [descend]; by_cases hc : t + 2 * g + 3 ≤ p + 2
      · rw [if_pos (by omega), if_pos hc]
      · rw [if_neg (by omega), if_neg hc]
    have hbt_lt3 (x : Nat) (hx : x ≤ 2) : bottomTest g R x = false := by
      unfold bottomTest; exact decide_eq_false (by omega)
    let f := bottomTest g R
    have hpair_eq (q : Nat) :
        (decide ((q + 1) % 3 ≠ 2) ^^ decide (q % 3 ≠ 2)) =
        decide ((q + 2) % 3 ≠ 2) := by
      have : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      have ha : (q + 1) % 3 = (q % 3 + 1) % 3 := by omega
      have hc : (q + 2) % 3 = (q % 3 + 2) % 3 := by omega
      rw [ha, hc]
      rcases this with hq | hq | hq <;> simp [hq]
    have hxor_gen (x y z : Bool) :
        (x ^^ y ^^ z) = false ↔ (x ^^ z ^^ y) = false := by
      revert x y z; decide
    suffices hsuff :
        (f (p + 2 - t) ^^ f (run (p + 2 - g) t) ^^ f (run (p + 2 - 2 * g) t)) = false by
      change (f (eval b (true :: List.replicate t false) 0) ^^
              f (eval b (true :: List.replicate t false) 1) ^^
              f (eval b (true :: List.replicate t false) 2)) = false
      rcases he with rfl | rfl
      · have e1 : eval b (true :: List.replicate t false) 1 = run (p + 2 - 2 * g) t := by
          rw [eval_t, b1, if_neg (by omega)]
        have e2 : eval b (true :: List.replicate t false) 2 = run (p + 2 - g) t := by
          rw [eval_t, b2, if_neg (by omega)]
        rw [h0, e1, e2]; exact (hxor_gen _ _ _).mp hsuff
      · have e1 : eval b (true :: List.replicate t false) 1 = run (p + 2 - g) t := by
          rw [eval_t, b1, if_pos rfl]
        have e2 : eval b (true :: List.replicate t false) 2 = run (p + 2 - 2 * g) t := by
          rw [eval_t, b2, if_pos rfl]
        rw [h0, e1, e2]; exact hsuff
    by_cases hfull : t + 2 * g + 3 ≤ p + 2
    · rw [h1_val, h2_val, if_pos (by omega), if_pos hfull]
      let z0 := p + 2 - 2 * g - t
      have hm1 : (p + 2 - g - t - 3) % g = (z0 - 3) % g := by
        rw [show p + 2 - g - t - 3 = (z0 - 3) + 1 * g by unfold z0; omega, Nat.add_mul_mod_self_right]
      have hm2 : (p + 2 - t - 3) % g = (z0 - 3) % g := by
        rw [show p + 2 - t - 3 = (z0 - 3) + 2 * g by unfold z0; omega, Nat.add_mul_mod_self_right]
      have hd1 : (p + 2 - g - t - 3) / g = (z0 - 3) / g + 1 := by
        rw [show p + 2 - g - t - 3 = (z0 - 3) + 1 * g by unfold z0; omega, Nat.add_mul_div_right _ _ (by omega)]
      have hd2 : (p + 2 - t - 3) / g = (z0 - 3) / g + 2 := by
        rw [show p + 2 - t - 3 = (z0 - 3) + 2 * g by unfold z0; omega, Nat.add_mul_div_right _ _ (by omega)]
      by_cases hR0 : (z0 - 3) % g = R
      · have a0 : f z0 = decide (((z0 - 3) / g) % 3 ≠ 2) := by
          simp [f, bottomTest, show 3 ≤ z0 by unfold z0; omega, hR0]
        have a1 : f (p + 2 - g - t) = decide (((z0 - 3) / g + 1) % 3 ≠ 2) := by
          simp [f, bottomTest, show 3 ≤ p + 2 - g - t by omega, hm1, hR0, hd1]
        have a2 : f (p + 2 - t) = decide (((z0 - 3) / g + 2) % 3 ≠ 2) := by
          simp [f, bottomTest, show 3 ≤ p + 2 - t by omega, hm2, hR0, hd2]
        rw [a0, a1, a2]
        have hp := hpair_eq ((z0 - 3) / g)
        rw [← hp]
        exact (show ∀ x y : Bool, (x ^^ y ^^ x ^^ y) = false by decide) _ _
      · have a0 : f z0 = false := by simp [f, bottomTest, hR0]
        have a1 : f (p + 2 - g - t) = false := by simp [f, bottomTest, hm1, hR0]
        have a2 : f (p + 2 - t) = false := by simp [f, bottomTest, hm2, hR0]
        rw [a0, a1, a2]; rfl
    · by_cases hmid : t + g + 3 ≤ p + 2
      · rw [h1_val, h2_val, if_pos hmid, if_neg hfull]
        have a2_zero : f ((phase (p + 2 - 2 * g) + t) % 3) = false := hbt_lt3 _ (by omega)
        rw [a2_zero, Bool.xor_false]
        let z1 := p + 2 - g - t
        have hm2 : (p + 2 - t - 3) % g = (z1 - 3) % g := by
          rw [show p + 2 - t - 3 = (z1 - 3) + 1 * g by unfold z1; omega, Nat.add_mul_mod_self_right]
        have hd2 : (p + 2 - t - 3) / g = (z1 - 3) / g + 1 := by
          rw [show p + 2 - t - 3 = (z1 - 3) + 1 * g by unfold z1; omega, Nat.add_mul_div_right _ _ (by omega)]
        have hq1_zero : (z1 - 3) / g = 0 := by
          apply Nat.div_eq_of_lt; unfold z1; omega
        by_cases hR1 : (z1 - 3) % g = R
        · have a1 : f z1 = true := by
            simp [f, bottomTest, show 3 ≤ z1 by unfold z1; omega, hR1, hq1_zero]
          have a0 : f (p + 2 - t) = true := by
            simp [f, bottomTest, show 3 ≤ p + 2 - t by omega, hm2, hR1, hd2, hq1_zero]
          rw [a0, a1]; rfl
        · have a1 : f z1 = false := by simp [f, bottomTest, hR1]
          have a0 : f (p + 2 - t) = false := by simp [f, bottomTest, hm2, hR1]
          rw [a0, a1]; rfl
      · rw [h1_val, h2_val, if_neg hmid, if_neg hfull]
        have c1 : f ((phase (p + 2 - g) + t) % 3) = false := hbt_lt3 _ (by omega)
        have c2 : f ((phase (p + 2 - 2 * g) + t) % 3) = false := hbt_lt3 _ (by omega)
        rw [c1, c2, Bool.xor_false, Bool.xor_false]
        have hlt_R : (p + 2 - t - 3) ≠ R := by omega
        have hdiv0 : (p + 2 - t - 3) / g = 0 := Nat.div_eq_of_lt (by omega)
        have hmod : (p + 2 - t - 3) % g = p + 2 - t - 3 := Nat.mod_eq_of_lt (by omega)
        simp [f, bottomTest, hmod, hlt_R]
  · intro x hx; unfold bottomTest; exact decide_eq_false (by omega)
  · intro i hi
    constructor
    · exact (spacedHits hg hp e he b0 b1 b2 i (p + 2 - i) (by omega) (by omega)).mpr (Or.inl rfl)
    · intro j hj hjle hhit
      have := (spacedHits hg hp e he b0 b1 b2 j (p + 2 - i) (by omega) (by omega)).mp hhit
      rcases this with e' | ⟨_, e'⟩ | ⟨_, e'⟩ <;> omega

/-- Solo-tail corollary of `bottomVanish`: if `R_k b` has exactly one tail entry
`z = 3 + R + q * g` in group `R` (with `3 + R < k - 1`), then `q % 3 = 2`. -/
theorem soloBottom (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (hg : 4 ≤ g) (hp : 2 * g + 1 ≤ p)
    (e : Nat) (he : e = 1 ∨ e = 2)
    (b0 : b 0 = p + 2)
    (b1 : b 1 = if e = 2 then p + 2 - g else p + 2 - 2 * g)
    (b2 : b 2 = if e = 2 then p + 2 - 2 * g else p + 2 - g)
    (k : Nat) (hk4 : 4 ≤ k) (hkT : k ≤ p + 2)
    (R : Nat) (hR : R < g) (hbelow : 3 + R < k - 1)
    (i : Nat) (hi : i < 3)
    (hmem : 3 ≤ eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) i ∧
            (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) i - 3) % g = R)
    (huniq : ∀ j < 3, j ≠ i →
      ¬(3 ≤ eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) j ∧
        (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) j - 3) % g = R)) :
    ((eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) i - 3) / g) % 3 = 2 := by
  have hv := bottomVanish h s no hg hp e he b0 b1 b2 k hk4 hkT R hR hbelow
  have hother (j : Nat) (hj : j < 3) (hne : j ≠ i) :
      bottomTest g R (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) j) = false := by
    unfold bottomTest
    apply decide_eq_false
    intro ⟨h1, h2, _⟩
    exact huniq j hj hne ⟨h1, h2⟩
  have hself :
      bottomTest g R (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) i) = false := by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    unfold test at hv
    rcases this with rfl | rfl | rfl
    · rw [hother 1 (by decide) (by decide), hother 2 (by decide) (by decide)] at hv
      simpa using hv
    · rw [hother 0 (by decide) (by decide), hother 2 (by decide) (by decide)] at hv
      simpa using hv
    · rw [hother 0 (by decide) (by decide), hother 1 (by decide) (by decide)] at hv
      simpa using hv
  unfold bottomTest at hself
  apply Classical.byContradiction
  intro hne
  have : decide (3 ≤ eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) i ∧
      (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) i - 3) % g = R ∧
      ((eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) i - 3) / g) % 3 ≠ 2) = true :=
    decide_eq_true ⟨hmem.1, hmem.2, hne⟩
  rw [this] at hself; contradiction

private theorem q_cases_of_eq (g e R Q R' Q' : Nat)
    (hg : 4 ≤ g) (he : e = 1 ∨ e = 2) (hR : R < g) (hR' : R' < g)
    (hT : 3 + R + Q * g - e = 3 + R' + Q' * g) :
    (Q' = Q ∧ R' + e = R) ∨ (Q' + 1 = Q ∧ R' + e = R + g) := by
  have hge : e ≤ 3 + R + Q * g := by omega
  have hmul : R + Q * g = R' + e + Q' * g := by omega
  by_cases hlt : R < e
  · right
    have hQpos : 1 ≤ Q := by
      apply Classical.byContradiction
      intro h0
      have : Q = 0 := by omega
      subst Q; simp at hmul; omega
    have hdiv : (R + Q * g) / g = (R' + e + Q' * g) / g := congrArg (· / g) hmul
    rw [Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt hR] at hdiv
    have hre_lt : R' + e < 2 * g := by omega
    have hdiv_r : (R' + e) / g = 0 ∨ (R' + e) / g = 1 := by
      by_cases h1 : R' + e < g
      · left; exact Nat.div_eq_of_lt h1
      · right
        rw [show R' + e = (R' + e - g) + 1 * g by omega,
            Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
    rcases hdiv_r with h0 | h1
    · rw [h0] at hdiv
      have : Q' = Q := by omega
      subst Q'; omega
    · rw [h1] at hdiv
      have hQ' : Q' + 1 = Q := by omega
      have hmul' : Q * g = Q' * g + g := by rw [← hQ', Nat.add_mul, Nat.one_mul]
      exact ⟨hQ', by omega⟩
  · left
    have hdiv : (R + Q * g) / g = (R' + e + Q' * g) / g := congrArg (· / g) hmul
    rw [Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt hR] at hdiv
    have hre_lt : R' + e < 2 * g := by omega
    have hdiv_r : (R' + e) / g = 0 ∨ (R' + e) / g = 1 := by
      by_cases h1 : R' + e < g
      · left; exact Nat.div_eq_of_lt h1
      · right
        rw [show R' + e = (R' + e - g) + 1 * g by omega,
            Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
    rcases hdiv_r with h0 | h1
    · rw [h0] at hdiv
      have hQ' : Q' = Q := by omega
      exact ⟨hQ', by subst Q'; omega⟩
    · rw [h1] at hdiv
      have hQ' : Q = Q' + 1 := by omega
      have hmul' : Q * g = Q' * g + g := by rw [hQ', Nat.add_mul, Nat.one_mul]
      omega

/-- Arithmetic contradiction for `r ≥ 4` in `SPACED.md`:
comparing the solo-tail condition `(Q - h) % 3 = 2` in group `A` with the omitted-class
condition `(Q' - h + e) % 3 = 2` in group `B` forces `e = 1`, `Q' = Q - 1`, and `R = 0`. -/
theorem arith_mid (g e R Q R' Q' h : Nat)
    (hg : 4 ≤ g) (he : e = 1 ∨ e = 2) (hR : R < g) (hR' : R' < g)
    (hT : 3 + R + Q * g - e = 3 + R' + Q' * g)
    (hA : (Q + 3 - h % 3) % 3 = 2)
    (hB : (Q' + e + 3 - h % 3) % 3 = 2) :
    e = 1 ∧ Q' + 1 = Q ∧ R = 0 := by
  have hQ_cases := q_cases_of_eq g e R Q R' Q' hg he hR hR' hT
  rcases hQ_cases with ⟨hqe, _⟩ | ⟨hqe, hre⟩
  · subst hqe; rcases he with rfl | rfl <;> omega
  · rcases he with rfl | rfl
    · exact ⟨rfl, hqe, by omega⟩
    · omega

/-- Boundary exclusion matching `SPACED.md` (`r = 3`):
under the two bottom conditions (`R = g - 1 ∨ (Q + 3 - e) % 3 = 2` and
`R' = g - 1 ∨ Q' % 3 = 2`), both `R % 3 ≠ p % 3` and `R' % 3 ≠ p % 3`
where `p = 1 + R + Q * g`. -/
theorem arith_boundary_mod3 (g e R Q R' Q' : Nat)
    (hg : 4 ≤ g) (hr : g % 3 = 1) (he : e = 1 ∨ e = 2)
    (hR : R < g) (hR' : R' < g)
    (hT : 3 + R + Q * g - e = 3 + R' + Q' * g)
    (hA : R = g - 1 ∨ (Q + 3 - e) % 3 = 2)
    (hB : R' = g - 1 ∨ Q' % 3 = 2) :
    R ≠ (1 + R + Q * g) % 3 ∧ R' ≠ (1 + R + Q * g) % 3 := by
  have hQ_cases := q_cases_of_eq g e R Q R' Q' hg he hR hR' hT
  have hgmod : (1 + R + Q * g) % 3 = (1 + R + Q) % 3 := by
    have : (Q * g) % 3 = Q % 3 := by
      rw [Nat.mul_mod, hr, Nat.mul_one, Nat.mod_mod]
    omega
  rw [hgmod]
  constructor <;> rcases he with rfl | rfl <;> rcases hQ_cases with ⟨hqe, hre⟩ | ⟨hqe, hre⟩ <;>
    rcases hA with rfl | hA <;> rcases hB with rfl | hB <;> omega

#print axioms bottomVanish
#print axioms soloBottom
#print axioms arith_mid
#print axioms arith_boundary_mod3


/-- In a residue group modulo `g` with `g % 3 = 1`, any two tail states with the same
level class mod 3 have the same phase mod 3. -/
theorem phase_eq_of_same_class (hr : g % 3 = 1) {z1 z2 : Nat}
    (h1 : 3 ≤ z1) (h2 : 3 ≤ z2)
    (hmod : (z1 - 3) % g = (z2 - 3) % g)
    (hcls : ((z1 - 3) / g) % 3 = ((z2 - 3) / g) % 3) :
    phase z1 = phase z2 := by
  have hd1 : z1 - 3 = ((z1 - 3) / g) * g + (z1 - 3) % g := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod (z1 - 3) g).symm
  have hd2 : z2 - 3 = ((z2 - 3) / g) * g + (z2 - 3) % g := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod (z2 - 3) g).symm
  have hm1 : (((z1 - 3) / g) * g) % 3 = ((z1 - 3) / g) % 3 := by
    rw [Nat.mul_mod, hr, Nat.mul_one, Nat.mod_mod]
  have hm2 : (((z2 - 3) / g) * g) % 3 = ((z2 - 3) / g) % 3 := by
    rw [Nat.mul_mod, hr, Nat.mul_one, Nat.mod_mod]
  have hzmod : z1 % 3 = z2 % 3 := by omega
  rw [ph_ge3 h1, ph_ge3 h2]; omega

/-- From `groupClassEq`: for any full row `R_k b` (`2*g + 4 ≤ k ≤ p + 2`) whose three
entries have pairwise distinct phases, if one entry lies in residue group `B`, then
ALL THREE entries lie in group `B` (with distinct level classes mod 3). -/
theorem triple_group_closed (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (hg : 4 ≤ g) (hr : g % 3 = 1) (hp : 2 * g + 1 ≤ p)
    (e : Nat) (he : e = 1 ∨ e = 2)
    (b0 : b 0 = p + 2)
    (b1 : b 1 = if e = 2 then p + 2 - g else p + 2 - 2 * g)
    (b2 : b 2 = if e = 2 then p + 2 - 2 * g else p + 2 - g)
    (k : Nat) (hk : 2 * g + 4 ≤ k) (hkT : k ≤ p + 2)
    (hdist : ∀ i j, i < 3 → j < 3 → i ≠ j →
      phase (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) i) ≠
      phase (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) j))
    (B : Nat) (i0 : Nat) (hi0 : i0 < 3)
    (hmem : 3 ≤ eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) i0 ∧
            (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) i0 - 3) % g = B) :
    ∀ j < 3,
      3 ≤ eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) j ∧
      (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) j - 3) % g = B := by
  let W : Word := true :: (List.replicate (p + 2 - k) false ++ [true])
  let z := eval b W
  let c0 := ((z i0 - 3) / g) % 3
  let c1 := (c0 + 1) % 3
  let c2 := (c0 + 2) % 3
  have hc0 : c0 < 3 := by omega
  have hc1 : c1 < 3 := by omega
  have hc2 : c2 < 3 := by omega
  have h1 := groupClassEq h s no hg hp e he b0 b1 b2 k hk hkT B c0 c1 hc0 hc1
  have h2 := groupClassEq h s no hg hp e he b0 b1 b2 k hk hkT B c0 c2 hc0 hc2
  have hval_i0 (ca cb : Nat) (hca : ca = c0) (hcb : cb ≠ c0) :
      ((decide (3 ≤ z i0 ∧ (z i0 - 3) % g = B) && decide (((z i0 - 3) / g) % 3 = ca)) ^^
       (decide (3 ≤ z i0 ∧ (z i0 - 3) % g = B) && decide (((z i0 - 3) / g) % 3 = cb))) = true := by
    have hok : decide (3 ≤ z i0 ∧ (z i0 - 3) % g = B) = true := decide_eq_true hmem
    have hA : decide (((z i0 - 3) / g) % 3 = ca) = true := decide_eq_true (by rw [hca])
    have hB : decide (((z i0 - 3) / g) % 3 = cb) = false := decide_eq_false (by intro eq; exact hcb eq.symm)
    rw [hok, hA, hB]; rfl
  have hno_c0 (j : Nat) (hj : j < 3) (hne : j ≠ i0)
      (hjm : 3 ≤ z j ∧ (z j - 3) % g = B) : ((z j - 3) / g) % 3 ≠ c0 := by
    intro hcls
    exact hdist j i0 hj hi0 hne (phase_eq_of_same_class hr hjm.1 hmem.1 (by rw [hjm.2, hmem.2]) hcls)
  -- Since the XOR over all three indices is `false` and `i0` contributes `true` for `(c0, c1)`,
  -- some `j1 ≠ i0` must lie in group `B` with class `c1`.
  have hpick (cb : Nat) (hcb_ne : cb ≠ c0) (hcb_lt : cb < 3)
      (heq : test b W (fun y =>
        let ok := decide (3 ≤ y ∧ (y - 3) % g = B)
        (ok && decide (((y - 3) / g) % 3 = c0)) ^^
        (ok && decide (((y - 3) / g) % 3 = cb))) = false) :
      ∃ j < 3, j ≠ i0 ∧ (3 ≤ z j ∧ (z j - 3) % g = B) ∧ ((z j - 3) / g) % 3 = cb := by
    let gfun (y : Nat) : Bool :=
      let ok := decide (3 ≤ y ∧ (y - 3) % g = B)
      (ok && decide (((y - 3) / g) % 3 = c0)) ^^
      (ok && decide (((y - 3) / g) % 3 = cb))
    have hi0_t : gfun (z i0) = true := hval_i0 c0 cb rfl hcb_ne
    have hsum : (gfun (z 0) ^^ gfun (z 1) ^^ gfun (z 2)) = false := heq
    have hor : ∃ j < 3, j ≠ i0 ∧ gfun (z j) = true := by
      have : i0 = 0 ∨ i0 = 1 ∨ i0 = 2 := by omega
      rcases this with rfl | rfl | rfl
      · rw [hi0_t] at hsum
        cases q1 : gfun (z 1) <;> cases q2 : gfun (z 2)
        · simp [q1, q2] at hsum
        · exact ⟨2, by decide, by decide, q2⟩
        · exact ⟨1, by decide, by decide, q1⟩
        · exact ⟨1, by decide, by decide, q1⟩
      · rw [hi0_t] at hsum
        cases q0 : gfun (z 0) <;> cases q2 : gfun (z 2)
        · simp [q0, q2] at hsum
        · exact ⟨2, by decide, by decide, q2⟩
        · exact ⟨0, by decide, by decide, q0⟩
        · exact ⟨0, by decide, by decide, q0⟩
      · rw [hi0_t] at hsum
        cases q0 : gfun (z 0) <;> cases q1 : gfun (z 1)
        · simp [q0, q1] at hsum
        · exact ⟨1, by decide, by decide, q1⟩
        · exact ⟨0, by decide, by decide, q0⟩
        · exact ⟨0, by decide, by decide, q0⟩
    obtain ⟨j, hj, hne, hgt⟩ := hor
    have hjm : 3 ≤ z j ∧ (z j - 3) % g = B := by
      apply Classical.byContradiction
      intro hno
      have : decide (3 ≤ z j ∧ (z j - 3) % g = B) = false := decide_eq_false hno
      dsimp only [gfun] at hgt; rw [this] at hgt; simp at hgt
    have hnc0 : ((z j - 3) / g) % 3 ≠ c0 := hno_c0 j hj hne hjm
    have hcb_eq : ((z j - 3) / g) % 3 = cb := by
      have hok : decide (3 ≤ z j ∧ (z j - 3) % g = B) = true := decide_eq_true hjm
      have hf0 : decide (((z j - 3) / g) % 3 = c0) = false := decide_eq_false hnc0
      unfold gfun at hgt
      simp [hok, hf0] at hgt
      exact hgt
    exact ⟨j, hj, hne, hjm, hcb_eq⟩
  obtain ⟨j1, hj1, hne1, hm1, hcl1⟩ := hpick c1 (by omega) hc1 h1
  obtain ⟨j2, hj2, hne2, hm2, hcl2⟩ := hpick c2 (by omega) hc2 h2
  have h12 : j1 ≠ j2 := by
    intro eq; subst eq; omega
  intro j hj
  have : j = i0 ∨ j = j1 ∨ j = j2 := by omega
  rcases this with rfl | rfl | rfl
  · exact hmem
  · exact hm1
  · exact hm2

/-- Propagation step of `SPACED.md`: if `b (k)` lies in group `B` for some full row
`R_k b` (`2*g + 4 ≤ k ≤ p + 2`), then both `b (k - g)` and `b (k - 2*g)` also lie in `B`. -/
theorem step_group_down (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (hg : 4 ≤ g) (hr : g % 3 = 1) (hp : 2 * g + 1 ≤ p)
    (e : Nat) (he : e = 1 ∨ e = 2)
    (b0 : b 0 = p + 2)
    (b1 : b 1 = if e = 2 then p + 2 - g else p + 2 - 2 * g)
    (b2 : b 2 = if e = 2 then p + 2 - 2 * g else p + 2 - g)
    (k : Nat) (hk : 2 * g + 4 ≤ k) (hkT : k ≤ p + 2)
    (hdist : ∀ i j, i < 3 → j < 3 → i ≠ j →
      phase (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) i) ≠
      phase (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) j))
    (B : Nat) (hB : 3 ≤ b k ∧ (b k - 3) % g = B) :
    (3 ≤ b (k - g) ∧ (b (k - g) - 3) % g = B) ∧
    (3 ≤ b (k - 2 * g) ∧ (b (k - 2 * g) - 3) % g = B) := by
  let W : Word := true :: (List.replicate (p + 2 - k) false ++ [true])
  have evalW (i : Nat) : eval b W i = b (run (b i) (p + 2 - k)) := by
    change eval b (List.replicate (p + 2 - k) false ++ [true]) (b i) = _
    rw [app, eval_rep_false]; rfl
  have e0 : eval b W 0 = b k := by
    rw [evalW, b0, descend, if_pos (by omega)]; congr 1; omega
  have hmem0 : 3 ≤ eval b W 0 ∧ (eval b W 0 - 3) % g = B := by rw [e0]; exact hB
  have hall := triple_group_closed h s no hg hr hp e he b0 b1 b2 k hk hkT hdist B 0 (by decide) hmem0
  rcases he with rfl | rfl
  · have e1 : eval b W 1 = b (k - 2 * g) := by
      rw [evalW, b1, if_neg (by omega), descend, if_pos (by omega)]; congr 1; omega
    have e2 : eval b W 2 = b (k - g) := by
      rw [evalW, b2, if_neg (by omega), descend, if_pos (by omega)]; congr 1; omega
    exact ⟨by rw [← e2]; exact hall 2 (by decide), by rw [← e1]; exact hall 1 (by decide)⟩
  · have e1 : eval b W 1 = b (k - g) := by
      rw [evalW, b1, if_pos rfl, descend, if_pos (by omega)]; congr 1; omega
    have e2 : eval b W 2 = b (k - 2 * g) := by
      rw [evalW, b2, if_pos rfl, descend, if_pos (by omega)]; congr 1; omega
    exact ⟨by rw [← e1]; exact hall 1 (by decide), by rw [← e2]; exact hall 2 (by decide)⟩

#print axioms phase_eq_of_same_class
#print axioms triple_group_closed
#print axioms step_group_down


/-- Upward/neighbor propagation from a full row `R_k b`: if `b (k - g)` lies in group `B`
for `2*g + 4 ≤ k ≤ p + 2`, then both `b k` and `b (k - 2*g)` also lie in `B`. -/
theorem step_group_from_mid (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (hg : 4 ≤ g) (hr : g % 3 = 1) (hp : 2 * g + 1 ≤ p)
    (e : Nat) (he : e = 1 ∨ e = 2)
    (b0 : b 0 = p + 2)
    (b1 : b 1 = if e = 2 then p + 2 - g else p + 2 - 2 * g)
    (b2 : b 2 = if e = 2 then p + 2 - 2 * g else p + 2 - g)
    (k : Nat) (hk : 2 * g + 4 ≤ k) (hkT : k ≤ p + 2)
    (hdist : ∀ i j, i < 3 → j < 3 → i ≠ j →
      phase (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) i) ≠
      phase (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) j))
    (B : Nat) (hB : 3 ≤ b (k - g) ∧ (b (k - g) - 3) % g = B) :
    (3 ≤ b k ∧ (b k - 3) % g = B) ∧
    (3 ≤ b (k - 2 * g) ∧ (b (k - 2 * g) - 3) % g = B) := by
  let W : Word := true :: (List.replicate (p + 2 - k) false ++ [true])
  have evalW (i : Nat) : eval b W i = b (run (b i) (p + 2 - k)) := by
    change eval b (List.replicate (p + 2 - k) false ++ [true]) (b i) = _
    rw [app, eval_rep_false]; rfl
  have e0 : eval b W 0 = b k := by
    rw [evalW, b0, descend, if_pos (by omega)]; congr 1; omega
  rcases he with rfl | rfl
  · have e1 : eval b W 1 = b (k - 2 * g) := by
      rw [evalW, b1, if_neg (by omega), descend, if_pos (by omega)]; congr 1; omega
    have e2 : eval b W 2 = b (k - g) := by
      rw [evalW, b2, if_neg (by omega), descend, if_pos (by omega)]; congr 1; omega
    have hall := triple_group_closed h s no hg hr hp 1 (Or.inl rfl) b0 b1 b2 k hk hkT hdist B 2
      (by decide) (by rw [e2]; exact hB)
    exact ⟨by rw [← e0]; exact hall 0 (by decide), by rw [← e1]; exact hall 1 (by decide)⟩
  · have e1 : eval b W 1 = b (k - g) := by
      rw [evalW, b1, if_pos rfl, descend, if_pos (by omega)]; congr 1; omega
    have e2 : eval b W 2 = b (k - 2 * g) := by
      rw [evalW, b2, if_pos rfl, descend, if_pos (by omega)]; congr 1; omega
    have hall := triple_group_closed h s no hg hr hp 2 (Or.inr rfl) b0 b1 b2 k hk hkT hdist B 1
      (by decide) (by rw [e1]; exact hB)
    exact ⟨by rw [← e0]; exact hall 0 (by decide), by rw [← e2]; exact hall 2 (by decide)⟩

/-- Residue-chain downward induction (`SPACED.md`): for any `4 ≤ r` and `m : Nat`
with `r + m * g ≤ p + 2` and `r + 2 * g ≤ p + 2`, if `b (r + m * g)` lies in residue
group `B` (and every full row in the chain has pairwise distinct phases), then both
`b r` and `b (r + g)` lie in residue group `B`. -/
theorem chain_down (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (hg : 4 ≤ g) (hr : g % 3 = 1) (hp : 2 * g + 1 ≤ p)
    (e : Nat) (he : e = 1 ∨ e = 2)
    (b0 : b 0 = p + 2)
    (b1 : b 1 = if e = 2 then p + 2 - g else p + 2 - 2 * g)
    (b2 : b 2 = if e = 2 then p + 2 - 2 * g else p + 2 - g)
    (r : Nat) (hr4 : 4 ≤ r) (hr2 : r + 2 * g ≤ p + 2)
    (hdist : ∀ k, 2 * g + 4 ≤ k → k ≤ p + 2 →
      ∀ i j, i < 3 → j < 3 → i ≠ j →
        phase (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) i) ≠
        phase (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) j))
    (B : Nat) :
    ∀ m, r + m * g ≤ p + 2 →
      (3 ≤ b (r + m * g) ∧ (b (r + m * g) - 3) % g = B) →
      (3 ≤ b r ∧ (b r - 3) % g = B) ∧ (3 ≤ b (r + g) ∧ (b (r + g) - 3) % g = B) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hB
    match m with
    | 0 =>
      have hk_ge : 2 * g + 4 ≤ r + 2 * g := by omega
      have hsub2 : r + 2 * g - 2 * g = r := by omega
      have hsub1 : r + 2 * g - g = r + g := by omega
      let W : Word := true :: (List.replicate (p + 2 - (r + 2 * g)) false ++ [true])
      have evalW (i : Nat) : eval b W i = b (run (b i) (p + 2 - (r + 2 * g))) := by
        change eval b (List.replicate (p + 2 - (r + 2 * g)) false ++ [true]) (b i) = _
        rw [app, eval_rep_false]; rfl
      have hB0 : 3 ≤ b r ∧ (b r - 3) % g = B := by simpa using hB
      rcases he with rfl | rfl
      · have e1 : eval b W 1 = b r := by
          rw [evalW, b1, if_neg (by omega), descend, if_pos (by omega)]; congr 1; omega
        have e2 : eval b W 2 = b (r + g) := by
          rw [evalW, b2, if_neg (by omega), descend, if_pos (by omega)]; congr 1; omega
        have hall := triple_group_closed h s no hg hr hp 1 (Or.inl rfl) b0 b1 b2
          (r + 2 * g) hk_ge hr2 (hdist _ hk_ge hr2) B 1 (by decide) (by rw [e1]; exact hB0)
        exact ⟨hB0, by rw [← e2]; exact hall 2 (by decide)⟩
      · have e1 : eval b W 1 = b (r + g) := by
          rw [evalW, b1, if_pos rfl, descend, if_pos (by omega)]; congr 1; omega
        have e2 : eval b W 2 = b r := by
          rw [evalW, b2, if_pos rfl, descend, if_pos (by omega)]; congr 1; omega
        have hall := triple_group_closed h s no hg hr hp 2 (Or.inr rfl) b0 b1 b2
          (r + 2 * g) hk_ge hr2 (hdist _ hk_ge hr2) B 2 (by decide) (by rw [e2]; exact hB0)
        exact ⟨hB0, by rw [← e1]; exact hall 1 (by decide)⟩
    | 1 =>
      have hk_ge : 2 * g + 4 ≤ r + 2 * g := by omega
      have hB1 : 3 ≤ b (r + 2 * g - g) ∧ (b (r + 2 * g - g) - 3) % g = B := by
        rw [show r + 2 * g - g = r + g by omega]
        simpa [Nat.one_mul] using hB
      have ⟨_, hlow⟩ := step_group_from_mid h s no hg hr hp e he b0 b1 b2
        (r + 2 * g) hk_ge hr2 (hdist _ hk_ge hr2) B hB1
      rw [show r + 2 * g - 2 * g = r by omega] at hlow
      exact ⟨hlow, by simpa [Nat.one_mul] using hB⟩
    | m' + 2 =>
      have hk_ge : 2 * g + 4 ≤ r + (m' + 2) * g := by
        have : (m' + 2) * g = m' * g + 2 * g := by rw [Nat.add_mul]
        omega
      have ⟨h1, _⟩ := step_group_down h s no hg hr hp e he b0 b1 b2
        (r + (m' + 2) * g) hk_ge hm (hdist _ hk_ge hm) B hB
      have heq : r + (m' + 2) * g - g = r + (m' + 1) * g := by
        have : (m' + 2) * g = (m' + 1) * g + g := by rw [show m' + 2 = (m' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega
      rw [heq] at h1
      exact ih (m' + 1) (by omega) (by omega) h1

#print axioms step_group_from_mid
#print axioms chain_down


/-- Combining `chain_down` with `soloBottom` for `SPACED.md` (`4 ≤ r ≤ g + 2`,
`r + 2*g ≤ p + 2`): if `b (r + m * g) = p + 2 - e` (group `B`) and `W = p + 2 - h * g`
is the cycle-branch image in `R_(r + g) b` (group `A = (p - 1) % g`), then `W` sits alone
in group `A`, so `soloBottom` forces `((W - 3) / g) % 3 = 2`. -/
theorem mid_A_solo (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (hg : 4 ≤ g) (hr : g % 3 = 1) (hp : 2 * g + 1 ≤ p)
    (e : Nat) (he : e = 1 ∨ e = 2)
    (b0 : b 0 = p + 2)
    (b1 : b 1 = if e = 2 then p + 2 - g else p + 2 - 2 * g)
    (b2 : b 2 = if e = 2 then p + 2 - 2 * g else p + 2 - g)
    (r : Nat) (hr4 : 4 ≤ r) (hr2 : r + 2 * g ≤ p + 2)
    (hdist : ∀ k, 2 * g + 4 ≤ k → k ≤ p + 2 →
      ∀ i j, i < 3 → j < 3 → i ≠ j →
        phase (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) i) ≠
        phase (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) j))
    (m : Nat) (hm : r + m * g ≤ p + 2)
    (hhit : b (r + m * g) = p + 2 - e)
    (hW_idx : Nat) (hW_lt : hW_idx < 3)
    (hW_eq : eval b (true :: (List.replicate (p + 2 - (r + g)) false ++ [true])) hW_idx =
             p + 2 - (if hW_idx = 0 then 0 else if hW_idx = 1 then g else 2 * g))
    (hW_ne0 : hW_idx ≠ 0)
    (hW_cycle : if e = 2 then hW_idx = 2 else hW_idx = 1) :
    ((eval b (true :: (List.replicate (p + 2 - (r + g)) false ++ [true])) hW_idx - 3) / g) % 3 = 2 := by
  let A := (p + 2 - 3) % g
  let B := (p + 2 - e - 3) % g
  have hAB : A ≠ B := by
    intro heq
    have hd : (p + 2 - e - 3) + e = p + 2 - 3 := by omega
    have hm1 : ((p + 2 - e - 3) + e) % g = (p + 2 - 3) % g := congrArg (· % g) hd
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : e < g)] at hm1
    change (B + e) % g = A at hm1
    rw [← heq] at hm1
    have hA_lt : A < g := Nat.mod_lt _ (by omega)
    by_cases hlt : A + e < g
    · rw [Nat.mod_eq_of_lt hlt] at hm1; omega
    · rw [show A + e = (A + e - g) + 1 * g by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hm1
      omega
  have hB_hit : 3 ≤ b (r + m * g) ∧ (b (r + m * g) - 3) % g = B := by
    rw [hhit]; exact ⟨by omega, rfl⟩
  have ⟨hbr, hbrg⟩ := chain_down h s no hg hr hp e he b0 b1 b2 r hr4 hr2 hdist B m hm hB_hit
  let Wrow : Word := true :: (List.replicate (p + 2 - (r + g)) false ++ [true])
  have evalW (i : Nat) : eval b Wrow i = b (run (b i) (p + 2 - (r + g))) := by
    change eval b (List.replicate (p + 2 - (r + g)) false ++ [true]) (b i) = _
    rw [app, eval_rep_false]; rfl
  have h0_eq : eval b Wrow 0 = b (r + g) := by
    rw [evalW, b0, descend, if_pos (by omega)]; congr 1; omega
  have hother_eq :
      eval b Wrow (if e = 2 then 1 else 2) = b r := by
    rcases he with rfl | rfl
    · simp; rw [evalW, b2, if_neg (by omega), descend, if_pos (by omega)]; congr 1; omega
    · simp; rw [evalW, b1, if_pos rfl, descend, if_pos (by omega)]; congr 1; omega
  have hW_memA : 3 ≤ eval b Wrow hW_idx ∧ (eval b Wrow hW_idx - 3) % g = A := by
    rw [hW_eq]
    constructor
    · (repeat' split) <;> omega
    · unfold A
      by_cases h1 : hW_idx = 1
      · simp only [h1, show (1 = 0) = False from by decide, ↓reduceIte]
        rw [show p + 2 - 3 = (p + 2 - g - 3) + 1 * g by omega, Nat.add_mul_mod_self_right]
      · simp only [hW_ne0, h1, ↓reduceIte]
        rw [show p + 2 - 3 = (p + 2 - 2 * g - 3) + 2 * g by omega, Nat.add_mul_mod_self_right]
  have hbelow : 3 + A < r + g - 1 := by
    have : A < g := Nat.mod_lt _ (by omega)
    omega
  apply soloBottom h s no hg hp e he b0 b1 b2 (r + g) (by omega) (by omega) A
    (Nat.mod_lt _ (by omega)) hbelow hW_idx hW_lt hW_memA
  intro j hj hne ⟨_, hjm⟩
  have hj_cases : j = 0 ∨ j = (if e = 2 then 1 else 2) := by
    rcases he with rfl | rfl <;> simp at hW_cycle ⊢ <;> omega
  rcases hj_cases with rfl | rfl
  · rw [h0_eq] at hjm; exact hAB (hjm.symm.trans hbrg.2)
  · rw [hother_eq] at hjm; exact hAB (hjm.symm.trans hbr.2)

/-- Complete `SPACED.md` arithmetic exclusion for `r = 3`:
if both bottom conditions hold for `T = 3 + R + Q*g` and `T - e = 3 + R' + Q'*g`,
then neither `T - p % 3` nor `j - p % 3` can have residue `3` mod `g`
(for `j` in group `B` with `j ≥ p % 3 + 3`). -/
theorem boundary_excludes_both (g e R Q R' Q' : Nat)
    (hg : 4 ≤ g) (hr : g % 3 = 1) (he : e = 1 ∨ e = 2)
    (hR : R < g) (hR' : R' < g) (hQ : 1 ≤ Q)
    (hT : 3 + R + Q * g - e = 3 + R' + Q' * g)
    (hA : R = g - 1 ∨ (Q + 3 - e) % 3 = 2)
    (hB : R' = g - 1 ∨ Q' % 3 = 2)
    (j : Nat) (hj_in_B : 3 ≤ j ∧ (j - 3) % g = R')
    (hjd : (1 + R + Q * g) % 3 + 3 ≤ j) :
    ((3 + R + Q * g) - (1 + R + Q * g) % 3 - 3) % g ≠ 0 ∧
    (j - (1 + R + Q * g) % 3 - 3) % g ≠ 0 := by
  have ⟨h1, h2⟩ := arith_boundary_mod3 g e R Q R' Q' hg hr he hR hR' hT hA hB
  let d := (1 + R + Q * g) % 3
  have hd_lt : d < 3 := by omega
  constructor
  · intro hzero
    by_cases hle : d ≤ R
    · rw [show (3 + R + Q * g) - d - 3 = (R - d) + Q * g by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hzero
      exact h1 (by omega)
    · obtain ⟨Q1, hQeq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Q ≠ 0)
      have heq : (3 + R + Q * g) - d - 3 = (R + g - d) + Q1 * g := by
        have hQg : Q * g = Q1 * g + g := by
          rw [hQeq, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
        rw [hQg]; omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hzero
      omega
  · intro hzero
    have hj_rep : j - 3 = R' + ((j - 3) / g) * g := by
      have hdm := Nat.div_add_mod (j - 3) g
      rw [hj_in_B.2, Nat.mul_comm] at hdm
      omega
    by_cases hle : d ≤ R'
    · rw [show j - d - 3 = (R' - d) + ((j - 3) / g) * g by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hzero
      exact h2 (by omega)
    · have hq_ne0 : (j - 3) / g ≠ 0 := by
        intro hq0
        rw [hq0, Nat.zero_mul, Nat.add_zero] at hj_rep
        omega
      obtain ⟨q1, hqeq⟩ := Nat.exists_eq_succ_of_ne_zero hq_ne0
      have heq : j - d - 3 = (R' + g - d) + q1 * g := by
        have hqg : ((j - 3) / g) * g = q1 * g + g := by
          rw [hqeq, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
        rw [hqg] at hj_rep; omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hzero
      omega

/-- Final wrapper lemma discharging both `hnoT` and `hnoj` in `Binary.spaced` from
`boundary_excludes_both` (built on `arith_boundary_mod3`), given that any hit
`b (run x (p % 3)) = p + 2 - e` forces `run x (p % 3)` into the boundary residue `r = 3`
(i.e. `(run x (p % 3) - 3) % g = 0`). -/
theorem spaced_discharge_hits {p g : Nat} {b : Nat → Nat}
    (hg : 4 ≤ g) (hr : g % 3 = 1) (hp : 2 * g + 1 ≤ p)
    (e : Nat) (he : e = 1 ∨ e = 2)
    (valid : ∀ i ≤ p + 2, b i ≤ p + 2)
    (b0 : b 0 = p + 2)
    (b1 : b 1 = if e = 2 then p + 2 - g else p + 2 - 2 * g)
    (b2 : b 2 = if e = 2 then p + 2 - 2 * g else p + 2 - g)
    (hf3 : (DoubleJump.phase (b 3) + p) % 3 = 2)
    (hphase2 : ∀ i ≤ p + 2, DoubleJump.phase i = 2 → (DoubleJump.phase (b i) + p) % 3 = e - 1)
    (hA : (p + 2 - 3) % g = g - 1 ∨ ((p + 2 - 3) / g + 3 - e) % 3 = 2)
    (hB : (p + 2 - e - 3) % g = g - 1 ∨ ((p + 2 - e - 3) / g) % 3 = 2)
    (hb3_in_B : 3 ≤ b 3 ∧ (b 3 - 3) % g = (p + 2 - e - 3) % g)
    (hb3_ge : p % 3 + 3 ≤ b 3)
    (hT_forces_r3 : b (DoubleJump.run (p + 2) (p % 3)) = p + 2 - e →
      (DoubleJump.run (p + 2) (p % 3) - 3) % g = 0)
    (hj_forces_r3 : b (DoubleJump.run (b 3) (p % 3)) = p + 2 - e →
      (DoubleJump.run (b 3) (p % 3) - 3) % g = 0) :
    Binary.Upper (p + 3) b := by
  let R := (p + 2 - 3) % g
  let Q := (p + 2 - 3) / g
  let R' := (p + 2 - e - 3) % g
  let Q' := (p + 2 - e - 3) / g
  have hT_eq : 3 + R + Q * g = p + 2 := by
    have hdm := Nat.div_add_mod (p + 2 - 3) g
    rw [Nat.mul_comm] at hdm
    change Q * g + R = p + 2 - 3 at hdm
    omega
  have hTe_eq : 3 + R' + Q' * g = p + 2 - e := by
    have hdm := Nat.div_add_mod (p + 2 - e - 3) g
    rw [Nat.mul_comm] at hdm
    change Q' * g + R' = p + 2 - e - 3 at hdm
    omega
  have hp_eq : 1 + R + Q * g = p := by omega
  have hR_lt : R < g := Nat.mod_lt _ (by omega)
  have hR'_lt : R' < g := Nat.mod_lt _ (by omega)
  have hTe_sub : 3 + R + Q * g - e = 3 + R' + Q' * g := by omega
  have hjd : (1 + R + Q * g) % 3 + 3 ≤ b 3 := by rw [hp_eq]; exact hb3_ge
  have hQ1 : 1 ≤ Q := Nat.div_pos (by omega) (by omega)
  have ⟨hneT, hnej⟩ := boundary_excludes_both g e R Q R' Q' hg hr he hR_lt hR'_lt hQ1 hTe_sub hA hB
    (b 3) hb3_in_B hjd
  rw [hp_eq, hT_eq] at hneT
  rw [hp_eq] at hnej
  have hnoT : b (DoubleJump.run (p + 2) (p % 3)) ≠ p + 2 - e := by
    intro hhit
    have h0 := hT_forces_r3 hhit
    have hrun : DoubleJump.run (p + 2) (p % 3) = p + 2 - p % 3 := by
      rw [descend, if_pos (by omega)]
    rw [hrun] at h0
    exact hneT h0
  have hnoj : b (DoubleJump.run (b 3) (p % 3)) ≠ p + 2 - e := by
    intro hhit
    have h0 := hj_forces_r3 hhit
    have hrun : DoubleJump.run (b 3) (p % 3) = b 3 - p % 3 := by
      rw [descend, if_pos (by omega)]
    rw [hrun] at h0
    exact hnej h0
  exact Binary.transfer ⟨_, _, Spaced.resetWord hg hr hp e he valid b0 b1 b2 hf3 hphase2 hnoT hnoj⟩

#print axioms mid_A_solo
#print axioms boundary_excludes_both
#print axioms spaced_discharge_hits

/-- Combining `mid_A_solo` and `arith_mid` for `SPACED.md` (`4 ≤ r ≤ g + 2`,
`r + 2*g ≤ p + 2`): if `b (r + m * g) = p + 2 - e` (group `B`), the cycle-branch
image `W = p + 2 - h_step * g` lies in `R_(r + g) b` (group `A = (p - 1) % g`), and
the omitted level class in group `B` satisfies `(Q' + e + 3 - h_step % 3) % 3 = 2`,
then `e = 1`, `Q' + 1 = Q`, and `R = 0` (eliminating `e = 2` and all `R > 0`). -/
theorem mid_forces_e1_R0 (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (hg : 4 ≤ g) (hr : g % 3 = 1) (hp : 2 * g + 1 ≤ p)
    (e : Nat) (he : e = 1 ∨ e = 2)
    (b0 : b 0 = p + 2)
    (b1 : b 1 = if e = 2 then p + 2 - g else p + 2 - 2 * g)
    (b2 : b 2 = if e = 2 then p + 2 - 2 * g else p + 2 - g)
    (r : Nat) (hr4 : 4 ≤ r) (hr2 : r + 2 * g ≤ p + 2)
    (hdist : ∀ k, 2 * g + 4 ≤ k → k ≤ p + 2 →
      ∀ i j, i < 3 → j < 3 → i ≠ j →
        phase (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) i) ≠
        phase (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) j))
    (m : Nat) (hm : r + m * g ≤ p + 2)
    (hhit : b (r + m * g) = p + 2 - e)
    (hW_idx : Nat) (hW_lt : hW_idx < 3)
    (hW_eq : eval b (true :: (List.replicate (p + 2 - (r + g)) false ++ [true])) hW_idx =
             p + 2 - (if hW_idx = 0 then 0 else if hW_idx = 1 then g else 2 * g))
    (hW_ne0 : hW_idx ≠ 0)
    (hW_cycle : if e = 2 then hW_idx = 2 else hW_idx = 1)
    (hB_omitted : ((p + 2 - e - 3) / g + e + 3 -
      (if hW_idx = 0 then 0 else if hW_idx = 1 then 1 else 2) % 3) % 3 = 2) :
    e = 1 ∧ (p + 2 - e - 3) / g + 1 = (p + 2 - 3) / g ∧ (p + 2 - 3) % g = 0 := by
  have hsolo := mid_A_solo h s no hg hr hp e he b0 b1 b2 r hr4 hr2 hdist m hm hhit
    hW_idx hW_lt hW_eq hW_ne0 hW_cycle
  rw [hW_eq] at hsolo
  let R := (p + 2 - 3) % g
  let Q := (p + 2 - 3) / g
  let R' := (p + 2 - e - 3) % g
  let Q' := (p + 2 - e - 3) / g
  let hstep := if hW_idx = 0 then 0 else if hW_idx = 1 then 1 else 2
  have hT_eq : 3 + R + Q * g = p + 2 := by
    have hdm := Nat.div_add_mod (p + 2 - 3) g
    rw [Nat.mul_comm] at hdm
    change Q * g + R = p + 2 - 3 at hdm
    omega
  have hTe_eq : 3 + R' + Q' * g = p + 2 - e := by
    have hdm := Nat.div_add_mod (p + 2 - e - 3) g
    rw [Nat.mul_comm] at hdm
    change Q' * g + R' = p + 2 - e - 3 at hdm
    omega
  have hQ_ge2 : 2 ≤ Q :=
    (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr (by omega)
  have hA : (Q + 3 - hstep % 3) % 3 = 2 := by
    by_cases h1 : hW_idx = 1
    · simp only [h1, show (1 = 0) = False from by decide, ↓reduceIte] at hsolo
      have hhs : hstep = 1 := by simp [hstep, h1]
      have hdiv_eq : (p + 2 - g - 3) / g = Q - 1 := by
        have hsub : p + 2 - g - 3 = R + (Q - 1) * g := by
          have : Q * g = (Q - 1) * g + g := by
            have hq : Q = (Q - 1) + 1 := by omega
            calc Q * g = ((Q - 1) + 1) * g := by rw [← hq]
              _ = (Q - 1) * g + g := by rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [hsub, Nat.add_mul_div_right _ _ (by omega : 0 < g),
            Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
      rw [hdiv_eq] at hsolo
      rw [hhs]
      omega
    · simp only [hW_ne0, h1, ↓reduceIte] at hsolo
      have hhs : hstep = 2 := by simp [hstep, hW_ne0, h1]
      have hdiv_eq : (p + 2 - 2 * g - 3) / g = Q - 2 := by
        have hsub : p + 2 - 2 * g - 3 = R + (Q - 2) * g := by
          have : Q * g = (Q - 2) * g + 2 * g := by
            have hq : Q = (Q - 2) + 2 := by omega
            calc Q * g = ((Q - 2) + 2) * g := by rw [← hq]
              _ = (Q - 2) * g + 2 * g := by rw [Nat.add_mul]
          omega
        rw [hsub, Nat.add_mul_div_right _ _ (by omega : 0 < g),
            Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.zero_add]
      rw [hdiv_eq] at hsolo
      rw [hhs]
      omega
  exact arith_mid g e R Q R' Q' hstep hg he
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by omega) hA hB_omitted

/-- Direct corollary of `mid_forces_e1_R0`: under `e = 2` (direct adjacent-like `201`
spaced case), no mid-level hit `b (r + m * g) = p + 2 - 2` is possible. -/
theorem mid_excludes_e2 (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (hg : 4 ≤ g) (hr : g % 3 = 1) (hp : 2 * g + 1 ≤ p)
    (b0 : b 0 = p + 2) (b1 : b 1 = p + 2 - g) (b2 : b 2 = p + 2 - 2 * g)
    (r : Nat) (hr4 : 4 ≤ r) (hr2 : r + 2 * g ≤ p + 2)
    (hdist : ∀ k, 2 * g + 4 ≤ k → k ≤ p + 2 →
      ∀ i j, i < 3 → j < 3 → i ≠ j →
        phase (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) i) ≠
        phase (eval b (true :: (List.replicate (p + 2 - k) false ++ [true])) j))
    (m : Nat) (hm : r + m * g ≤ p + 2)
    (hW_eq : eval b (true :: (List.replicate (p + 2 - (r + g)) false ++ [true])) 2 = p + 2 - 2 * g)
    (hB_omitted : ((p + 2 - 2 - 3) / g + 2 + 3 - 2 % 3) % 3 = 2) :
    b (r + m * g) ≠ p + 2 - 2 := by
  intro hhit
  have ⟨he1, _, _⟩ := mid_forces_e1_R0 h s no hg hr hp 2 (Or.inr rfl) b0
    (by simpa using b1) (by simpa using b2) r hr4 hr2 hdist m hm hhit
    2 (by decide) (by simpa using hW_eq) (by decide) (by decide) (by simpa using hB_omitted)
  omega

#print axioms mid_forces_e1_R0
#print axioms mid_excludes_e2

end Spaced

theorem Binary.spaced {p g : Nat} {b : Nat → Nat}
    (hg : 4 ≤ g) (hr : g % 3 = 1) (hp : 2 * g + 1 ≤ p)
    (e : Nat) (he : e = 1 ∨ e = 2)
    (valid : ∀ i ≤ p + 2, b i ≤ p + 2)
    (b0 : b 0 = p + 2)
    (b1 : b 1 = if e = 2 then p + 2 - g else p + 2 - 2 * g)
    (b2 : b 2 = if e = 2 then p + 2 - 2 * g else p + 2 - g)
    (hf3 : (DoubleJump.phase (b 3) + p) % 3 = 2)
    (hphase2 : ∀ i ≤ p + 2, DoubleJump.phase i = 2 → (DoubleJump.phase (b i) + p) % 3 = e - 1)
    (hnoT : b (DoubleJump.run (p + 2) (p % 3)) ≠ p + 2 - e)
    (hnoj : b (DoubleJump.run (b 3) (p % 3)) ≠ p + 2 - e) :
    Binary.Upper (p + 3) b :=
  Binary.transfer ⟨_, _, Spaced.resetWord hg hr hp e he valid b0 b1 b2 hf3 hphase2 hnoT hnoj⟩

#print axioms Binary.spaced
