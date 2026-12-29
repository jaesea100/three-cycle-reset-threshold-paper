import Adjacent
open DoubleJump
namespace Adjacent
variable {p j k m d e : Nat} {b : Nat → Nat}

-- Tiny isolated modular lemmas so `omega` always runs in a minimal context.
private theorem land_self1 (y : Nat) (hy : 3 ≤ y) : run y y % 3 = 1 := by
  rw [land (by omega) hy]; omega

private theorem land_pred0 (x : Nat) (hx : 3 ≤ x) : run x (x - 1) % 3 = 0 := by
  rw [land (by omega) hx]; omega

private theorem land_le0 (x M : Nat) (hx : 3 ≤ x) (hle : x ≤ M) (hmod : x % 3 = M % 3) :
    run x (M - 1) % 3 = 0 := by
  rw [land (by omega) hx]; omega

private theorem land_lowFive (v5 j : Nat) (h5 : 3 ≤ v5) (hsm : v5 + 2 ≤ j) (hj : 5 ≤ j)
    (hmod : v5 % 3 = (j + 2) % 3) : run v5 (j - 4) = 1 := by
  rw [land (by omega) h5]; omega

private theorem fall_diff1 (x y : Nat) (hy : y + 2 ≤ x) (hmod : x % 3 = (y + 1) % 3) :
    run x y % 3 = 1 := by
  have h3 : y + 3 ≤ x := by omega
  rw [fall h3]; omega

private theorem fall_diff0 (x M : Nat) (hM : 1 ≤ M) (hge : M ≤ x) (hmod : M % 3 = (x + 1) % 3) :
    run x (M - 1) % 3 = 0 := by
  have h3 : M - 1 + 3 ≤ x := by omega
  rw [fall h3]; omega

-- Core-only iterate helper (avoids Mathlib's `f^[n]` notation).
def iter (b : Nat → Nat) : Nat → Nat → Nat
| 0, x => x
| n + 1, x => iter b n (b x)

theorem act_rep_zero (b : Nat → Nat) (m d e u : Nat) :
    act b (List.replicate m 0 ++ [d, e]) u = run (b (run (iter b m u) d)) e := by
  induction m generalizing u with
  | zero => simp [act, iter]
  | succ m ih =>
    have hstep : act b (List.replicate (m + 1) 0 ++ [d, e]) u =
        act b (List.replicate m 0 ++ [d, e]) (b (run u 0)) := by
      rw [List.replicate_succ, List.cons_append]
      cases m with
      | zero => rfl
      | succ m => simp [List.replicate_succ, List.cons_append, act]
    rw [hstep, show run u 0 = u from rfl, iter]
    exact ih (b u)

theorem cost_rep_zero (m d e : Nat) :
    (List.replicate m 0 ++ [d, e]).sum = d + e ∧
    (List.replicate m 0 ++ [d, e]).length = m + 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp [List.replicate_succ, List.cons_append, ih.1, ih.2]

theorem iter_bounds (H : Model p j b) (m i : Nat) (hi : i ≤ p + 2) :
    3 ≤ iter b (m + 1) i ∧ iter b (m + 1) i ≤ p + 2 ∧
    iter b (m + 1) i % 3 = (i + (m + 1) * (p + 2)) % 3 := by
  induction m generalizing i with
  | zero =>
    simpa [iter] using H.bounds i hi
  | succ m ih =>
    have ⟨hl, hu, hr⟩ := H.bounds i hi
    have ⟨hl', hu', hr'⟩ := ih (b i) hu
    refine ⟨hl', hu', ?_⟩
    rw [iter, hr']
    have hmul : (m + 1 + 1) * (p + 2) = (m + 1) * (p + 2) + (p + 2) := Nat.succ_mul (m + 1) (p + 2)
    rw [hmul]
    omega

-- Low b(5) exclusion via [p, p-3, j-4, b(b(4)-j+4)-1, p].
private theorem lowFiveAux (H : Model p j b) (no : ¬Goal p b)
    (v4 v5 idx vidx : Nat)
    (ev4 : b 4 = v4) (ev5 : b 5 = v5) (eidx : idx = v4 - j + 4) (evidx : b idx = vidx)
    (lo : j + 1 ≤ v4) (hi : v4 + 3 ≤ p) (small : v5 + 2 ≤ j) :
    v4 + 1 ≤ vidx := by
  have hp := H.size
  have hj := H.low
  have hr := jr H
  have h4 := H.bounds 4 (by omega)
  have h5 := H.bounds 5 (by omega)
  have hidx := H.bounds idx (by omega)
  rw [ev4] at h4
  rw [ev5] at h5
  rw [evidx] at hidx
  have hT : run (p + 2) (p - 3) = 5 := by rw [fall (by omega)]; omega
  have hP : run p (p - 3) = 3 := by rw [fall (by omega)]; omega
  have hU : run (p + 1) (p - 3) = 4 := by rw [fall (by omega)]; omega
  have hj_step : run j (j - 4) = 4 := by rw [fall (by omega)]; omega
  have h4_step : run v4 (j - 4) = idx := by rw [fall (by omega)]; omega
  have h5_step : run v5 (j - 4) = 1 :=
    land_lowFive v5 j h5.1 small hj (by omega)
  apply Classical.byContradiction
  intro bad
  have hbad : vidx + 2 ≤ v4 := by omega
  have h4r := h4.2.2
  have hidxr := hidx.2.2
  have hv4m : vidx % 3 = (v4 + 1) % 3 := by omega
  have hpm : vidx % 3 = (p + 1) % 3 := by omega
  have htri_ok : ∀ u, u = v4 ∨ u = vidx ∨ u = p →
      run (b (run u (vidx - 1))) p = 2 := by
    intro u hu
    rcases hu with h | h | h <;> rw [h]
    · exact finish0 H (by have := cap v4 (vidx - 1); omega) (fall_diff0 v4 vidx (by omega) (by omega) hv4m)
    · exact finish0 H (by have := cap vidx (vidx - 1); omega) (land_pred0 vidx hidx.1)
    · exact finish0 H (by have := cap p (vidx - 1); omega) (fall_diff0 p vidx (by omega) (by omega) hpm)
  apply no
  refine ⟨[p, p - 3, j - 4, vidx - 1, p], 2, ?_, ?_⟩
  · simp [cost]; omega
  intro x hx
  have hx0 : run x p = 0 ∨ run x p = 1 ∨ run x p = 2 := by
    rw [descend]; split <;> omega
  simp only [act]
  apply htri_ok
  rcases hx0 with h | h | h <;> rw [h]
  · rw [H.zero, hT, ev5, h5_step, H.one]; exact .inr (.inr rfl)
  · rw [H.one, hP, H.three, hj_step, ev4]; exact .inl rfl
  · rw [H.two, hU, ev4, h4_step, evidx]; exact .inr (.inl rfl)

theorem lowFive (H : Model p j b) (no : ¬Goal p b)
    (lo : j + 1 ≤ b 4) (hi : b 4 + 3 ≤ p) (small : b 5 + 2 ≤ j) :
    b 4 + 1 ≤ b (b 4 - j + 4) :=
  lowFiveAux H no (b 4) (b 5) (b 4 - j + 4) (b (b 4 - j + 4)) rfl rfl rfl rfl lo hi small

-- Corollary: when b(4) = j + 1 and cuts holds at i = 4, b(5) = j + 2 is forced.
theorem fiveForced (H : Model p j b) (no : ¬Goal p b)
    (h4 : b 4 = j + 1) (hi : b 4 + 3 ≤ p) (cut4 : b 5 ≤ b 4 + 1) :
    b 5 = j - 1 ∨ b 5 = j + 2 := by
  have hp := H.size
  have hr := jr H
  have h5 := H.bounds 5 (by omega)
  by_cases sm : b 5 + 2 ≤ j
  · have hge := lowFive H no (by omega) hi sm
    have hidx : b 4 - j + 4 = 5 := by omega
    rw [hidx] at hge
    omega
  · omega

-- Iterated window prefix: applies b^(m+1) to {k, k-1, k-h} via m zero-separated b steps.
theorem windowIter (H : Model p j b) (l : p + 5 ≤ k + j) (u : k ≤ p + 2)
    (m d e : Nat) (budget : m + d + e ≤ 2 * p + k - 3)
    (ok : ∀ y, y = iter b (m + 1) k ∨ y = iter b (m + 1) (k - 1) ∨
      y = iter b (m + 1) (k + j - (p + 2)) →
      run (b (run y d)) e = 2) : Goal p b := by
  have := H.high
  have ⟨hs, hl⟩ := cost_rep_zero m d e
  apply first H (p + 2 - k) (List.replicate m 0 ++ [d, e]) 2
  · simp [cost, hs, hl]; omega
  intro x hx
  have hstep : act b ((p + 2 - k) :: (List.replicate m 0 ++ [d, e])) x =
      act b (List.replicate m 0 ++ [d, e]) (b (run x (p + 2 - k))) := by
    cases m with
    | zero => rfl
    | succ m => simp [List.replicate_succ, List.cons_append, act]
  rw [hstep, act_rep_zero]
  apply ok
  have hA : run (p + 2) (p + 2 - k) = k := by rw [fall (by omega)]; omega
  have hB : run (p + 1) (p + 2 - k) = k - 1 := by rw [fall (by omega)]; omega
  have hC : run j (p + 2 - k) = k + j - (p + 2) := by rw [fall (by omega)]; omega
  rcases hx with rfl | rfl | E
  · left; rw [hA]; rfl
  · right; left; rw [hB]; rfl
  · right; right; rw [E, hC]; rfl

-- Iterated apartness: iter b (m+1) k ≠ iter b (m+1) (k - h) for all m + 5 ≤ k.
private theorem apartIterAux (H : Model p j b) (no : ¬Goal p b) (l : p + 5 ≤ k + j) (u : k ≤ p + 2)
    (hm : m + 5 ≤ k) (x y z : Nat)
    (ex : iter b (m + 1) k = x) (ey : iter b (m + 1) (k - 1) = y)
    (ez : iter b (m + 1) (k + j - (p + 2)) = z) (hne : x ≠ y + 1) : x ≠ z := by
  have hp := H.size
  have ht := H.high
  have hr := jr H
  intro eq
  have bx := iter_bounds H m k u
  have by_ := iter_bounds H m (k - 1) (by omega)
  rw [ex] at bx
  rw [ey] at by_
  have hxy : x % 3 = (y + 1) % 3 := by
    have a := bx.2.2; have c := by_.2.2
    have hq : (k + (m + 1) * (p + 2)) % 3 = (k - 1 + (m + 1) * (p + 2) + 1) % 3 := by
      generalize (m + 1) * (p + 2) = q
      omega
    omega
  have bx1 := bx.1; have bx2 := bx.2.1
  have by1 := by_.1; have by2 := by_.2.1
  clear bx by_
  apply no
  by_cases hcmp : y + 2 ≤ x
  · apply windowIter H l u m y (p - 2) (by omega)
    intro w hw
    have hw' : w = x ∨ w = y := by
      rcases hw with rfl | rfl | rfl
      · exact .inl ex
      · exact .inr ey
      · exact .inl (ez.trans eq.symm)
    rcases hw' with h | h <;> rw [h]
    · exact finish1 H (by have := cap x y; omega) (fall_diff1 x y hcmp hxy)
    · exact finish1 H (by have := cap y y; omega) (land_self1 y by1)
  · apply windowIter H l u m (x - 1) p (by omega)
    intro w hw
    have hw' : w = x ∨ w = y := by
      rcases hw with rfl | rfl | rfl
      · exact .inl ex
      · exact .inr ey
      · exact .inl (ez.trans eq.symm)
    rcases hw' with h | h <;> rw [h]
    · exact finish0 H (by have := cap x (x - 1); omega) (land_pred0 x bx1)
    · exact finish0 H (by have := cap y (x - 1); omega) (fall_diff0 y x (by omega) (by omega) hxy)

theorem apartIter (H : Model p j b) (no : ¬Goal p b) (l : p + 5 ≤ k + j) (u : k ≤ p + 2)
    (hm : m + 5 ≤ k) (hne : iter b (m + 1) k ≠ iter b (m + 1) (k - 1) + 1) :
    iter b (m + 1) k ≠ iter b (m + 1) (k + j - (p + 2)) :=
  apartIterAux H no l u hm _ _ _ rfl rfl rfl hne

-- Iterated sandwich inequality: iter b (m+1) satisfies sandwich for all m + 5 ≤ k.
private theorem sandwichIterAux (H : Model p j b) (no : ¬Goal p b) (l : p + 5 ≤ k + j) (u : k ≤ p + 2)
    (hm : m + 5 ≤ k) (x y z : Nat)
    (ex : iter b (m + 1) k = x) (ey : iter b (m + 1) (k - 1) = y)
    (ez : iter b (m + 1) (k + j - (p + 2)) = z) :
    min x z ≤ y + 1 ∧ y < max x z := by
  have hp := H.size
  have ht := H.high
  have hr := jr H
  have bx := iter_bounds H m k u
  have by_ := iter_bounds H m (k - 1) (by omega)
  have bz := iter_bounds H m (k + j - (p + 2)) (by omega)
  rw [ex] at bx
  rw [ey] at by_
  rw [ez] at bz
  have hxy : x % 3 = (y + 1) % 3 := by
    have a := bx.2.2; have c := by_.2.2
    have hq : (k + (m + 1) * (p + 2)) % 3 = (k - 1 + (m + 1) * (p + 2) + 1) % 3 := by
      generalize (m + 1) * (p + 2) = q
      omega
    omega
  have hxz : x % 3 = z % 3 := by
    have a := bx.2.2; have c := bz.2.2
    have hq : (k + (m + 1) * (p + 2)) % 3 = (k + j - (p + 2) + (m + 1) * (p + 2)) % 3 := by
      generalize (m + 1) * (p + 2) = q
      omega
    omega
  have bx1 := bx.1; have bx2 := bx.2.1
  have by1 := by_.1; have by2 := by_.2.1
  have bz1 := bz.1; have bz2 := bz.2.1
  clear bx by_ bz
  constructor
  · apply Classical.byContradiction
    intro bad
    have hxy2 : y + 2 ≤ x := by omega
    have hzy2 : y + 2 ≤ z := by omega
    have hzy : z % 3 = (y + 1) % 3 := by omega
    have hbud : m + y + (p - 2) ≤ 2 * p + k - 3 := by omega
    apply no
    apply windowIter H l u m y (p - 2) hbud
    intro w hw
    rcases hw with h | h | h <;> rw [h]
    · rw [ex]; exact finish1 H (by have := cap x y; omega) (fall_diff1 x y hxy2 hxy)
    · rw [ey]; exact finish1 H (by have := cap y y; omega) (land_self1 y by1)
    · rw [ez]; exact finish1 H (by have := cap z y; omega) (fall_diff1 z y hzy2 hzy)
  · apply Classical.byContradiction
    intro bad
    have hM_exists : ∃ M, x ≤ M ∧ z ≤ M ∧ M ≤ y ∧ M % 3 = x % 3 ∧ M ≤ p + 2 :=
      ⟨max x z, by omega, by omega, by omega, by omega, by omega⟩
    obtain ⟨M, hMx, hMz, hMy, hMr, hMp⟩ := hM_exists
    have hM1 : 1 ≤ M := by omega
    have hMzr : z % 3 = M % 3 := by omega
    have hMyr : M % 3 = (y + 1) % 3 := by omega
    have hbud : m + (M - 1) + p ≤ 2 * p + k - 3 := by omega
    apply no
    apply windowIter H l u m (M - 1) p hbud
    intro w hw
    rcases hw with h | h | h <;> rw [h]
    · rw [ex]; exact finish0 H (by have := cap x (M - 1); omega) (land_le0 x M bx1 hMx hMr.symm)
    · rw [ey]; exact finish0 H (by have := cap y (M - 1); omega) (fall_diff0 y M hM1 hMy hMyr)
    · rw [ez]; exact finish0 H (by have := cap z (M - 1); omega) (land_le0 z M bz1 hMz hMzr)

theorem sandwichIter (H : Model p j b) (no : ¬Goal p b) (l : p + 5 ≤ k + j) (u : k ≤ p + 2)
    (hm : m + 5 ≤ k) :
    min (iter b (m + 1) k) (iter b (m + 1) (k + j - (p + 2))) ≤ iter b (m + 1) (k - 1) + 1 ∧
    iter b (m + 1) (k - 1) < max (iter b (m + 1) k) (iter b (m + 1) (k + j - (p + 2))) :=
  sandwichIterAux H no l u hm _ _ _ rfl rfl rfl

-- Standalone modular arithmetic helpers (keep omega away from large proof contexts).
private theorem mod_step3 (u v w s : Nat) (h : u % 3 = (v + s) % 3) :
    (u + w) % 3 = (v + w + s) % 3 := by omega

private theorem mod_sub_succ3 (a c d : Nat) (ha : d ≤ a) (hc : d ≤ c)
    (h : a % 3 = (c + 1) % 3) : (a - d) % 3 = (c - d + 1) % 3 := by omega

private theorem mod_sub_eq3 (a c d : Nat) (ha : d ≤ a) (hc : d ≤ c)
    (h : a % 3 = c % 3) : (a - d) % 3 = (c - d) % 3 := by omega

private theorem km_mod3 (k p : Nat) (hk : 1 ≤ k) :
    (k + p + 2) % 3 = (k - 1 + p + 2 + 1) % 3 := by omega

private theorem kh_mod3 (k p j : Nat) (hl : p + 2 ≤ k + j) (hr : j % 3 = (p + 2) % 3) :
    (k + p + 2) % 3 = (k + j - (p + 2) + p + 2) % 3 := by omega

-- Second-order sandwich: after a^d b on {b k, b (k-1), b (k-h)} when all three stay ≥ 3.
private theorem sandwich2Aux (H : Model p j b) (no : ¬Goal p b) (l : p + 5 ≤ k + j) (u : k ≤ p + 2)
    (hd : d + 4 ≤ k)
    (stay_k : d + 3 ≤ b k) (stay_m : d + 3 ≤ b (k - 1)) (stay_h : d + 3 ≤ b (k + j - (p + 2)))
    (x y z : Nat)
    (ex : b (b k - d) = x) (ey : b (b (k - 1) - d) = y) (ez : b (b (k + j - (p + 2)) - d) = z) :
    min x z ≤ y + 1 ∧
    (d + 5 ≤ k ∨ max x z < p + 2 → y < max x z) := by
  have hp := H.size
  have ht := H.high
  have hr := jr H
  have bk := H.bounds k u
  have bm := H.bounds (k - 1) (Nat.le_trans (Nat.sub_le k 1) u)
  have bh := H.bounds (k + j - (p + 2)) (by
    have h1 : k + j ≤ (p + 2) + j := Nat.add_le_add_right u j
    have h2 : j ≤ p + 2 := Nat.le_trans (Nat.le_add_right j 4) (Nat.le_trans ht (Nat.le_add_right p 2))
    exact Nat.le_trans (Nat.sub_le_sub_right h1 (p + 2)) (by rw [Nat.add_sub_cancel_left]; exact h2))
  have hx := H.bounds (b k - d) (Nat.le_trans (Nat.sub_le _ _) bk.2.1)
  have hy := H.bounds (b (k - 1) - d) (Nat.le_trans (Nat.sub_le _ _) bm.2.1)
  have hz := H.bounds (b (k + j - (p + 2)) - d) (Nat.le_trans (Nat.sub_le _ _) bh.2.1)
  rw [ex] at hx; rw [ey] at hy; rw [ez] at hz
  have hx1 := hx.1; have hx2 := hx.2.1
  have hy1 := hy.1; have hy2 := hy.2.1
  have hz1 := hz.1; have hz2 := hz.2.1
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 4) (Nat.le_trans (Nat.le_add_left 4 d) hd)
  have hpl : p + 2 ≤ k + j := Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 5) p) l
  have hbkm : b k % 3 = (b (k - 1) + 1) % 3 := by
    rw [bk.2.2, Nat.add_mod (b (k - 1)) 1 3, bm.2.2, ← Nat.add_mod (k - 1 + p + 2) 1 3]
    exact km_mod3 k p hk1
  have hbkh : b k % 3 = b (k + j - (p + 2)) % 3 := by
    rw [bk.2.2, bh.2.2]; exact kh_mod3 k p j hpl hr
  have hxy : x % 3 = (y + 1) % 3 := by
    have harg := mod_sub_succ3 (b k) (b (k - 1)) d
      (Nat.le_trans (Nat.le_add_right d 3) stay_k)
      (Nat.le_trans (Nat.le_add_right d 3) stay_m) hbkm
    rw [hx.2.2, Nat.add_mod y 1 3, hy.2.2, ← Nat.add_mod (b (k - 1) - d + p + 2) 1 3]
    rw [Nat.add_assoc (b k - d) p 2, Nat.add_assoc (b (k - 1) - d) p 2]
    exact mod_step3 (b k - d) (b (k - 1) - d) (p + 2) 1 harg
  have hxz : x % 3 = z % 3 := by
    have harg := mod_sub_eq3 (b k) (b (k + j - (p + 2))) d
      (Nat.le_trans (Nat.le_add_right d 3) stay_k)
      (Nat.le_trans (Nat.le_add_right d 3) stay_h) hbkh
    rw [hx.2.2, hz.2.2, Nat.add_assoc (b k - d) p 2, Nat.add_assoc (b (k + j - (p + 2)) - d) p 2]
    exact mod_step3 (b k - d) (b (k + j - (p + 2)) - d) (p + 2) 0 harg
  clear bk bm bh hx hy hz hbkm hbkh hk1 hpl
  have hstep : ∀ w, w = p + 2 ∨ w = p + 1 ∨ w = j →
      b (run (b (run w (p + 2 - k))) d) = x ∨
      b (run (b (run w (p + 2 - k))) d) = y ∨
      b (run (b (run w (p + 2 - k))) d) = z := by
    have hA : run (p + 2) (p + 2 - k) = k := by rw [fall (by omega)]; omega
    have hB : run (p + 1) (p + 2 - k) = k - 1 := by rw [fall (by omega)]; omega
    have hC : run j (p + 2 - k) = k + j - (p + 2) := by rw [fall (by omega)]; omega
    intro w hw
    rcases hw with rfl | rfl | rfl
    · left; rw [hA, fall stay_k, ex]
    · right; left; rw [hB, fall stay_m, ey]
    · right; right; rw [hC, fall stay_h, ez]
  constructor
  · apply Classical.byContradiction
    intro bad
    have hxy2 : y + 2 ≤ x := by omega
    have hzy2 : y + 2 ≤ z := by omega
    have hzy : z % 3 = (y + 1) % 3 := by omega
    apply no
    apply first H (p + 2 - k) [d, y, p - 2] 2 (by simp [cost]; omega)
    intro w hw
    have hv := hstep w hw
    change run (b (run (b (run (b (run w (p + 2 - k))) d)) y)) (p - 2) = 2
    rcases hv with h | h | h <;> rw [h]
    · exact finish1 H (by have := cap x y; omega) (fall_diff1 x y hxy2 hxy)
    · exact finish1 H (by have := cap y y; omega) (land_self1 y hy1)
    · exact finish1 H (by have := cap z y; omega) (fall_diff1 z y hzy2 hzy)
  · intro hslack
    apply Classical.byContradiction
    intro bad
    have hM_exists : ∃ M, x ≤ M ∧ z ≤ M ∧ M ≤ y ∧ M % 3 = x % 3 ∧ M ≤ p + 2 ∧ d + M ≤ p + k - 3 := by
      refine ⟨max x z, by omega, by omega, by omega, by omega, by omega, ?_⟩
      rcases hslack with h | h <;> omega
    obtain ⟨M, hMx, hMz, hMy, hMr, hMp, hM_budget⟩ := hM_exists
    have hM1 : 1 ≤ M := by omega
    have hMzr : z % 3 = M % 3 := by omega
    have hMyr : M % 3 = (y + 1) % 3 := by omega
    apply no
    apply first H (p + 2 - k) [d, M - 1, p] 2 (by simp [cost]; omega)
    intro w hw
    have hv := hstep w hw
    change run (b (run (b (run (b (run w (p + 2 - k))) d)) (M - 1))) p = 2
    rcases hv with h | h | h <;> rw [h]
    · exact finish0 H (by have := cap x (M - 1); omega) (land_le0 x M hx1 hMx hMr.symm)
    · exact finish0 H (by have := cap y (M - 1); omega) (fall_diff0 y M hM1 hMy hMyr)
    · exact finish0 H (by have := cap z (M - 1); omega) (land_le0 z M hz1 hMz hMzr)

theorem sandwich2 (H : Model p j b) (no : ¬Goal p b) (l : p + 5 ≤ k + j) (u : k ≤ p + 2)
    (hd : d + 4 ≤ k)
    (stay_k : d + 3 ≤ b k) (stay_m : d + 3 ≤ b (k - 1)) (stay_h : d + 3 ≤ b (k + j - (p + 2))) :
    min (b (b k - d)) (b (b (k + j - (p + 2)) - d)) ≤ b (b (k - 1) - d) + 1 ∧
    (d + 5 ≤ k ∨ max (b (b k - d)) (b (b (k + j - (p + 2)) - d)) < p + 2 →
      b (b (k - 1) - d) < max (b (b k - d)) (b (b (k + j - (p + 2)) - d))) :=
  sandwich2Aux H no l u hd stay_k stay_m stay_h _ _ _ rfl rfl rfl

-- In the p % 3 = 1 branch, b is non-decreasing on [4, p + 2] and fixes p, p+1, p+2.
theorem top_fixed_mod1 (H : Model p j b) (hm : p % 3 = 1) :
    b (p + 2) = p + 2 ∧ b (p + 1) = p + 1 ∧ b p = p := by
  have hp := H.size
  have h2 := H.bounds (p + 2) (by omega)
  have l2 := H.lower (p + 2) (by omega) (by omega)
  have h1 := H.bounds (p + 1) (by omega)
  have l1 := H.lower (p + 1) (by omega) (by omega)
  have h0 := H.bounds p (by omega)
  have l0 := H.lower p (by omega) (by omega)
  rw [hm] at l2 l1 l0
  omega

theorem iter_ge_mod1 (H : Model p j b) (hm : p % 3 = 1) (m i : Nat)
    (lo : 4 ≤ i) (hi : i ≤ p + 2) :
    i ≤ iter b m i ∧ iter b m i ≤ p + 2 ∧ iter b m i % 3 = i % 3 := by
  induction m generalizing i with
  | zero => exact ⟨Nat.le_refl i, hi, rfl⟩
  | succ m ih =>
    have hb := H.bounds i hi
    have hl := H.lower i hi lo
    have hstep : i ≤ b i := by omega
    have ⟨a, c, r⟩ := ih (b i) (by omega) hb.2.1
    exact ⟨by rw [iter]; omega, by rw [iter]; exact c, by rw [iter, r]; omega⟩

#print axioms lowFive
#print axioms fiveForced
#print axioms apartIter
#print axioms sandwichIter
#print axioms sandwich2
#print axioms top_fixed_mod1
#print axioms iter_ge_mod1
end Adjacent
