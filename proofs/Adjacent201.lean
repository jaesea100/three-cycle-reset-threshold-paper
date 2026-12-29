import BinaryCore
import Adjacent
namespace Adjacent201
open DoubleJump
open Binary (Upper transfer)
open Adjacent (fall land)
set_option maxHeartbeats 1600000

structure Model (p : Nat) (b : Nat → Nat) : Prop where
  size : 6 ≤ p
  valid : ∀ i, i < p + 3 → b i < p + 3
  zero : b 0 = p + 2
  one : b 1 = p + 1
  two : b 2 = p
  jlt : b 3 < p + 2
  jslot : (phase (b 3) + p) % 3 = 2
  phaseLaw : ∀ i, 4 ≤ i → i ≤ p + 2 → (phase (b i) + p) % 3 = (i - 1) % 3
  support : ∀ i, 4 ≤ i → i ≤ p + 2 → b i ≤ 2 ∨ min (i - 1) (p - 1) ≤ b i
  sameType : p % 3 ≠ 0 → ∀ i, 4 ≤ i → i ≤ p + 2 → (b i ≤ 2 ↔ b 3 ≤ 2)

variable {p : Nat} {b : Nat → Nat}

private theorem ph_lt3 {x : Nat} (h : x < 3) : phase x = x := by
  unfold phase; split <;> omega

private theorem ph_ge3 {x : Nat} (h : 3 ≤ x) : phase x = (4 + 2 * x) % 3 := by
  unfold phase; rw [if_neg (by omega)]

private theorem land0 {x n : Nat} (h : x ≤ n + 2) :
    run x n = (phase x + n) % 3 := by
  rw [descend, if_neg (by omega)]

private theorem run_p2_pm1 (hp : 6 ≤ p) : run (p + 2) (p - 1) = 3 := by
  rw [fall (by omega)]; omega

private theorem run_p_pm1 (hp : 6 ≤ p) : run p (p - 1) = 0 := by
  rw [land0 (by omega), ph_ge3 (by omega)]; omega

private theorem run_p1_pm1 (hp : 6 ≤ p) : run (p + 1) (p - 1) = 2 := by
  rw [land0 (by omega), ph_ge3 (by omega)]; omega

private theorem run_p2_p (hp : 6 ≤ p) : run (p + 2) p = 2 := by
  rw [land0 (by omega), ph_ge3 (by omega)]; omega

private theorem run_p1_p (hp : 6 ≤ p) : run (p + 1) p = 0 := by
  rw [land0 (by omega), ph_ge3 (by omega)]; omega

private theorem run_p_p (hp : 6 ≤ p) : run p p = 1 := by
  rw [land0 (by omega), ph_ge3 (by omega)]; omega

private theorem slot_p2 (hp : 6 ≤ p) : (phase (p + 2) + p) % 3 = 2 := by
  rw [ph_ge3 (by omega)]; omega

private theorem slot_p1 (hp : 6 ≤ p) : (phase (p + 1) + p) % 3 = 0 := by
  rw [ph_ge3 (by omega)]; omega

private theorem slot_p (hp : 6 ≤ p) : (phase p + p) % 3 = 1 := by
  rw [ph_ge3 (by omega)]; omega

private theorem prefix201 (H : Model p b) (d : Nat) (w : List Nat) (t : Nat)
    (budget : cost (p :: (p - 1) :: d :: w) ≤ 5 * p + 2)
    (ok : ∀ x, x = p + 2 ∨ x = p ∨ x = b 3 → act b (d :: w) x = t) :
    ∃ ks t', reset p b ks t' := by
  have hp := H.size
  refine ⟨p :: (p - 1) :: d :: w, t, budget, ?_⟩
  intro x hx
  have e : run x p = 0 ∨ run x p = 1 ∨ run x p = 2 := by
    rw [descend]; split <;> omega
  rw [act, act]
  apply ok
  rcases e with e | e | e
  · rw [e, H.zero, run_p2_pm1 hp]; right; right; rfl
  · rw [e, H.one, run_p1_pm1 hp, H.two]; right; left; rfl
  · rw [e, H.two, run_p_pm1 hp, H.zero]; left; rfl

private theorem tail_b (H : Model p b) (r : p % 3 ≠ 0) (jt : 3 ≤ b 3)
    {i : Nat} (hi4 : 4 ≤ i) (hi : i ≤ p + 2) :
    3 ≤ b i ∧ b i ≤ p + 2 ∧ min (i - 1) (p - 1) ≤ b i := by
  have st : ¬ (b i ≤ 2) := fun c => by
    have := (H.sameType r i hi4 hi).mp c; omega
  have sup := H.support i hi4 hi
  have v := H.valid i (by omega)
  exact ⟨by omega, by omega, by omega⟩

-- Case 1: p ≡ 0 (mod 3), suffix [p+1, p-1, 0, p-2]
theorem mod0 (H : Model p b) (r : p % 3 = 0) : ∃ ks t, reset p b ks t := by
  have hp := H.size
  have hj := H.jlt
  have hjs := H.jslot
  have hjp : phase (b 3) = 2 := by
    by_cases hlt : b 3 < 3
    · rw [ph_lt3 hlt] at hjs ⊢; omega
    · rw [ph_ge3 (by omega)] at hjs ⊢; omega
  apply prefix201 H (p + 1) [p - 1, 0, p - 2] 2 (by simp [cost]; omega)
  intro x hx
  have s1 : b (run x (p + 1)) = p + 2 ∨ b (run x (p + 1)) = p := by
    rcases hx with hx | hx | hx
    · have : run (p + 2) (p + 1) = 0 := by rw [land0 (by omega), ph_ge3 (by omega)]; omega
      rw [hx, this, H.zero]; left; rfl
    · have : run p (p + 1) = 2 := by rw [land0 (by omega), ph_ge3 (by omega)]; omega
      rw [hx, this, H.two]; right; rfl
    · have : run (b 3) (p + 1) = 0 := by rw [land0 (by omega), hjp]; omega
      rw [hx, this, H.zero]; left; rfl
  have s2 (u : Nat) (hu : u = p + 2 ∨ u = p) :
      b (run u (p - 1)) = b 3 ∨ b (run u (p - 1)) = p + 2 := by
    rcases hu with hu | hu
    · rw [hu, run_p2_pm1 hp]; left; rfl
    · rw [hu, run_p_pm1 hp, H.zero]; right; rfl
  have s3 (v : Nat) (hv : v = b 3 ∨ v = p + 2) :
      run (b v) (p - 2) = 2 := by
    have hv_slot : (phase (b v) + p) % 3 = 1 := by
      rcases hv with hv | hv
      · rw [hv]
        by_cases hlt : b 3 < 3
        · rw [ph_lt3 hlt] at hjp; rw [hjp, H.two, slot_p hp]
        · rw [ph_ge3 (by omega)] at hjp
          have := H.phaseLaw (b 3) (by omega) (by omega); omega
      · rw [hv]
        have := H.phaseLaw (p + 2) (by omega) (by omega); omega
    have hv_le : v < p + 3 := by rcases hv with hv | hv <;> omega
    have hbv : b v ≤ p + 2 := by have := H.valid v hv_le; omega
    have hbm : b v ≤ p := by
      by_cases h1 : b v = p + 1
      · rw [h1, slot_p1 hp] at hv_slot; omega
      by_cases h2 : b v = p + 2
      · rw [h2, slot_p2 hp] at hv_slot; omega
      omega
    rw [land0 (by omega)]; omega
  have act_eq : act b [p + 1, p - 1, 0, p - 2] x =
      run (b (b (run (b (run x (p + 1))) (p - 1)))) (p - 2) := rfl
  rw [act_eq]
  exact s3 _ (s2 _ s1)

-- Case 2: p ≡ 2 (mod 3), cycle j = 0, suffix [2, 0, p-1, p]
theorem mod2Cycle (H : Model p b) (r : p % 3 = 2) (jc : b 3 ≤ 2) :
    ∃ ks t, reset p b ks t := by
  have hp := H.size
  have hjs := H.jslot
  have j0 : b 3 = 0 := by rw [ph_lt3 (by omega)] at hjs; omega
  clear hjs
  have bp : b p = 2 := by
    have st := (H.sameType (by omega) p (by omega) (by omega)).mpr jc
    have pl := H.phaseLaw p (by omega) (by omega)
    rw [ph_lt3 (by omega)] at pl; omega
  have bpm2 : b (p - 2) = 0 := by
    have st := (H.sameType (by omega) (p - 2) (by omega) (by omega)).mpr jc
    have pl := H.phaseLaw (p - 2) (by omega) (by omega)
    rw [ph_lt3 (by omega)] at pl; omega
  apply prefix201 H 2 [0, p - 1, p] 2 (by simp [cost]; omega)
  intro x hx
  have t1 : b (run x 2) = 2 ∨ b (run x 2) = 0 ∨ b (run x 2) = p := by
    rcases hx with hx | hx | hx
    · left; rw [hx, fall (by omega), show p + 2 - 2 = p by omega, bp]
    · right; left; rw [hx, fall (by omega), bpm2]
    · right; right
      have : run 0 2 = 2 := by rw [land0 (by omega), ph_lt3 (by omega)]
      rw [hx, j0, this, H.two]
  have t2 (u : Nat) (hu : u = 2 ∨ u = 0 ∨ u = p) : b u = p ∨ b u = p + 2 ∨ b u = 2 := by
    rcases hu with hu | hu | hu
    · left; rw [hu, H.two]
    · right; left; rw [hu, H.zero]
    · right; right; rw [hu, bp]
  have t3 (v : Nat) (hv : v = p ∨ v = p + 2 ∨ v = 2) :
      run (b (run v (p - 1))) p = 2 := by
    rcases hv with hv | hv | hv
    · rw [hv, run_p_pm1 hp, H.zero, run_p2_p hp]
    · rw [hv, run_p2_pm1 hp, j0, land0 (by omega), ph_lt3 (by omega)]; omega
    · have : run 2 (p - 1) = 0 := by rw [land0 (by omega), ph_lt3 (by omega)]; omega
      rw [hv, this, H.zero, run_p2_p hp]
  have act_eq : act b [2, 0, p - 1, p] x =
      run (b (run (b (b (run x 2))) (p - 1))) p := rfl
  rw [act_eq]
  exact t3 _ (t2 _ t1)

-- Case 3: p ≡ 2 (mod 3), tail j ≥ 3, suffix [0, p-1, p-1, p]
theorem mod2Tail (H : Model p b) (r : p % 3 = 2) (jt : 3 ≤ b 3) :
    ∃ ks t, reset p b ks t := by
  have hp := H.size
  have hj := H.jlt
  have hjs := H.jslot
  have hjm : b 3 % 3 = 1 := by rw [ph_ge3 jt] at hjs; omega
  have h3_4 : 4 ≤ b 3 := by omega
  apply prefix201 H 0 [p - 1, p - 1, p] 2 (by simp [cost]; omega)
  intro x hx
  have step1 : b x ≤ p + 1 ∧ ((phase (b x) + p) % 3 = 1 ∨ (phase (b x) + p) % 3 = 0) := by
    rcases hx with hx | hx | hx
    · have tb := tail_b H (by omega) jt (i := p + 2) (by omega) (by omega)
      have pl := H.phaseLaw (p + 2) (by omega) (by omega)
      have hne : b (p + 2) ≠ p + 2 := fun e => by rw [e, slot_p2 hp] at pl; omega
      rw [hx]; exact ⟨by omega, Or.inr (by omega)⟩
    · have tb := tail_b H (by omega) jt (i := p) (by omega) (by omega)
      have pl := H.phaseLaw p (by omega) (by omega)
      have hne : b p ≠ p + 2 := fun e => by rw [e, slot_p2 hp] at pl; omega
      rw [hx]; exact ⟨by omega, Or.inl (by omega)⟩
    · have tb := tail_b H (by omega) jt (i := b 3) h3_4 (by omega)
      have pl := H.phaseLaw (b 3) h3_4 (by omega)
      have hne : b (b 3) ≠ p + 2 := fun e => by rw [e, slot_p2 hp] at pl; omega
      rw [hx]; exact ⟨by omega, Or.inr (by omega)⟩
  have step2 (u : Nat) (hu1 : u ≤ p + 1)
      (hu2 : (phase u + p) % 3 = 1 ∨ (phase u + p) % 3 = 0) :
      b (run u (p - 1)) = p + 2 ∨ b (run u (p - 1)) = p := by
    rcases hu2 with hu2 | hu2
    · have : run u (p - 1) = 0 := by rw [land0 (by omega)]; omega
      left; rw [this, H.zero]
    · have : run u (p - 1) = 2 := by rw [land0 (by omega)]; omega
      right; rw [this, H.two]
  have step3 (v : Nat) (hv : v = p + 2 ∨ v = p) :
      run (b (run v (p - 1))) p = 2 := by
    rcases hv with hv | hv
    · rw [hv, run_p2_pm1 hp, land0 (by omega), ph_ge3 jt]; omega
    · rw [hv, run_p_pm1 hp, H.zero, run_p2_p hp]
  have act_eq : act b [0, p - 1, p - 1, p] x =
      run (b (run (b (run (b x) (p - 1))) (p - 1))) p := rfl
  rw [act_eq]
  exact step3 _ (step2 _ step1.1 step1.2)

-- Case 4: p ≡ 1 (mod 3), cycle j = 1, suffix [0, 0, p-2, 0, p-1]
theorem mod1Cycle (H : Model p b) (r : p % 3 = 1) (jc : b 3 ≤ 2) :
    ∃ ks t, reset p b ks t := by
  have hp := H.size
  have hjs := H.jslot
  have j1 : b 3 = 1 := by rw [ph_lt3 (by omega)] at hjs; omega
  have bp : b p = 2 := by
    have st := (H.sameType (by omega) p (by omega) (by omega)).mpr jc
    have pl := H.phaseLaw p (by omega) (by omega)
    rw [ph_lt3 (by omega)] at pl; omega
  have bp1 : b (p + 1) = 0 := by
    have st := (H.sameType (by omega) (p + 1) (by omega) (by omega)).mpr jc
    have pl := H.phaseLaw (p + 1) (by omega) (by omega)
    rw [ph_lt3 (by omega)] at pl; omega
  have bp2 : b (p + 2) = 1 := by
    have st := (H.sameType (by omega) (p + 2) (by omega) (by omega)).mpr jc
    have pl := H.phaseLaw (p + 2) (by omega) (by omega)
    rw [ph_lt3 (by omega)] at pl; omega
  apply prefix201 H 0 [0, p - 2, 0, p - 1] 2 (by simp [cost]; omega)
  intro x hx
  have s1 : b x = 1 ∨ b x = 2 ∨ b x = p + 1 := by
    rcases hx with hx | hx | hx
    · left; rw [hx, bp2]
    · right; left; rw [hx, bp]
    · right; right; rw [hx, j1, H.one]
  have s2 (u : Nat) (hu : u = 1 ∨ u = 2 ∨ u = p + 1) :
      b u = p + 1 ∨ b u = p ∨ b u = 0 := by
    rcases hu with hu | hu | hu
    · left; rw [hu, H.one]
    · right; left; rw [hu, H.two]
    · right; right; rw [hu, bp1]
  have s3 (v : Nat) (hv : v = p + 1 ∨ v = p ∨ v = 0) :
      b (run v (p - 2)) = b 3 ∨ b (run v (p - 2)) = p := by
    rcases hv with hv | hv | hv
    · rw [hv, fall (by omega), show p + 1 - (p - 2) = 3 by omega]; left; rfl
    · have : run p (p - 2) = 2 := by rw [land0 (by omega), ph_ge3 (by omega)]; omega
      rw [hv, this, H.two]; right; rfl
    · have : run 0 (p - 2) = 2 := by rw [land0 (by omega), ph_lt3 (by omega)]; omega
      rw [hv, this, H.two]; right; rfl
  have s4 (w : Nat) (hw : w = b 3 ∨ w = p) : run (b w) (p - 1) = 2 := by
    rcases hw with hw | hw
    · rw [hw, j1, H.one, run_p1_pm1 hp]
    · rw [hw, bp, land0 (by omega), ph_lt3 (by omega)]; omega
  have act_eq : act b [0, 0, p - 2, 0, p - 1] x =
      run (b (b (run (b (b x)) (p - 2)))) (p - 1) := rfl
  rw [act_eq]
  exact s4 _ (s3 _ (s2 _ s1))

-- Case 5: p ≡ 1 (mod 3), tail 3 ≤ j < p - 1, suffix [0, 1, p-2, j, p-1]
theorem mod1Low (H : Model p b) (r : p % 3 = 1) (jt : 3 ≤ b 3) (ju : b 3 < p - 1) :
    ∃ ks t, reset p b ks t := by
  have hp := H.size
  have hjs := H.jslot
  have hjm : b 3 % 3 = 0 := by rw [ph_ge3 jt] at hjs; omega
  clear hjs
  have hjb : b 3 ≤ p - 4 := by omega
  apply prefix201 H 0 [1, p - 2, b 3, p - 1] 2 (by simp [cost]; omega)
  intro x hx
  have s1 : b x = p + 1 ∨ (3 ≤ b x ∧ b x ≤ p + 2 ∧ b x % 3 = 0) := by
    rcases hx with hx | hx | hx
    · have tb := tail_b H (by omega) jt (i := p + 2) (by omega) (by omega)
      have pl := H.phaseLaw (p + 2) (by omega) (by omega)
      rw [ph_ge3 tb.1] at pl
      rw [hx]; right; exact ⟨tb.1, tb.2.1, by omega⟩
    · have tb := tail_b H (by omega) jt (i := p) (by omega) (by omega)
      have pl := H.phaseLaw p (by omega) (by omega)
      rw [ph_ge3 tb.1] at pl
      rw [hx]; left; omega
    · by_cases eq3 : b 3 = 3
      · rw [hx, eq3]; right; omega
      · have tb := tail_b H (by omega) jt (i := b 3) (by omega) (by omega)
        have pl := H.phaseLaw (b 3) (by omega) (by omega)
        rw [ph_ge3 tb.1] at pl
        rw [hx]; right; exact ⟨tb.1, tb.2.1, by omega⟩
  have s2 (u : Nat) (hu : u = p + 1 ∨ (3 ≤ u ∧ u ≤ p + 2 ∧ u % 3 = 0)) :
      b (run u 1) = p + 1 ∨ (b (run u 1) ≤ p ∧ (phase (b (run u 1)) + p) % 3 = 1) := by
    rcases hu with hu | ⟨hu1, hu2, hu3⟩
    · left
      rw [hu, fall (by omega), show p + 1 - 1 = p by omega]
      have tb := tail_b H (by omega) jt (i := p) (by omega) (by omega)
      have pl := H.phaseLaw p (by omega) (by omega)
      rw [ph_ge3 tb.1] at pl
      omega
    · right
      by_cases heq3 : u = 3
      · rw [heq3, land0 (by omega), ph_ge3 (by omega),
            show ((4 + 2 * 3) % 3 + 1) % 3 = 2 by omega, H.two]
        exact ⟨by omega, slot_p hp⟩
      · rw [fall (by omega)]
        have tb4 := tail_b H (by omega) jt (i := u - 1) (by omega) (by omega)
        have pl4 := H.phaseLaw (u - 1) (by omega) (by omega)
        have hne1 : b (u - 1) ≠ p + 1 := fun e => by rw [e, slot_p1 hp] at pl4; omega
        have hne2 : b (u - 1) ≠ p + 2 := fun e => by rw [e, slot_p2 hp] at pl4; omega
        exact ⟨by omega, by omega⟩
  have s3 (v : Nat) (hv : v = p + 1 ∨ (v ≤ p ∧ (phase v + p) % 3 = 1)) :
      b (run v (p - 2)) = b 3 ∨ b (run v (p - 2)) = p := by
    rcases hv with hv | ⟨hv1, hv2⟩
    · left; rw [hv, fall (by omega), show p + 1 - (p - 2) = 3 by omega]
    · right
      have h2 : run v (p - 2) = 2 := by rw [land0 (by omega)]; omega
      rw [h2, H.two]
  have s4 (w : Nat) (hw : w = b 3 ∨ w = p) : run (b (run w (b 3))) (p - 1) = 2 := by
    rcases hw with hw | hw
    · have e : run (b 3) (b 3) = 1 := by rw [land0 (by omega), ph_ge3 jt]; omega
      rw [hw, e, H.one, run_p1_pm1 hp]
    · have hge4 : 4 ≤ p - b 3 := by omega
      have hle : p - b 3 ≤ p + 2 := by omega
      rw [hw, show run p (b 3) = p - b 3 from fall (by omega)]
      have pl := H.phaseLaw (p - b 3) hge4 hle
      have hne : b (p - b 3) ≠ p + 2 := fun e => by rw [e, slot_p2 hp] at pl; omega
      have hbt := H.valid (p - b 3) (by omega)
      rw [land0 (by omega)]; omega
  have act_eq : act b [0, 1, p - 2, b 3, p - 1] x =
      run (b (run (b (run (b (run (b x) 1)) (p - 2))) (b 3))) (p - 1) := rfl
  rw [act_eq]
  exact s4 _ (s3 _ (s2 _ s1))

-- Case 6: p ≡ 1 (mod 3), j = p - 1, b j = j, suffix [1, p-2, p-1, p]
theorem mod1Fixed (H : Model p b) (r : p % 3 = 1) (je : b 3 = p - 1)
    (bj : b (p - 1) = p - 1) : ∃ ks t, reset p b ks t := by
  have hp := H.size
  have bp1 := H.phaseLaw (p + 1) (by omega) (by omega)
  have bp1t := tail_b H (by omega) (by omega) (i := p + 1) (by omega) (by omega)
  have bp2 := H.phaseLaw (p - 2) (by omega) (by omega)
  have bp2t := tail_b H (by omega) (by omega) (i := p - 2) (by omega) (by omega)
  rw [ph_ge3 bp1t.1] at bp1
  rw [ph_ge3 bp2t.1] at bp2
  have bp1_le : b (p + 1) ≤ p := by omega
  have bp2_le : b (p - 2) ≤ p := by omega
  apply prefix201 H 1 [p - 2, p - 1, p] 2 (by simp [cost]; omega)
  intro x hx
  have s1 : b (run x 1) = b (p + 1) ∨ b (run x 1) = p - 1 ∨ b (run x 1) = b (p - 2) := by
    rcases hx with hx | hx | hx
    · left; rw [hx, fall (by omega)]; congr 1
    · right; left; rw [hx, fall (by omega), bj]
    · right; right; rw [hx, je, fall (by omega)]; congr 1
  have s2 (u : Nat) (hu : u = b (p + 1) ∨ u = p - 1 ∨ u = b (p - 2)) :
      b (run u (p - 2)) = p ∨ b (run u (p - 2)) = p + 2 := by
    rcases hu with hu | hu | hu
    · have : run (b (p + 1)) (p - 2) = 2 := by rw [land0 (by omega), ph_ge3 bp1t.1]; omega
      left; rw [hu, this, H.two]
    · have : run (p - 1) (p - 2) = 0 := by rw [land0 (by omega), ph_ge3 (by omega)]; omega
      right; rw [hu, this, H.zero]
    · have : run (b (p - 2)) (p - 2) = 2 := by rw [land0 (by omega), ph_ge3 bp2t.1]; omega
      left; rw [hu, this, H.two]
  have s3 (v : Nat) (hv : v = p ∨ v = p + 2) :
      run (b (run v (p - 1))) p = 2 := by
    rcases hv with hv | hv
    · rw [hv, run_p_pm1 hp, H.zero, run_p2_p hp]
    · rw [hv, run_p2_pm1 hp, je, land0 (by omega), ph_ge3 (by omega)]; omega
  have act_eq : act b [1, p - 2, p - 1, p] x =
      run (b (run (b (run (b (run x 1)) (p - 2))) (p - 1))) p := rfl
  rw [act_eq]
  exact s3 _ (s2 _ s1)

-- Case 7: p ≡ 1 (mod 3), j = p - 1, b j = p + 2, suffix [1, p-1, p]
theorem mod1Top (H : Model p b) (r : p % 3 = 1) (je : b 3 = p - 1)
    (bj : b (p - 1) = p + 2) : ∃ ks t, reset p b ks t := by
  have hp := H.size
  have bp1 := H.phaseLaw (p + 1) (by omega) (by omega)
  have bp1t := tail_b H (by omega) (by omega) (i := p + 1) (by omega) (by omega)
  have bp2 := H.phaseLaw (p - 2) (by omega) (by omega)
  have bp2t := tail_b H (by omega) (by omega) (i := p - 2) (by omega) (by omega)
  rw [ph_ge3 bp1t.1] at bp1
  rw [ph_ge3 bp2t.1] at bp2
  have bp1_le : b (p + 1) ≤ p := by omega
  have bp2_le : b (p - 2) ≤ p := by omega
  apply prefix201 H 1 [p - 1, p] 2 (by simp [cost]; omega)
  intro x hx
  have s1 : b (run x 1) = b (p + 1) ∨ b (run x 1) = p + 2 ∨ b (run x 1) = b (p - 2) := by
    rcases hx with hx | hx | hx
    · left; rw [hx, fall (by omega)]; congr 1
    · right; left; rw [hx, fall (by omega), bj]
    · right; right; rw [hx, je, fall (by omega)]; congr 1
  have s2 (u : Nat) (hu : u = b (p + 1) ∨ u = p + 2 ∨ u = b (p - 2)) :
      b (run u (p - 1)) = p + 2 ∨ b (run u (p - 1)) = b 3 := by
    rcases hu with hu | hu | hu
    · have : run (b (p + 1)) (p - 1) = 0 := by rw [land0 (by omega), ph_ge3 bp1t.1]; omega
      left; rw [hu, this, H.zero]
    · right; rw [hu, run_p2_pm1 hp]
    · have : run (b (p - 2)) (p - 1) = 0 := by rw [land0 (by omega), ph_ge3 bp2t.1]; omega
      left; rw [hu, this, H.zero]
  have s3 (v : Nat) (hv : v = p + 2 ∨ v = b 3) : run v p = 2 := by
    rcases hv with hv | hv
    · rw [hv, run_p2_p hp]
    · rw [hv, je, land0 (by omega), ph_ge3 (by omega)]; omega
  have act_eq : act b [1, p - 1, p] x =
      run (b (run (b (run x 1)) (p - 1))) p := rfl
  rw [act_eq]
  exact s3 _ (s2 _ s1)

-- Complete Adjacent 201 theorem for all p ≥ 6.
theorem all (H : Model p b) : ∃ ks t, reset p b ks t := by
  have hp := H.size
  have hj := H.jlt
  have hjs := H.jslot
  by_cases r0 : p % 3 = 0
  · exact mod0 H r0
  by_cases r2 : p % 3 = 2
  · by_cases jc : b 3 ≤ 2
    · exact mod2Cycle H r2 jc
    · exact mod2Tail H r2 (by omega)
  have r1 : p % 3 = 1 := by omega
  by_cases jc : b 3 ≤ 2
  · exact mod1Cycle H r1 jc
  have jt : 3 ≤ b 3 := by omega
  have hjm : b 3 % 3 = 0 := by rw [ph_ge3 jt] at hjs; omega
  by_cases ju : b 3 < p - 1
  · exact mod1Low H r1 jt ju
  have je : b 3 = p - 1 := by omega
  have tb := tail_b H (by omega) jt (i := p - 1) (by omega) (by omega)
  have pl := H.phaseLaw (p - 1) (by omega) (by omega)
  rw [ph_ge3 tb.1] at pl
  have choice : b (p - 1) = p - 1 ∨ b (p - 1) = p + 2 := by omega
  rcases choice with bj | bj
  · exact mod1Fixed H r1 je bj
  · exact mod1Top H r1 je bj

#print axioms all
end Adjacent201

theorem Binary.adjacent201 {p : Nat} {b : Nat → Nat} (H : Adjacent201.Model p b) :
    Binary.Upper (p + 3) b :=
  Binary.transfer (Adjacent201.all H)

#print axioms Binary.adjacent201
