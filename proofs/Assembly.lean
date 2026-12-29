import Threshold
import SingleAudit
import Direct
import Top
import Adjacent201
import DoubleSupport
import Spaced
import Indirect
import HighJOpen
import Bridge

namespace Binary

/-- Equivalence between `Upper (p + 3) b` and `AtMost (p + 3) (5 * (p + 3) - 13) b`. -/
theorem upper_to_atMost {p : Nat} {b : Nat → Nat} (hu : Upper (p + 3) b) :
    AtMost (p + 3) (5 * (p + 3) - 13) b := by
  obtain ⟨w, len, t, ht⟩ := hu
  exact ⟨w, by omega, t, ht⟩

/-- Under `Adjacent.Model p j b`, `Bridge.bottomHalfPlus` unconditionally closes
`2*j ≤ p + 3`; only the high-`j` regime `p + 3 < 2 * j` remains as a hypothesis. -/
theorem adjacent_dispatch {p j : Nat} {b : Nat → Nat}
    (H : Adjacent.Model p j b)
    (hHigh : p + 3 < 2 * j → Upper (p + 3) b) :
    Upper (p + 3) b := by
  by_cases h : 2 * j ≤ p + 3
  · exact bottomHalfPlus H h
  · exact hHigh (by omega)

/-- End-to-end top-level assembly for `Binary.Universal n (5 * n - 13)` (`6 ≤ n`).
Executes the verified `Defect.uniqueDefect` theorem in the indirect-jump branch and
isolates the exact remaining open cases (`hSmall`, `hDirect`, `hIndirect`) as explicit
hypotheses with zero `sorry` and standard axioms only. -/
theorem universal_5n_minus_13_of_cases (n : Nat) (hn : 6 ≤ n)
    (hSmall : ∀ p, 3 ≤ p → p < 12 → ∀ b, Valid (p + 3) b → Sync (p + 3) b → Upper (p + 3) b)
    (hDirect : ∀ p, 12 ≤ p → ∀ b, Valid (p + 3) b → Sync (p + 3) b →
      (∃ x < 3, b x = p + 2) → Upper (p + 3) b)
    (hIndirect : ∀ p, 12 ≤ p → ∀ b, Valid (p + 3) b → Sync (p + 3) b →
      (∀ x < 3, b x ≠ p + 2) →
      (∃ t, 0 < t ∧ t < p ∧ Covered b t ∧ Sole b t ∧ Peak b t p ∧
        ¬Law b (t + 3) ∧ ∀ z ≤ p + 2, z ≠ t + 3 → Law b z) →
      Upper (p + 3) b) :
    Universal n (5 * n - 13) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 3 := ⟨n - 3, by omega⟩
  intro b hv hs
  apply upper_to_atMost
  by_cases hp12 : p < 12
  · exact hSmall p (by omega) hp12 b hv hs
  · have hp_ge : 12 ≤ p := by omega
    by_cases htop : ∃ x < 3, b x = p + 2
    · exact hDirect p hp_ge b hv hs htop
    · apply Classical.byContradiction
      intro hno
      have hmiss : ∀ x < 3, b x ≠ p + 2 := fun x hx eq => htop ⟨x, hx, eq⟩
      have hdef := uniqueDefect hv hs hno (by omega) hmiss
      exact hno (hIndirect p hp_ge b hv hs hmiss hdef)

/-- Sharp universal threshold statement combining `Threshold.bounds` (lower bound from
`Audit.sharp`) with `universal_5n_minus_13_of_cases`. -/
theorem sharp_threshold_of_cases (n : Nat) (hn : 6 ≤ n)
    (hSmall : ∀ p, 3 ≤ p → p < 12 → ∀ b, Valid (p + 3) b → Sync (p + 3) b → Upper (p + 3) b)
    (hDirect : ∀ p, 12 ≤ p → ∀ b, Valid (p + 3) b → Sync (p + 3) b →
      (∃ x < 3, b x = p + 2) → Upper (p + 3) b)
    (hIndirect : ∀ p, 12 ≤ p → ∀ b, Valid (p + 3) b → Sync (p + 3) b →
      (∀ x < 3, b x ≠ p + 2) →
      (∃ t, 0 < t ∧ t < p ∧ Covered b t ∧ Sole b t ∧ Peak b t p ∧
        ¬Law b (t + 3) ∧ ∀ z ≤ p + 2, z ≠ t + 3 → Law b z) →
      Upper (p + 3) b) :
    (∀ k, Universal n k → 5 * n - 13 ≤ k) ∧ Universal n (5 * n - 13) :=
  ⟨(bounds n hn).1, universal_5n_minus_13_of_cases n hn hSmall hDirect hIndirect⟩

#print axioms upper_to_atMost
#print axioms adjacent_dispatch
#print axioms universal_5n_minus_13_of_cases
#print axioms sharp_threshold_of_cases


/-- Direct-jump dispatch wired to `Top.topRestriction`: immediately restricts any
direct-jump counterexample (`12 ≤ p`, `∃ x < 3, b x = p + 2`) to the two cycle
permutations `201` (`slot 1 = 0, slot 2 = 1`) and `210` (`slot 1 = 1, slot 2 = 0`)
with `b 0 = p + 2`, `slot 3 = 2`, and `b 3 ≠ p + 2`. -/
theorem direct_dispatch {p : Nat} {b : Nat → Nat}
    (hp : 12 ≤ p) (h : Valid (p + 3) b) (s : Sync (p + 3) b)
    (top : ∃ x < 3, b x = p + 2)
    (h201 : ¬Upper (p + 3) b → b 0 = p + 2 → slot p b 3 = 2 → b 3 ≠ p + 2 →
      slot p b 1 = 0 → slot p b 2 = 1 → Upper (p + 3) b)
    (h210 : ¬Upper (p + 3) b → b 0 = p + 2 → slot p b 3 = 2 → b 3 ≠ p + 2 →
      slot p b 1 = 1 → slot p b 2 = 0 → Upper (p + 3) b) :
    Upper (p + 3) b := by
  apply Classical.byContradiction
  intro no
  obtain ⟨hb0, hs3, hne3, hperm⟩ := topRestriction (by omega) h s no top
  rcases hperm with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
  · exact no (h201 no hb0 hs3 hne3 hs1 hs2)
  · exact no (h210 no hb0 hs3 hne3 hs1 hs2)

/-- `Top.topRestriction` wired directly to `DoubleSupport.double201Support` for the
double-tail `201` subcase (`4 ≤ g`, `g % 3 = 1`, `g < p ≤ 2 * g`). -/
theorem direct_201_double_support {p g : Nat} {b : Nat → Nat}
    (hp : 12 ≤ p) (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (top : ∃ x < 3, b x = p + 2)
    (hg : 4 ≤ g) (hr : g % 3 = 1) (hl : g < p) (hh : p ≤ 2 * g)
    (b1 : b 1 = p + 2 - g) (b2 : b 2 ≤ 2)
    (hs2 : slot p b 2 = 1)
    (hu : slot p b (g + 3) = 0) :
    b 3 ≤ 2 ∨ g + 2 ≤ b 3 := by
  obtain ⟨hb0, hs3, _, _⟩ := topRestriction (by omega) h s no top
  exact DoubleSupport.double201Support h s no g hg hr hl hh hb0 b1 b2 hs2 hs3 hu

/-- `Top.topRestriction` wired directly to `DoubleSupport.double210Support` for the
double-tail `210` subcase (`4 ≤ g`, `g % 3 = 1`, `g < p ≤ 2 * g`). -/
theorem direct_210_double_support {p g : Nat} {b : Nat → Nat}
    (hp : 12 ≤ p) (h : Valid (p + 3) b) (s : Sync (p + 3) b) (no : ¬Upper (p + 3) b)
    (top : ∃ x < 3, b x = p + 2)
    (hg : 4 ≤ g) (hr : g % 3 = 1) (hl : g < p) (hh : p ≤ 2 * g)
    (b1 : b 1 ≤ 2) (b2 : b 2 = p + 2 - g)
    (hs1 : slot p b 1 = 1)
    (hu : slot p b (g + 3) = 1) :
    p = 2 * g ∧ b 2 = g + 2 ∧ b 1 = 2 ∧ b 3 ≤ g + 1 := by
  obtain ⟨hb0, hs3, hne3, _⟩ := topRestriction (by omega) h s no top
  have hjlt : b 3 < p + 2 := by
    have := h 3 (by omega)
    omega
  exact DoubleSupport.double210Support h s no g hg hr hl hh hb0 b1 b2 hjlt hs1 hs3 hu

/-- Refined `sharp_threshold_of_cases` whose direct-jump branch is already reduced
by `Top.topRestriction` to the `201` and `210` cycle permutations. -/
theorem sharp_threshold_of_split (n : Nat) (hn : 6 ≤ n)
    (hSmall : ∀ p, 3 ≤ p → p < 12 → ∀ b, Valid (p + 3) b → Sync (p + 3) b → Upper (p + 3) b)
    (h201 : ∀ p, 12 ≤ p → ∀ b, Valid (p + 3) b → Sync (p + 3) b → ¬Upper (p + 3) b →
      b 0 = p + 2 → slot p b 3 = 2 → b 3 ≠ p + 2 →
      slot p b 1 = 0 → slot p b 2 = 1 → Upper (p + 3) b)
    (h210 : ∀ p, 12 ≤ p → ∀ b, Valid (p + 3) b → Sync (p + 3) b → ¬Upper (p + 3) b →
      b 0 = p + 2 → slot p b 3 = 2 → b 3 ≠ p + 2 →
      slot p b 1 = 1 → slot p b 2 = 0 → Upper (p + 3) b)
    (hIndirect : ∀ p, 12 ≤ p → ∀ b, Valid (p + 3) b → Sync (p + 3) b →
      (∀ x < 3, b x ≠ p + 2) →
      (∃ t, 0 < t ∧ t < p ∧ Covered b t ∧ Sole b t ∧ Peak b t p ∧
        ¬Law b (t + 3) ∧ ∀ z ≤ p + 2, z ≠ t + 3 → Law b z) →
      Upper (p + 3) b) :
    (∀ k, Universal n k → 5 * n - 13 ≤ k) ∧ Universal n (5 * n - 13) :=
  sharp_threshold_of_cases n hn hSmall
    (fun p hp b hv hs htop =>
      direct_dispatch hp hv hs htop (h201 p hp b hv hs) (h210 p hp b hv hs))
    hIndirect

#print axioms direct_dispatch
#print axioms direct_201_double_support
#print axioms direct_210_double_support
#print axioms sharp_threshold_of_split


/-- Direct single-tail transfer wrapper calling `Single.reduced` for both
`201` and `210` cycle permutations (`12 ≤ p`). -/
theorem direct_single_tail {p : Nat} {b : Nat → Nat}
    (hp : 12 ≤ p)
    (b0 : b 0 = p + 2) (b1 : b 1 ≤ 2) (b2 : b 2 ≤ 2) (b3 : b 3 < p + 2)
    (hs3 : slot p b 3 = 2)
    (edges : ∀ i ≤ p + 2, i ≠ 3 → b i ≤ p + 2 ∧ (i ≥ 4 → b i ≤ 2 ∨ i ≤ b i + 1))
    (phases : (∀ i ≤ p + 2, i ≠ 3 → slot p b i = (2 + DoubleJump.phase i) % 3) ∨
              (∀ i ≤ p + 2, i ≠ 3 → slot p b i = (5 - DoubleJump.phase i) % 3)) :
    Upper (p + 3) b :=
  transfer (Single.reduced p b hp b0 b1 b2 b3 hs3 edges phases)

/-- Dispatch for the `201` branch wiring `Single.reduced` (single-tail) and
`Binary.adjacent201` (adjacent double-tail) directly. -/
theorem direct_201_dispatch {p : Nat} {b : Nat → Nat}
    (hp : 12 ≤ p) (h : Valid (p + 3) b)
    (b0 : b 0 = p + 2) (hs3 : slot p b 3 = 2) (hne3 : b 3 ≠ p + 2)
    (hSingle : b 1 ≤ 2 → b 2 ≤ 2 →
      (∀ i ≤ p + 2, i ≠ 3 → b i ≤ p + 2 ∧ (i ≥ 4 → b i ≤ 2 ∨ i ≤ b i + 1)) ∧
      (∀ i ≤ p + 2, i ≠ 3 → slot p b i = (2 + DoubleJump.phase i) % 3))
    (hAdj : (¬(b 1 ≤ 2 ∧ b 2 ≤ 2)) →
      Adjacent201.Model p b ∨ Upper (p + 3) b) :
    Upper (p + 3) b := by
  by_cases hst : b 1 ≤ 2 ∧ b 2 ≤ 2
  · have ⟨he, hp2⟩ := hSingle hst.1 hst.2
    have hb3lt : b 3 < p + 2 := by have := h 3 (by omega); omega
    exact direct_single_tail hp b0 hst.1 hst.2 hb3lt hs3 he (Or.inl hp2)
  · rcases hAdj hst with H | hu
    · exact adjacent201 H
    · exact hu

/-- Dispatch for the `210` branch wiring `Single.reduced` (single-tail) and
`Bridge.bottomHalfPlus` (adjacent `210` with `2*j ≤ p + 3`) directly. -/
theorem direct_210_dispatch {p : Nat} {b : Nat → Nat}
    (hp : 12 ≤ p) (h : Valid (p + 3) b)
    (b0 : b 0 = p + 2) (hs3 : slot p b 3 = 2) (hne3 : b 3 ≠ p + 2)
    (hSingle : b 1 ≤ 2 → b 2 ≤ 2 →
      (∀ i ≤ p + 2, i ≠ 3 → b i ≤ p + 2 ∧ (i ≥ 4 → b i ≤ 2 ∨ i ≤ b i + 1)) ∧
      (∀ i ≤ p + 2, i ≠ 3 → slot p b i = (5 - DoubleJump.phase i) % 3))
    (hRes : (¬(b 1 ≤ 2 ∧ b 2 ≤ 2)) →
      (∃ j, Adjacent.Model p j b ∧ 2 * j ≤ p + 3) ∨ Upper (p + 3) b) :
    Upper (p + 3) b := by
  by_cases hst : b 1 ≤ 2 ∧ b 2 ≤ 2
  · have ⟨he, hp2⟩ := hSingle hst.1 hst.2
    have hb3lt : b 3 < p + 2 := by have := h 3 (by omega); omega
    exact direct_single_tail hp b0 hst.1 hst.2 hb3lt hs3 he (Or.inr hp2)
  · rcases hRes hst with ⟨j, H, hle⟩ | hu
    · exact bottomHalfPlus H hle
    · exact hu

#print axioms direct_single_tail
#print axioms direct_201_dispatch
#print axioms direct_210_dispatch

end Binary
