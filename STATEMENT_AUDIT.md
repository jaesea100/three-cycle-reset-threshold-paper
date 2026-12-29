# Statement audit

This audit compares the paper with the Lean interfaces. The [queries](research/Statements.lean) ask Lean for each type and its transitive axioms after a clean build. The exact output is reproduced below. The [build log](logs/verify_paper.log) also contains the compiler output for the intermediate modules.

## Reading the types

- [TreeCore](proofs/TreeCore.lean) uses total maps on Fin n. A cycle has three distinct points with the specified transitions. OneCluster requires every state to reach that cycle. The first letter is false and the second is true. The head of a word acts first.
- Reset is pairwise equality of all outputs. Sync requires such a word to exist. Within requires a word of length **at most** the bound. [Exact](proofs/ThreeCycle.lean) requires a word of the stated length and a lower bound on every resetting word.
- [CheckThree](proofs/CheckThree.lean) gives a second specification with a fold over the word, a target in Fin n and a point of least period three reached by every state. Its equivalence lemmas link the two specifications.
- The natural-number encodings restrict the domain explicitly. Valid requires every image of a state below n to be below n. The standard first map preserves this domain. Hence the unrestricted natural-number output in Binary.Sync is necessarily in range for valid inputs.
- The size hypotheses prevent truncation in natural-number subtraction. In the full path, \(n=p+3\) and \(5(p+3)-13=5p+2\).

## Paper claims and boundaries

| Paper claim | Lean coverage |
| --- | --- |
| Section 3, level estimate | ThreeCycle.Cycle.levelBound assumes a specified cycle, a cover at time L, and synchronization. The bound is \(2n+3L-2\). A cover at the maximum distance follows because the cycle is invariant. The theorem is binary. The arbitrary finite alphabet argument is in the manuscript. |
| Theorem 1, maximum | ThreeCycle.maximum combines the universal upper bound and an attaining pair for every \(n\ge6\). Either letter can satisfy OneCluster. ThreeCycle.threshold and ThreeSpec.sharp characterize all valid uniform budgets. |
| Theorem 1, fixed first letter | ThreeCycle.extremal_iff fixes the cycle and assumes reachability from every state. The quantifier over the second letter is existential. [FirstHit](proofs/LongPath.lean) includes exclusion of all earlier visits. Each off-cycle state on a shortest path is distinct, so the maximum possible first hit is \(n-3\). |
| Theorem 1, shorter bound | [ThreeCycle.Cycle.branching](proofs/Branching.lean) applies when all states are on the cycle by \(n-4\), giving \(5n-14\). The full path is handled by relabeling in [ThreeCycle.upper](proofs/ThreeCycle.lean). |
| Section 5, full path | Paper.fullTail requires \(p\ge3\), a valid second map and synchronization. Paper.direct assumes some cycle state maps to \(p+2\). Paper.indirect assumes none does. These are complementary. Binary.first is the standard path in [BinaryCore](proofs/BinaryCore.lean). |
| Section 6, lower bound | Cluster.familyLower works in coordinates with the first two labels interchanged. Audit.sharp gives a word of length \(5n-13\) ending at 2 and a pair of unequal outputs for every shorter word. [ClusterAudit](proofs/ClusterAudit.lean) uses the original labels, with final second-letter image \((5-(n\bmod3))\bmod3\). |
| Theorem 2, upper bound | Paper.sinkUpper uses an injective embedding intertwining both letters. The restricted first letter is one-cluster and the full pair synchronizes. The entrance hypothesis requires every state to be in the embedded set after d applications of the first letter. It does not require d to be minimal. Taking the actual maximum first entrance time gives the paper's bound. |
| Theorem 2, equality | Paper.sharpPadding proves the exact reset length on \(m+d\) states for the specific [path extension](research/Sink.lean), with \(m\ge6\) and \(d\ge0\). The paper verifies the sink, the exact entrance depth and the extra copies for \(n>m+d\). Those structural properties and the maximizations over parameters are prose steps. |
| Section 7.1 | [small_sinks.py](research/small_sinks.py) checks the base values by exhaustive subset search. The paper supplies the labeling argument and attachment to the small bases. The search is a Python computation. |

The maximum theorem uses [Binary.sharpUnrestricted](proofs/Unrestricted.lean) for the full-path coordinates. Here “unrestricted” means an arbitrary valid second map with the standard first map. The separate Paper.fullTail interface packages the two cases using the same underlying proof modules. It is not a premise of ThreeCycle.maximum.

## Finite data and kernel replay

The [certificate checker](research/check_direct.py) constructs admissible image sets from the paper's hypotheses. Splitting a set by equality and inequality covers every choice at that node. At a leaf, the checker propagates all allowed images, which can overapproximate a fixed map. A singleton bound therefore suffices. Empty branches are vacuous. The checker verifies the length and target and counts all leaves, including those on empty branches.

The [replay program](Replay.lean) loads the Paper dependency closure, rejects new safe axioms and replays safe declarations in a fresh environment. It reports unsafe or partial entries separately. The theorem queries below report transitive axiom dependencies. They are distinct from the replay count. The [certificate checks](logs/check_direct.log) and [small-sink search](logs/small_sinks.log) run independently of Lean.

The recorded build compiled 105 modules. Kernel replay completed for 6,708 safe declarations out of 10,119 unique declarations. The remaining 3,411 entries were classified as unsafe or partial. All thirteen queried theorems report only propext, Classical.choice and Quot.sound.

## Exact Lean output

~~~text
ThreeCycle.Cycle.levelBound {n L : Nat} {a b : ThreeCycle.Letter n} (C : ThreeCycle.Cycle a)
  (cover : ThreeCycle.Covers C L) (sync : ThreeCycle.Sync a b) : ThreeCycle.Within a b (2 * n + 3 * L - 2)
ThreeCycle.maximum (n : Nat) (hn : 6 ≤ n) :
  (∀ (a b : Fin n → Fin n),
      ThreeCycle.OneCluster a ∨ ThreeCycle.OneCluster b →
        (∃ u, ThreeCycle.Reset a b u) → ∃ w, ThreeCycle.Reset a b w ∧ List.length w ≤ 5 * n - 13) ∧
    ∃ a b, ThreeCycle.OneCluster a ∧ ThreeCycle.Exact a b (5 * n - 13)
ThreeCycle.extremal_iff {n : Nat} {a : ThreeCycle.Letter n} (hn : 6 ≤ n) (C : ThreeCycle.Cycle a)
  (reach : ∀ (s : ThreeCycle.State n), ∃ k, C.On (ThreeCycle.power a k s)) :
  (∃ b, ThreeCycle.Exact a b (5 * n - 13)) ↔ ∃ s, C.FirstHit s (n - 3)
ThreeCycle.threshold (n k : Nat) (hn : 6 ≤ n) :
  (∀ (a b : Fin n → Fin n),
      ThreeCycle.OneCluster a ∨ ThreeCycle.OneCluster b → ThreeCycle.Sync a b → ThreeCycle.Within a b k) ↔
    5 * n - 13 ≤ k
ThreeCycle.eitherLetter {n : Nat} {a b : ThreeCycle.Letter n} (hn : 6 ≤ n)
  (one : ThreeCycle.OneCluster a ∨ ThreeCycle.OneCluster b) (sync : ThreeCycle.Sync a b) :
  ThreeCycle.Within a b (5 * n - 13)
ThreeSpec.sharp (n k : Nat) (hn : 6 ≤ n) :
  (∀ (a b : Fin n → Fin n),
      ThreeSpec.cluster a ∨ ThreeSpec.cluster b →
        (∃ u, ThreeSpec.reset a b u) → ∃ w, ThreeSpec.reset a b w ∧ w.length ≤ k) ↔
    5 * n - 13 ≤ k
Paper.fullTail (p : Nat) (hp : 3 ≤ p) (b : Nat → Nat) (valid : Binary.Valid (p + 3) b) (sync : Binary.Sync (p + 3) b) :
  ∃ w, w.length ≤ 5 * p + 2 ∧ ∃ z, ∀ (i : Nat), i < p + 3 → Binary.eval b w i = z
Paper.direct (p : Nat) (hp : 3 ≤ p) (b : Nat → Nat) (valid : Binary.Valid (p + 3) b) (sync : Binary.Sync (p + 3) b)
  (top : ∃ i, i < 3 ∧ b i = p + 2) : Binary.Upper (p + 3) b
Paper.indirect (p : Nat) (hp : 3 ≤ p) (b : Nat → Nat) (valid : Binary.Valid (p + 3) b) (sync : Binary.Sync (p + 3) b)
  (miss : ∀ (i : Nat), i < 3 → b i ≠ p + 2) : Binary.Upper (p + 3) b
Cluster.familyLower (p : Nat) (hp : 3 ≤ p) (w : Cluster.W) (hr : Cluster.Reset p w) : 5 * p + 2 ≤ List.length w
Audit.sharp (n : Nat) (hn : 6 ≤ n) :
  (∃ w, w.length = 5 * n - 13 ∧ ∀ (i : Nat), i < n → Audit.eval n w i = 2) ∧
    ∀ (w : List Bool), w.length < 5 * n - 13 → ∃ i, i < n ∧ ∃ j, j < n ∧ Audit.eval n w i ≠ Audit.eval n w j
Paper.sinkUpper {n m d : Nat} (hm : 6 ≤ m) (a b : ThreeCycle.Letter n) (aS bS : ThreeCycle.Letter m)
  (embed : Fin m → Fin n) (injective : ∀ (x y : Fin m), embed x = embed y → x = y)
  (left : ∀ (x : Fin m), a (embed x) = embed (aS x)) (right : ∀ (x : Fin m), b (embed x) = embed (bS x))
  (one : ThreeCycle.OneCluster aS) (sync : ThreeCycle.Sync a b)
  (enter : ∀ (x : ThreeCycle.State n), ∃ y, ThreeCycle.power a d x = embed y) : ThreeCycle.Within a b (5 * m - 13 + d)
Paper.sharpPadding (m d : Nat) (hm : 6 ≤ m) :
  Sink.Exact (Sink.extend (Sink.witness m) m (Sink.missingState m)) (m + d) (5 * m - 13 + d)
'ThreeCycle.Cycle.levelBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeCycle.maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeCycle.extremal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeCycle.threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeCycle.eitherLetter' depends on axioms: [propext, Classical.choice, Quot.sound]
'ThreeSpec.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.fullTail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.direct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.indirect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cluster.familyLower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.sinkUpper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.sharpPadding' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~
