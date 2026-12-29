# Sharp reset thresholds for binary automata with a three-cycle one-cluster letter

Jackson Collins and Mohan Hendrick

[Zenodo preprint and verification archives · DOI 10.5281/zenodo.25768659](https://doi.org/10.5281/zenodo.25768659)

[Manuscript (PDF)](paper/Manuscript.pdf) · [LaTeX](paper/manuscript.tex) · [Statement audit](STATEMENT_AUDIT.md) · [Citation](CITATION.cff)

A reset word sends every state to the same state. For synchronizing binary automata on \(n\ge6\) states with a letter having a unique cycle of length three, the largest minimum reset length is \(5n-13\). For a fixed such letter, equality is possible precisely when its maximum distance to the cycle is \(n-3\).

With a sink of size \(m\ge6\) and maximum entrance time \(D\) under the distinguished letter, the maximum is \(5m-13+D\). The base values for \(m=3,4,5\) are \(4,8,14\). The sharp bound in the paper is binary. Section 3 also gives a level bound for finite alphabets.

## Verify from a clean checkout

Run these commands at the repository root. The Python checks use only the standard library. Use Python 3.9 or later with assertions enabled. For Lean, install [elan](https://github.com/leanprover/elan) and put its shims on your PATH. The [toolchain pin](lean-toolchain) selects Lean 4.19.0 with its bundled Init and Std.

~~~sh
python3 research/check_direct.py
python3 research/small_sinks.py
lean --version
python3 research/verify_paper.py --statements statements.txt
~~~

The first command derives the exceptional tables, reconstructs the input domains and checks all branches of the [JSON certificates](research/reset_trees.json). It reports 174 direct trees and 5 equal-block trees, with 678 leaves in total. The second runs breadth-first search on subsets for every enumerated pair, returning the counts, maxima and attaining maps in Section 7.1.

The last command builds 105 dependency modules in a temporary directory, treats compiler warnings as errors and runs [kernel replay](Replay.lean) in a fresh Init + Std environment. It then runs [the statement and axiom queries](research/Statements.lean). The recorded build and replay took about 14 minutes on Apple silicon. Both Python checks completed in under a second. To use a local installation, set the environment variable LEAN to the path of its Lean executable. There is no Lake project or external Lean package dependency. The optional statements.txt is the output of the type and axiom queries.

## Where to start

| Result | Declaration and source |
| --- | --- |
| Binary maximum and fixed-letter criterion | [ThreeCycle.maximum, ThreeCycle.extremal_iff](proofs/ThreeCycle.lean) |
| Independent formulation using a list fold and an in-range target | [ThreeSpec.sharp](proofs/CheckThree.lean) |
| Binary level bound and shorter bound for branching | [ThreeCycle.Cycle.levelBound, ThreeCycle.Cycle.branching](proofs/Branching.lean) |
| Full path and its two cases | [Paper.fullTail, Paper.direct, Paper.indirect](research/Paper.lean) |
| Lower bound and exact witness | [Cluster.familyLower](proofs/Cluster.lean), [Audit.sharp](proofs/ClusterAudit.lean) |
| Sink upper bound and exact path extension | [Paper.sinkUpper, Paper.sharpPadding](research/Paper.lean) |
| Small sink sizes | [Exhaustive search](research/small_sinks.py) and Section 7.1 |

The [statement audit](STATEMENT_AUDIT.md) identifies the exact hypotheses, the scope of the machine checks and the steps supplied by the paper. Words act left to right, with false for the first letter and true for the second.

## Rebuild the manuscript

The [arXiv source directory](paper/arxiv_bundle/) contains a byte-identical copy of the single LaTeX source. The figures and bibliography are inline. From a temporary directory containing that file, run twice with a current TeX Live installation, or use Tectonic.

~~~sh
pdflatex -halt-on-error manuscript.tex
pdflatex -halt-on-error manuscript.tex
# Alternatively
tectonic manuscript.tex
~~~

The distributed PDF was built with Tectonic 0.17.0. A separate two-pass pdfLaTeX build from the extracted source archive also produced 29 pages. The output filename of either command is manuscript.pdf. The checked-in PDF is named Manuscript.pdf.

## Verification records and reuse

[Lean build and replay](logs/verify_paper.log) · [Axioms](logs/axioms.log) · [Certificates](logs/check_direct.log) · [Small sinks](logs/small_sinks.log)

The logs identify the verification input commit. The final prose audit corrected two word-length statements and extended the pair test to its lower endpoint. These edits changed the manuscript and its compiled copies only. The committed Lean sources, Python scripts and certificate data are byte-identical to the logged inputs. The verification scripts use a fresh temporary build, so run them from a writable checkout with sufficient temporary disk space. Use the manifest to verify the tracked release files with `sha256sum -c SHA256SUMS`, or `shasum -a 256 -c SHA256SUMS` on macOS.

[MIT](LICENSE) covers the code and data. The manuscript is [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Cite the authors and title using [CITATION.cff](CITATION.cff).
