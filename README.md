# When Fair Greedy Capture Has Higher Distortion than Uniform Sortition

**Yuanhongde Wang** · Independent preprint · December 15, 2026

[Paper](paper/main.pdf) · [Source question](TARGET.md) · [Adversarial review](REVIEW.md) · [Lean proof](lean/Sortition.lean) · [Exact replay](verify.log) · [Status](STATUS.md)

**Fair Greedy Capture can have higher ex-ante distortion than uniform selection.** This answers the comparison proposed by Caragiannis, Micha and Peters in [ICML 2024, §8](https://raw.githubusercontent.com/mlresearch/v235/main/assets/caragiannis24a/caragiannis24a.pdf#page=9). A panel chooses the alternative with the smallest sum of distances to its members. Distortion compares the expected cost to the whole population with the population optimum.

## A six-agent reversal

There are three pairs of agents and three seats. Each pair is slightly closer internally than to the other pairs. Fair Greedy Capture must take one member per pair. Give each of the eight possible resulting panels an alternative that is cheap for exactly those three members. A ninth alternative is best for the population. Every other triple picks it.

| Comparison with six agents and three seats | Fair Greedy Capture | Uniform |
| --- | ---: | ---: |
| Same nine-alternative metric | 1999/1000 | 3499/2500 |
| Worst case over all nine-alternative metrics | 2 | ≤ 126/65 |
| Manhattan plane, agents as alternatives | 187/148 | 206/185 |

Both examples have unique panel and population minimizers. In the first one, every capture order leads to social cost 29985 against the optimum of 15000. Uniform sampling chooses one of those expensive panels with probability 8/20. The separate planar example follows the candidate restriction used in the source experiments.

## How many alternatives are necessary?

For a fair rule, the general upper bound is $3-2k/n$, where $n$ is the population and $k$ the panel size. The paper determines exactly when the worst-case supremum reaches this bound.

| Rule | Regime | Least number of alternatives |
| --- | --- | ---: |
| Uniform | $3\le k<n$ | $\binom{n}{k}+1$ |
| Fair Greedy Capture | $n=bk$, integers $b\ge2$, $k\ge3$ | $b^k+1$ |

The key step is quantitative. If two panels with very small slack choose the same alternative, some agent must be close to the optimum. Comparing panels that include and separate a pair of agents then bounds the other radii. This yields a strict gap below the threshold, even after taking a supremum. The source's Theorems 2 and 3 already give the common worst-case envelope when the number of alternatives is unrestricted.

## Reproduce

Run these commands from the repository root. Python 3 uses only the standard library. The Lean project pins Lean and Mathlib v4.35.0. The first Lean setup requires Elan, Git and access to the dependencies. All Lean commands below take the shared lock at `/tmp/math-sprint-lean-build.lock`.

```bash
python3 verification/verify.py > /tmp/sortition-verify.log
diff -u verify.log /tmp/sortition-verify.log
./lean/locked.sh lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Fintype.Powerset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
./lean/build.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

The PDF requires pdfLaTeX with AMS, geometry, booktabs, microtype and hyperref. The [Python checker](verification/verify.py) enumerates ordered metric triples, legal capture choices, uniform panels and minimizers. It also checks the conditional sampling counts in the uniform proof through ten agents.

### What Lean proves

* [Uniform.lean](lean/Sortition/Uniform.lean) bounds the uniform ratio by 1919/960 on **every** real pseudometric with six agents, three seats and nine alternatives. It permits any minimizing choices.
* [Witness.lean](lean/Sortition/Witness.lean) checks the full integer metric, the quota-two capture process at the first eligible radius, all winners, both costs and strict separation. The FGC example beats the formal uniform bound by 1/24000.
* [Sortition.lean](lean/Sortition.lean) prints the axiom dependencies. [The audit](lean/audit.py) checks the [build log](lean/build.log) and the project sources.

The paper proves the all-size theorems and the sharper 126/65 estimate. The formalization covers the fixed-count counterexample and universal separation. The Manhattan example has a direct calculation and a Python replay.

## Citation and license

See [CITATION.cff](CITATION.cff) and [LICENSE](LICENSE). Code and verification artifacts are MIT licensed. The manuscript is CC BY 4.0. AI assistance contributed to the proofs, writing and verification. This is an independent preprint addressing a question from ICML 2024.
