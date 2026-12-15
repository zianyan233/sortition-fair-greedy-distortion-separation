STATUS: SOLVED

The [ICML 2024 §8 comparison](TARGET.md) has a negative answer. With six agents, three seats and nine alternatives, Fair Greedy Capture has ratio 1999/1000 on a metric where uniform selection has ratio 3499/2500. Even the supremum for uniform selection at those counts is below the exhibited Fair Greedy Capture ratio.

The [paper](paper/main.pdf) proves a 126/65 uniform upper bound at those counts and determines the exact number of alternatives needed to reach the fair upper bound for uniform selection with 3 ≤ k < n and Fair Greedy Capture with n = bk, b ≥ 2 and k ≥ 3. A separate example uses the agents as alternatives.

The [locked Lean 4.35.0 and Mathlib build](lean/build.log) passed with zero errors, zero warnings and zero proof placeholders. All 15 audited declarations use only standard axioms. Lean checks the six-agent counterexample and a universal bound of 1919/960 at the same counts, sufficient for strict worst-case separation. The sharper estimate and general threshold theorem are proved in the manuscript.

The [exact Python replay](verify.log) passed and reproduced byte for byte. See the [adversarial review](REVIEW.md) and [reproduction instructions](README.md). This is an independent preprint. The search for prior resolutions is documented in the target record and cannot establish priority conclusively.
