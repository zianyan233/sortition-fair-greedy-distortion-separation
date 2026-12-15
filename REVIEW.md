# Adversarial review

This is a self-review of the stated results. The [source](TARGET.md), [paper](paper/main.pdf), [exact replay](verify.log) and [Lean build](lean/build.log) distinguish the claims from the evidence for each.

## Could the result answer a different question?

**The paper defines distortion by a supremum.** A reversal on a single metric alone would leave that issue open. At fixed counts (6, 3, 9), the proof bounds every uniform instance by 126/65. Independently, the Lean proof bounds every uniform instance by 1919/960. The same single FGC instance beats both bounds. If the number of alternatives is unrestricted, the source's Theorems 2 and 3 already give equality of the two suprema for fixed population and panel sizes in the divisible regime. We make no claim of a strict reversal for that envelope.

**The experiment restricts alternatives to agents.** The block metric uses disjoint alternatives. Section 6 therefore gives a second example with the six agents themselves as alternatives. It establishes an instance reversal in the plane with Manhattan distances. The general worst-case theorem allows arbitrary alternatives, as in the source's model.

**The source already has a panel-specific construction.** Its Theorem 3 supplies one alternative per possible panel plus an optimum. This is sufficient for both algorithms to approach the same ceiling. The additional work here is forcing a smaller family by agent distances, proving necessity via slack and showing that even the supremum drops with fewer alternatives. No part of the comparison relies on a transcription issue or the last sampling step of Algorithm 1.

## Try to break the witnesses

1. **Test mixed triangles in both directions.** Increasing the between-block distance past twice the near cost would invalidate the construction. This caught a preliminary table during development. In the final table the cross-distance sum is at least 4998 and the absolute difference is at most 4997. Each same-class distance is 4997 or 4998. Lean checks the 15-point triangle predicate by kernel reduction. Python separately checks all 3375 ordered triples.
2. **Exploit capture ties.** At radius 4997 every eligible ball contains a whole surviving pair. Removal leaves intact pairs. The formal recursion checks the two-agent ball size and existence of a center at every reachable nonterminal state, beginning with all agents. Both possible representatives are explored. The Python replay determines radii from the order statistics of each remaining distance row and also branches on tied centers and boundary subsets. The 384 histories are paths through those choices, not equally weighted outcomes. At each reachable state the replay checks that every eligible block choice leads to the same conditional lottery.
3. **Force an adverse panel tie.** A transversal pays 7497 at its own alternative and 7500 at the population optimum. A different triple pays at least 12494 at that transversal alternative. The population costs are 15000 and 29985. All minimizing choices are strict, even on the twelve triples outside FGC's support.
4. **Change which points serve as candidates.** For the Manhattan example the verifier minimizes over all six points even if they were omitted from the selected triple. The pair distances are 2, 5 and 31 in capture order. The social-cost vector is (76, 84, 92, 74, 104, 98). There are no minimizer ties. The gap is 3/20.
5. **Give the selector access to alternatives.** No knowledge of alternatives is used in the capture order. The metric is specified in advance for the whole family of transversals. No alternative is added after seeing a draw.

## Try to break the upper bounds

**Check the slack signs.** Write the outside sum as the outside optimum cost plus the number of outsiders times the winner's distance to the optimum, less the outside errors. Substituting the inside identity gives coefficients 1+ρ, ρ and 1 for panel savings, inside errors and outside errors. Each is positive. The universal proof allows any minimizing choice, including ties.

**Allow coincident points.** A collision only controls one radius, which may be zero. No step divides by that radius. For uniform sampling the conditional swap bounds the excess of the population mean radius over the minimum. For FGC the pair bound propagates along a graph of diameter at most two. In Lean the six-agent argument uses the sum of slacks and a third agent distinct from the other two. Zero optimal cost is separately harmless because all agents then coincide with the optimum.

**Check the conditional law.** With the minimum-radius agent fixed, each output triple (new panel, retained agent, excluded agent) has exactly k−2 inverse choices of the incoming agent. The retained agent is uniform inside the new panel except for the fixed agent. The excluded agent is uniform outside it. The denominator n−k can be one and k−2 can be one. The verifier checks all these incidence counts through n=10. For larger n the counting proof applies unchanged.

**Check the numerical deduction.** At (6, 3, 9), at most eight of twenty panels can have slack strictly below the minimum radius. The swap coefficient is 25/24. Thus the mean radius is at most (25/24 + 5/3) times the mean slack. Dividing by total cost gives a loss of at least 4/65 from 2. In the formal bound the total cost is at most 48 times the sum of slacks. Dividing by 20 gives a loss of at least 1/960. The latter bound still leaves a strict margin of 1/24000.

**Try adaptive tie choices.** Conditional on a deterministic block policy, any two different draw paths permanently differ in the first block where the draws diverge. All leaves have equal probability. An agent outside the first block has conditional selection probability 1/b after each possible first draw. This supplies every edge needed for the diameter bound. Pre-sampling the policy's own random choices yields a mixture of such trees. The proof assumes the fresh uniform draws required by Algorithm 1.

**Confuse attainment with a supremum.** The lower constructions use positive perturbations tending to zero. Upper bounds below the thresholds have a fixed positive loss depending only on the counts. They exclude sequences approaching the ceiling as well as exact equality. Extra alternatives above the threshold are strictly dominated by the optimum at every agent.

## Scope of certification

Lean checks a complete separating example and a positive uniform margin at the same counts. It specializes capture to a two-agent quota at the verified radius. It does not implement a general-purpose sortition algorithm. The all-size threshold theorem, the sharper 126/65 bound and the planar example are proved in the manuscript. Python independently tests the examples and finite swap counts. Neither the priority search nor this review constitutes external peer review.
