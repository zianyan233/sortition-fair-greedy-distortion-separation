# Reproduction and scope

For six agents, three seats and nine alternatives, the [paper](paper/main.pdf) exhibits a strict, tie-independent reversal. The Lean 4.33.1 proofs establish the metric, panel selection support, unique decisions and separating uniform ceiling 1919/960. All 15 [axiom probes](lean/axioms.log) use only standard axioms. The stronger 126/65 bound, general alternative thresholds and six-point Manhattan example are paper proofs. The exact standard-library Python replay enumerates metric triples, legal capture histories, panels and minimizers, then verifies the swap incidence counts for 3 ≤ k < n ≤ 10.

From the repository root:

```sh
python3 -I -B verification/verify.py
(cd lean && lake exe cache get)
bash lean/verify.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

The manuscript is not externally peer reviewed.
