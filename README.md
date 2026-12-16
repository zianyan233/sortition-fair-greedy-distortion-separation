# When Fair Greedy Capture Has Higher Distortion than Uniform Sortition

With six agents, three seats and nine alternatives, Fair Greedy Capture attains ex-ante distortion 1999/1000 on an explicit metric. Uniform selection has distortion at most 126/65 on every instance of those sizes. The paper also determines the minimum alternative counts needed for the general fair bound to be tight.

**Problem source:** [ICML 2024 · Ioannis Caragiannis, Evi Micha and Jannik Peters, §8, p. 9, ex-ante comparison](https://raw.githubusercontent.com/mlresearch/v235/main/assets/caragiannis24a/caragiannis24a.pdf#page=9). The reversal concerns both a single instance and the supremum over metrics at fixed counts. It does not change the unrestricted-alternative bound or address the separate ex-post distortion question. The general Fair Greedy Capture threshold assumes k ≥ 3 and n = bk with integral b ≥ 2.

[PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean](lean/Sortition/Witness.lean) · [Verification scope](STATUS.md)

By Yuanhongde Wang ([ORCID](https://orcid.org/0009-0002-0915-1481)). AI tools assisted research, writing and verification.
