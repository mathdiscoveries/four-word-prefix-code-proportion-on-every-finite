# Four-word prefix-code proportion on every finite alphabet

Lean 4 + Mathlib formalization packaged for the Palomar Registry (15 of 15 claims exact in pure-kernel Lean 4: zero `sorry`, zero `native_decide`, standard axioms only).

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/four-word-prefix-code-proportion-on-every-finite
- **Repository:** https://github.com/mathdiscoveries/four-word-prefix-code-proportion-on-every-finite
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **A. Woryna**, *"On the set of uniquely decodable codes with a given sequence of code word lengths"* ([arXiv:1608.08381](https://arxiv.org/abs/1608.08381), [arXiv:1804.02531](https://arxiv.org/abs/1804.02531), [doi:10.1016/j.dam.2018.02.026](https://doi.org/10.1016/j.dam.2018.02.026)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). arXiv pp. 1--2: codes as ordered sequences, UD and prefix definitions (ordered-tuple convention of the paper). ArXiv p. 2: Kraft--McMillan equivalence statement. , arXiv p. 6: formula. Published/alternate record: https://doi.org/10.1016/j.dam.2018.02.026. Preprint: https://arxiv.org/abs/1804.02531 (arXiv:1804.02531).
- **A. Woryna**, *"On the proportion of prefix codes in the set of three-element codes"* ([arXiv:2005.00301](https://arxiv.org/abs/2005.00301)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Theorem 4 and Corollary 1 (arXiv p. 3): xi_{n,3} = alpha_n, never attained (alpha_n = 1 - 2/n for n >= 3, alpha_2 = 1/6). Theorem 5 (p. 3): lim_{c} rho_n(1,1,c) = (n-2)/n for n > 2; Theorem 6.
- **J. Xu, Z. Zheng, K. Tian, and M. Chen**, *"Two properties of prefix codes and uniquely decodable codes"*, Des. Codes Cryptogr. 91 (2023), 3321--3330 ([doi:10.1007/s10623-023-01253-1](https://doi.org/10.1007/s10623-023-01253-1)) — Related prior work. It studies the finite subclass of (D/2)-sequences of length m over an even alphabet of size D >= 2 (Definition 1), bounds their prefix-code count (Theorem 1), and gives a lower bound on the prefix-code proportion for m >= 3 (Theorem 2). It does not determine xi_{b,m} over all length lists.
- **A. Ehrenfeucht and G. Rozenberg**, *"Each regular code is included in a maximal regular code"*, RAIRO Inform. Théor. Appl. 20 (1986), no. 1, 89--96 ([doi:10.1051/ita/1986200100891](https://doi.org/10.1051/ita/1986200100891)) — Classical background to the density lemma: Theorem 1 and Claim 1 (p. 91) add an unbordered word that is not a factor of C^* to a non-dense code; the disjoint-block count in the proof of Corollary 3 (p. 95) matches Step 5 of the density lemma in the companion paper (whereas the shipped Lean proof in `Density.lean`, `Woryna/Count.lean`, and `Woryna/Limit.lean` proves the same density limit by union-bounding length-k factors of C^* across all offsets and separately bounding words with long borders).
- **B. McMillan**, *"Two inequalities implied by unique decipherability"*, IRE Trans. Inform. Theory 2 (1956), no. 4, 115--116 ([doi:10.1109/TIT.1956.1056818](https://doi.org/10.1109/TIT.1956.1056818)) — Attribution for McMillan's inequality (Kraft sum at most one for uniquely decodable codes), which the companion paper reproves by the power-expansion argument and this package formalizes.
- **M. P. Schützenberger and R. S. Marcus**, *"Full decodable code-word sets"*, IRE Trans. Inform. Theory 5 (1959), no. 1, 12--15 ([doi:10.1109/TIT.1959.1057477](https://doi.org/10.1109/TIT.1959.1057477)) — Classical background to the density lemma (Theorems I--IV, pp. 13--14): proves the equivalence of maximality ("full"), factor-completeness ("completable", i.e. every word appears as a factor of C^*), and Kraft sum 1 for finite uniquely decodable codes. Specifically, Theorem IV (p. 14) argues by contrapositive that if a finite uniquely decodable code has a missing factor not occurring in C^*, appending an unbordered extension of that factor preserves unique decodability (so the code is not maximal); Theorem III (p. 14) uses a disjoint-block avoidance bound analogous to Step 5 of the density lemma in the companion paper (whereas the shipped Lean proof uses offset-by-offset factor counts and a separate long-border bound).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.
