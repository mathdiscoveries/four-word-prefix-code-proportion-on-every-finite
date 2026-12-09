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

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.
