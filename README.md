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

- **A. Woryna**, *"On the set of uniquely decodable codes with a given sequence of code word lengths"* (`https://arxiv.org/abs/1608.08381`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). arXiv pp. 1--2: codes as ordered sequences, UD and prefix definitions (ordered-tuple convention of the...
- **A. Woryna**, *"On the proportion of prefix codes in the set of three-element codes"* (`https://arxiv.org/abs/2005.00301`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Theorem 4 and Corollary 1 (arXiv p. 3): xi_{n,3} = alpha_n, never attained (alpha_n = 1 - 2/n for n >= 3...

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.
