# Lean-facing claims: four-word prefix-code proportion on every finite alphabet

Target `FourWordPrefixCodeProportionOnEveryFinite`; frozen statements in
`FourWordPrefixCodeProportionOnEveryFinite/Spec.lean` (sha256
`2c0dd5bd0429c2b70da447a0965971108688f324f9cc1963a43824c875fa2877`, 15 theorems:
the original 6 main/reduction theorems from `c56d792`, the 8 Draft 1 paper
lemmas `lem:basic` through `prop:lower`, and `two_families_at_four` covering
Draft 2 §6.5 `sec:b4`).

Scope ceiling: "Woryna's four-word infimum on every finite alphabet", plus the
longest-word reduction, the 8 supporting lemmas/proposition of the paper, and
the two extremal families at four letters (`sec:b4`). No uniqueness claim;
nothing for m >= 5 beyond Theorem B.

## Source

The informal statements are quoted verbatim, whitespace normalised, from
`sources/theorem.md` (which contains the original frozen statement plus the
verbatim Draft 1 `.tex` excerpts for `lem:basic` through `prop:lower` and the
verbatim Draft 2 `.tex` excerpt for `sec:b4`).

## Claims with a Spec theorem

| claim_id | is_main | informal_statement (verbatim in `sources/theorem.md`) | Spec theorem |
|---|---|---|---|
| C1 | true | "xi_{2,4} = 1/24." (Theorem A, 1) | `xi_two_four` |
| C2 | true | "xi_{b,4} = (1 - 2/b)^2 for every b >= 3." (Theorem A, 2) | `xi_four` |
| C3 | true | "Non-attainment: for every b >= 2 and every admissible L in Z_{>0}^4, rho_b(L) > xi_{b,4} (strict)." (Theorem A, 3) | `xi_four_lt_rho` |
| C4 | true | "For every b >= 2 and m >= 1, xi_{b,m+1} = inf { slack_b(L) * rho_b(L) : L in Z_{>0}^m, K_b(L) < 1 }." (Theorem B) | `xi_succ` |
| C5 | false | "(B-i) finitary lower bound: for every admissible (m+1)-profile L' there is an m-profile L with K_b(L) < 1 and rho_b(L') >= slack_b(L) rho_b(L)" (Lean split) | `slack_mul_rho_le` |
| C6 | false | "(B-ii) density: for every m-profile L with K_b(L) < 1 and every eps > 0 there is c with rho_b(L, c) < slack_b(L) rho_b(L) + eps." (Lean split) | `exists_rho_snoc_lt` |
| C7 | false | "Let $(w_1,\dots,w_m)$ be a code. \begin{enumerate}[label=(\alph*),leftmargin=*,nosep] \item If it is uniquely decodable, so is every sub-tuple $(w_{i_1},\dots,w_{i_k})$ with $i_1<\dots<i_k$. \item If it is a prefix code, it is uniquely decodable. \end{enumerate}" (`lem:basic`) | `isUD_subtuple_and_of_isPrefixFree` |
| C8 | false | "Let $P=(a_1,\dots,a_m)$ be a profile and $c\ge\max_i a_i$. Then $|\PR_b(P,c)|=b^c\,\sigma_b(P)\,|\PR_b(P)|$." (`lem:prcount`) | `prCount_snoc` |
| C9 | false | "For every profile $L$ the following are equivalent: $\UD_b(L)\ne\emptyset$; $\PR_b(L)\ne\emptyset$; $K_b(L)\le 1$." (`lem:kraft`) | `kraft_mcmillan_tfae` |
| C10 | false | "Let $P=(a_1,\dots,a_m)$ with $m\ge 1$, let $c\ge\max_i a_i$, and let $(P,c)$ be admissible. Then \begin{enumerate}[label=(\alph*),leftmargin=*,nosep] \item the slack satisfies $\sigma_b(P)\ge b^{-c}>0$, the count of codes satisfies $|\UD_b(P,c)|\le b^c|\UD_b(P)|$, and the count of prefix codes is $|\PR_b(P,c)|=b^c\sigma_b(P)|\PR_b(P)|$; \item $\rho_b(P,c)\ge \sigma_b(P)\rho_b(P)=f_b(P)$, with equality if and only if every $w\in X^c$ extends every code in $\UD_b(P)$ to a code in $\UD_b(P,c)$; \item if some $a_i=1$, then $|\UD_b(P,c)|\le (b^c-1)|\UD_b(P)|$, and hence $\rho_b(P,c)>f_b(P)$. \end{enumerate}" (`lem:onestep`) | `one_step_bound` |
| C11 | false | "Let $C=(v_1,\dots,v_m)$, $m\ge 1$, be a uniquely decodable code over $X$ with $K_b(C)<1$, and let $M=\max_i|v_i|$. Let $E_c$ be the number of $w\in X^c$ for which $\{C,w\}$ is uniquely decodable. Then $E_c/b^c\to 1$ as $c\to\infty$." (`lem:density`) | `tendsto_card_extending` |
| C12 | false | "Let $1\le j<b$ and $c\ge 1$. A tuple $(x_1,\dots,x_j,w)$ with $x_i\in X$ and $w\in X^c$ is uniquely decodable if and only if the $x_i$ are distinct and $w$ is not in $\{x_1,\dots,x_j\}^c$. Hence \begin{align*} |\UD_b(1^j,c)|&=\frac{b!}{(b-j)!}\,(b^c-j^c),\\ |\PR_b(1^j,c)|&=\frac{b!}{(b-j)!}\,b^c\Big(1-\frac{j}{b}\Big). \end{align*}" (`lem:oneletter`) | `one_letter_words` |
| C13 | false | "Let $b=2$ and write $F_n$ for the Fibonacci numbers, $F_1=F_2=1$. \begin{enumerate}[label=(\alph*),leftmargin=*,nosep] \item $|\UD_2(1,2)|=6$ and $|\PR_2(1,2,c)|=2^c$ for $c\ge 2$. \item $|\UD_2(1,2,c)|\le 6(2^c-F_{c+1})$ for every $c\ge 1$. \item $|\UD_2(1,2,3)|\le 20$. \end{enumerate}" (`lem:binary`) | `binary_one_two` |
| C14 | false | "For every $b\ge 2$ and every three-word profile $P$ with $K_b(P)<1$, $f_b(P)\ge T(b)$, with equality if and only if $b=4$ and $P$ is $(1,1,1)$." (`prop:lower`) | `three_word_lower_bound` |
| C15 | true | "Lemma~\ref{lem:oneletter} with $b=4$ and $j=3$ gives $|\UD_4(1,1,1,d)|=24(4^d-3^d)$ and $|\PR_4(1,1,1,d)|=6\cdot 4^d$, so \[ \rho_4(1,1,1,d)=\frac{1}{4\,(1-(3/4)^d)}, \] which decreases strictly to $1/4$; for example $\rho_4(1,1,1,2)=\val{rho4_d2}$ and $\rho_4(1,1,1,3)=\val{rho4_d3}$. On the other hand $f_4(1,1,c)>1/4$ for $c\ge 2$ and $f_4(1,1,c)\to 1/4$, while $\rho_4(1,1,c,d)\to f_4(1,1,c)$ as $d\to\infty$ by the proof of Theorem~\ref{thm:12}. So both families approach the infimum and neither attains it." (`sec:b4`) | `two_families_at_four` |

Every Spec theorem name above is in the namespace
`FourWordPrefixCodeProportionOnEveryFinite`. A parenthetical after a quote is
this file's gloss. The main results are Theorem A (three parts), Theorem B, and
the two extremal families at four letters (`sec:b4`, C15); C5 and C6 are the
two halves of Theorem B; C7 through C14 are the eight supporting lemmas and
proposition of the paper.

Where the Spec and the quoted sentence differ in extent or form (reading aid):
- C5–C6: unchanged from the first audit (`m = 0` included in Spec; rational `ε`
  in C6; existential `L` in C5).
- C7 (`lem:basic`): explicit standing hypotheses `2 ≤ b`, `1 ≤ m`, `∀ i, 0 < L i`;
  sub-tuples indexed by `StrictMono f` for `f : Fin k → Fin m`.
- C8 (`lem:prcount`): explicit standing hypotheses `2 ≤ b`, `1 ≤ m`,
  `∀ i, 0 < P i`; equality cast in `ℚ` (where `slack` lives).
- C9 (`lem:kraft`): explicit standing hypotheses `2 ≤ b`, `1 ≤ m`,
  `∀ i, 0 < L i`; three-way equivalence via `List.TFAE`.
- C10 (`lem:onestep`): explicit standing hypotheses `2 ≤ b`, `1 ≤ m`,
  `∀ i, 0 < P i`, `∀ i, P i ≤ c`, `Admissible b (m + 1) (Fin.snoc P c)`;
  (c)'s `|UD_b(P,c)| ≤ (b^c - 1)|UD_b(P)|` is cast in `ℚ` (avoiding `ℕ`
  truncating subtraction on `b^c - 1`).
- C11 (`lem:density`): explicit standing hypotheses `2 ≤ b`, `1 ≤ m`,
  `∀ i, 0 < L i`, `IsUD C`, `kraft b m L < 1`; `{C, w}` is an appended tuple
  `u : Code b (m + 1) (Fin.snoc L c)` agreeing with `C` on `Fin.castSucc i` and
  `w` on `Fin.last m`; `M = max_i |v_i|` is unused in the conclusion.
- C12 (`lem:oneletter`): explicit standing `2 ≤ b`, `1 ≤ j`, `j < b`, `1 ≤ c`;
  counts cast in `ℚ` so `b! / (b - j)!` and `1 - j / b` are exact rational
  arithmetic (and `b - j` never truncates since `j < b`).
- C13 (`lem:binary`): `Nat.fib` satisfies `Nat.fib 1 = Nat.fib 2 = 1`; part (b)
  casts `udCount` and `2^c - Nat.fib (c + 1)` in `ℤ` (avoiding `ℕ` truncating
  subtraction); profiles written via `![1, 2]`, `![1, 2, c]`, `![1, 2, 3]`.
- C14 (`prop:lower`): explicit `2 ≤ b`, `∀ i, 0 < P i`, `kraft b 3 P < 1`;
  `T(b)` inlined as `if b = 2 then (1 / 24 : ℚ) else (1 - 2 / (b : ℚ)) ^ 2`,
  matching `T(2) = 1/24` and `T(b) = (1 - 2t)^2` with `t = 1/b` for `b ≥ 3`.
- C15 (`sec:b4`): 0-binder conjunction of the seven mathematical statements in
  §6.5 (`rho_4(1,1,1,d) = 1/(4(1-(3/4)^d))` for `d ≥ 1`, strict decrease in
  `d ≥ 1`, limit `1/4` as `d → ∞`, `f_4(1,1,c) > 1/4` for `c ≥ 2`, limit
  `f_4(1,1,c) → 1/4`, limit `rho_4(1,1,c,d) → f_4(1,1,c)` as `d → ∞` for every
  `c ≥ 2`, and non-attainment `1/4 < rho` for both families). The intermediate
  counts `24(4^d - 3^d)` and `6 · 4^d` are already C12 (`one_letter_words`) at
  `b = 4, j = 3`, and the two `\val{...}` examples are unexpanded macros that
  are instances of the closed form.

### How the Spec reads each definition

Codes are tuples indexed by `Fin m` of `List.Vector (Fin b) (L i)`; unique
decodability is injectivity of concatenation on all finite index lists, the
empty list included; prefix-freeness compares the words at different indices,
equal words included. `rho` is a rational quotient of counts (`Nat.card`);
where `udCount` is 0 the quotient is 0, and `Admissible` excludes this case.
