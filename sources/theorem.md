# Frozen statement — four-word-prefix-code-proportion-on-every-finite (P1)

Frozen 2026-11-30 by the pod manager from Stage-1 round1/IT01. Proof:
`object/proof.md`. Changes after freeze go through
the pod manager and are logged at the foot of this file.

## Definitions (Woryna 2018, arXiv:1804.02531, conventions kept exactly)

- Alphabet X with |X| = b, b >= 2. X^n = words of length n.
- A length profile is an ORDERED tuple L = (l_1, ..., l_m) of positive
  integers, m >= 1.
- A code with profile L is an ordered tuple (w_1, ..., w_m), w_i in X^{l_i}.
  Codes are sequences, not sets; a tuple with w_i = w_j for some i != j is
  never uniquely decodable and never prefix-free.
- UD_b(L): tuples (w_1..w_m) that are uniquely decodable, i.e. the monoid
  morphism {1..m}^* -> X^*, i -> w_i, is injective.
- PR_b(L): tuples with no w_i a prefix of w_j for i != j (equal words count
  as prefixes).
- K_b(L) = sum_i b^{-l_i} (Kraft sum); slack_b(L) = 1 - K_b(L).
- L is admissible iff UD_b(L) is nonempty (equivalently K_b(L) <= 1 by
  Kraft-McMillan; then PR_b(L) is nonempty too).
- rho_b(L) = |PR_b(L)| / |UD_b(L)| in Q, for admissible L.
- xi_{b,m} = inf { rho_b(L) : L in Z_{>0}^m admissible }.

## Theorem A (four-word infimum, every finite alphabet)

1. xi_{2,4} = 1/24.
2. xi_{b,4} = (1 - 2/b)^2 for every b >= 3.
3. Non-attainment: for every b >= 2 and every admissible L in Z_{>0}^4,
   rho_b(L) > xi_{b,4} (strict).

## Theorem B (longest-word reduction)

For every b >= 2 and m >= 1,
  xi_{b,m+1} = inf { slack_b(L) * rho_b(L) : L in Z_{>0}^m, K_b(L) < 1 }.

Lean split (addendum): (B-i) finitary lower bound: for every admissible
(m+1)-profile L' there is an m-profile L with K_b(L) < 1 and
rho_b(L') >= slack_b(L) rho_b(L) (take L = L' minus a longest length);
(B-ii) density: for every m-profile L with K_b(L) < 1 and every eps > 0
there is c with rho_b(L, c) < slack_b(L) rho_b(L) + eps. (B-ii) is the
costly part.

## Ingredients and their status

- Lemma 1 (one-step bound, PR(L,c) = b^c slack(L) PR(L) when c >= max L,
  UD(L,c) <= b^c UD(L)): original glue; Woryna 2020 uses the m = 2 case.
- Lemma 2 (density / completion: fixed finite code C with K(C) < 1, the
  fraction of w in X^c with C + w a code tends to 1): proved self-contained
  in object/proof.md. The Ehrenfeucht-Rozenberg 1986 completion lemma is a
  neighbour, [to check], NOT relied on.
- (1,1,c) count |UD_b(1,1,c)| = b(b-1)(b^c - 2^c): published, Woryna
  arXiv:2005.00301 Prop. 2. Only the trivial "<=" direction is needed for
  the lower bound.
- Binary (1,2,c) count |UD_2(1,2,c)| = 3*2^{c+1} - 2F_{c+4} - 2(c mod 2):
  Woryna 2020 Sec. 3. The proof also has a self-contained alternative
  (UD(1,2,c) <= 6(2^c - F_{c+1}) for c >= 4, exact UD = 20 at c = 3).
- m = 3 (xi_{b,3} = (b-2)/b, b > 2; 1/6 at b = 2; never attained) is
  Woryna 2020, not ours.

## Required in every write-up (stable-manager addendum)

- Non-attainment with the w = 0^d one-line proof (equality in Lemma 1 fails
  because x^d, x a one-letter codeword, has two parses).
- Cite Woryna arXiv:2005.00301 Prop. 2 for the (1,1,c) count: published,
  not new.
- Ehrenfeucht-Rozenberg completion lemma marked [to check].
- At b = 4 both (1,1,1,d) and (1,1,c,d) reach 1/4 in the limit (the
  3-profile (1,1,1) already has slack*rho = 1/4 exactly): claim NO
  uniqueness of an extremal family.

## Scope (do not inflate)

Settles m = 4 for every alphabet size, plus the general reduction. Woryna
2018 left xi_{b,m} open for all b >= 2, m >= 3; Woryna 2020 settled m = 3.
Xu-Zheng-Tian-Chen (DCC 2023, read via PR-0039) restricts to D/2-sequences,
a finite class at fixed m, and does not give these infima. A clean
short-note result, not a headline. No uniqueness claim. No claim for m >= 5
beyond Theorem B.

## Paper lemmas (Draft 1 .tex, verbatim)

The eight lemmas of the IT01 Draft 1 paper
(`papers/four-word-prefix-code-proportion-on-every-finite/draft1/`, landed
with 3c44f14), copied verbatim from its LaTeX source with their labels, so
that the Lean hardening of these lemmas binds its claims to this file. The
paper's conventions: $b\ge 2$; a profile is an ordered tuple of positive
integers with $m\ge 1$ entries. Notation used below, verbatim from the paper:

```latex
Write $f_b(L)=\sigma_b(L)\rho_b(L)$ when $K_b(L)<1$. Both values in
Theorems~\ref{thm:1} and~\ref{thm:2} come from a reduction that removes a longest word.

Throughout, $b\ge 2$, $t=1/b$, and $X$ has $b$ letters. For words $u,v$ we
write $uv$ for their concatenation and $|u|$ for the length of $u$. A
\emph{factor} of $v$ is a word $v'$ with $v=xv'y$ for some words $x,y$. For
a profile $P=(a_1,\dots,a_m)$ and an integer $c\ge 1$, $(P,c)$ is the profile
$(a_1,\dots,a_m,c)$; $1^j$ is the profile of $j$ ones. All four quantities
$|\UD_b(L)|$, $|\PR_b(L)|$, $K_b(L)$ and $\rho_b(L)$ are unchanged when the
entries of $L$ are permuted, since permuting the entries of each tuple is a
bijection that preserves both properties. We may and do sort profiles when
convenient.

By Theorem~\ref{thm:4} with $m=3$, $\xi_{b,4}$ is the infimum of $f_b(P)$
over three-word profiles $P$ with $K_b(P)<1$. Put $T(2)=1/24$ and
$T(b)=(1-2t)^2$ for $b\ge 3$. We show that $f_b(P)\ge T(b)$ for all such
$P$, with equality only when $b=4$ and $P$ is $(1,1,1)$
```

### lem:basic (.tex lines 169-176)

```latex
\begin{lemma}[Sub-tuples and prefix codes]\label{lem:basic}
Let $(w_1,\dots,w_m)$ be a code.
\begin{enumerate}[label=(\alph*),leftmargin=*,nosep]
\item If it is uniquely decodable, so is every sub-tuple
  $(w_{i_1},\dots,w_{i_k})$ with $i_1<\dots<i_k$.
\item If it is a prefix code, it is uniquely decodable.
\end{enumerate}
\end{lemma}
```

### lem:prcount (.tex lines 189-192)

```latex
\begin{lemma}[Prefix extensions]\label{lem:prcount}
Let $P=(a_1,\dots,a_m)$ be a profile and $c\ge\max_i a_i$. Then
$|\PR_b(P,c)|=b^c\,\sigma_b(P)\,|\PR_b(P)|$.
\end{lemma}
```

### lem:kraft (.tex lines 206-209)

```latex
\begin{lemma}[Kraft and McMillan]\label{lem:kraft}
For every profile $L$ the following are equivalent: $\UD_b(L)\ne\emptyset$;
$\PR_b(L)\ne\emptyset$; $K_b(L)\le 1$.
\end{lemma}
```

### lem:onestep (.tex lines 236-246)

```latex
\begin{lemma}[One-step bound]\label{lem:onestep}
Let $P=(a_1,\dots,a_m)$ with $m\ge 1$, let $c\ge\max_i a_i$, and let $(P,c)$
be admissible. Then
\begin{enumerate}[label=(\alph*),leftmargin=*,nosep]
\item the slack satisfies $\sigma_b(P)\ge b^{-c}>0$, the count of codes
  satisfies $|\UD_b(P,c)|\le b^c|\UD_b(P)|$, and the count of prefix
  codes is $|\PR_b(P,c)|=b^c\sigma_b(P)|\PR_b(P)|$;
\item $\rho_b(P,c)\ge \sigma_b(P)\rho_b(P)=f_b(P)$, with equality if and only if every $w\in X^c$ extends every code in $\UD_b(P)$ to a code in $\UD_b(P,c)$;
\item if some $a_i=1$, then $|\UD_b(P,c)|\le (b^c-1)|\UD_b(P)|$, and hence $\rho_b(P,c)>f_b(P)$.
\end{enumerate}
\end{lemma}
```

### lem:density (.tex lines 274-279)

```latex
\begin{lemma}[Density]\label{lem:density}
Let $C=(v_1,\dots,v_m)$, $m\ge 1$, be a uniquely decodable code over $X$
with $K_b(C)<1$, and let $M=\max_i|v_i|$. Let $E_c$ be the number of
$w\in X^c$ for which $\{C,w\}$ is uniquely decodable. Then $E_c/b^c\to 1$ as
$c\to\infty$.
\end{lemma}
```

### lem:oneletter (.tex lines 424-432)

```latex
\begin{lemma}[One-letter words and one long word]\label{lem:oneletter}
Let $1\le j<b$ and $c\ge 1$. A tuple $(x_1,\dots,x_j,w)$ with
$x_i\in X$ and $w\in X^c$ is uniquely decodable if and only if the $x_i$ are
distinct and $w$ is not in $\{x_1,\dots,x_j\}^c$. Hence
\begin{align*}
  |\UD_b(1^j,c)|&=\frac{b!}{(b-j)!}\,(b^c-j^c),\\
  |\PR_b(1^j,c)|&=\frac{b!}{(b-j)!}\,b^c\Big(1-\frac{j}{b}\Big).
\end{align*}
\end{lemma}
```

### lem:binary (.tex lines 463-470)

```latex
\begin{lemma}[Binary profile $(1,2,c)$]\label{lem:binary}
Let $b=2$ and write $F_n$ for the Fibonacci numbers, $F_1=F_2=1$.
\begin{enumerate}[label=(\alph*),leftmargin=*,nosep]
\item $|\UD_2(1,2)|=6$ and $|\PR_2(1,2,c)|=2^c$ for $c\ge 2$.
\item $|\UD_2(1,2,c)|\le 6(2^c-F_{c+1})$ for every $c\ge 1$.
\item $|\UD_2(1,2,3)|\le 20$.
\end{enumerate}
\end{lemma}
```

### prop:lower (.tex lines 542-545)

```latex
\begin{proposition}[Three-word lower bound]\label{prop:lower}
For every $b\ge 2$ and every three-word profile $P$ with $K_b(P)<1$,
$f_b(P)\ge T(b)$, with equality if and only if $b=4$ and $P$ is $(1,1,1)$.
\end{proposition}
```

### sec:b4 (Draft 2 .tex lines 818-830, verbatim)

```latex
\subsection{The two families at four letters}\label{sec:b4}

Lemma~\ref{lem:oneletter} with $b=4$ and $j=3$ gives
$|\UD_4(1,1,1,d)|=24(4^d-3^d)$ and $|\PR_4(1,1,1,d)|=6\cdot 4^d$, so
\[
  \rho_4(1,1,1,d)=\frac{1}{4\,(1-(3/4)^d)},
\]
which decreases strictly to $1/4$; for example
$\rho_4(1,1,1,2)=\val{rho4_d2}$ and $\rho_4(1,1,1,3)=\val{rho4_d3}$. On the
other hand $f_4(1,1,c)>1/4$ for $c\ge 2$ and $f_4(1,1,c)\to 1/4$, while
$\rho_4(1,1,c,d)\to f_4(1,1,c)$ as $d\to\infty$ by the proof of
Theorem~\ref{thm:12}. So both families approach the infimum and neither
attains it.
```

## Change log

- 2026-11-30 19:1xZ: frozen (pod manager).
- 2026-11-30 20:16Z: header now cites object/proof.md (a clean copy of the
  proof of record for the blind seat); statement unchanged.
- 2026-12-01 14:4xZ: added "Paper lemmas (Draft 1 .tex, verbatim)", the eight
  lemma statements of the Draft 1 paper with their labels, as the claim source
  for the Lean hardening of those lemmas (lean-factory); the frozen statement
  above is unchanged.
- 2026-12-01: added `sec:b4` (Draft 2 `.tex` lines 818-830, verbatim) for the
  two extremal families at four letters (`two_families_at_four`, C15); all
  preceding sections unchanged.
