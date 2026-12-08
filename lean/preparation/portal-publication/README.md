# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The spanning proportion for H-chromatic symmetric functions (Lin–Pierson, Question 4.2.10)

## Original statement

    For each positive integer $n$, let $p_H(n)$ be the proportion of isomorphism classes of undirected simple graphs $H$ on $n$ vertices for which the family $\{X_G^H : G\text{ is a simple graph on }n\text{ vertices}\}$ spans the degree-$n$ space $\Lambda^n_{\mathbb Q}$ of symmetric functions over $\mathbb Q$. Does $p_H(n)$ tend to $1$ as $n\to\infty$, as Lin and Pierson predict?

## Source or original work

    Shao Yuan Lin and Laura Pierson, Distinguishability and linear independence for H-chromatic symmetric functions, arXiv:2511.08665v1 (2025), DOI 10.48550/arXiv.2511.08665. §4.2, Question 4.2.10 and the conjectured limit following the table, p. 31. §1, pp. 1–2, defines the labeling sum.

## Definitions and assumptions

    Graphs are undirected, with neither loops nor multiple edges. For a fixed target $H$ on $n$ vertices, set $X_G^H=\sum_{f:G\to H}\sum_{\phi:V(H)\xrightarrow{\sim}[n]}\prod_{v\in V(G)}x_{\phi(f(v))}$, where $f$ ranges over graph homomorphisms. The sum is homogeneous of degree $n$ and symmetric in its $n$ variables. Its ordinary monomial coefficients, one for each partition of $n$, identify it with a degree-$n$ symmetric function. The numerator counts classes of $H$ for which these coefficient vectors span over $\mathbb Q$. The denominator counts all isomorphism classes of simple graphs on $n$ vertices, with equal weight per class. Lean defines the sequence on all natural numbers, which gives the same limit.
