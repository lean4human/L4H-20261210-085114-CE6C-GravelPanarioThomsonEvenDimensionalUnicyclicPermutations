# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gravel–Panario–Thomson Conjecture 1 on full cycles in even-dimensional compositions

## Original statement

    Let $n$ be any positive even integer and let $Q\in\mathbb{F}_2[X]$ be any irreducible polynomial of degree $n$. Put $K=\mathbb{F}_2[X]/(Q)$. For an arbitrary $\beta\in K$, use the same $\beta$ in every round and define
    $$
    s_k(x)=(x+\beta)^{2^n-2^k-1}\quad (0\le k<n),\qquad
    s=s_{n-1}\circ\cdots\circ s_0 .
    $$
    The conjecture asserts that $s$ has no cycle of length $2^n$.

## Source or original work

    Claude Gravel, Daniel Panario and David Thomson, Unicyclic strong permutations, arXiv:1809.03551v3 (11 July 2019). Journal DOI 10.1007/s12095-019-00384-4. §4.1, Conjecture 1, printed p. 12 (PDF p. 12).

## Definitions and assumptions

    The coefficient map sends $a=(a_0,\ldots,a_{n-1})\in\mathbb{F}_2^n$ to the class of $\sum_{i=0}^{n-1}a_iX^i$ in $K$. It identifies the paper's perturbation vector $b$ with $\beta$ and takes each round $\sigma_k$ to $s_k$. All perturbations, including $\beta=0$, are allowed. Round $s_0$ acts first. The exponents are positive integers, so the formula also specifies the value at $x+\beta=0$.
    
    The set $K$ has $2^n$ elements and $s$ is a permutation. A cycle of length $2^n$ would therefore cover all of $K$. Equivalently, it would provide a point $x\in K$ such that for every $y\in K$ there is an integer $j$ with $0\le j<2^n$ and $s^j(x)=y$, where $s^j$ denotes $j$ iterations.
