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

## Source attribution

Authors: Claude Gravel, Daniel Panario, David Thomson

Location: §4.1, Conjecture 1, printed p. 12 (PDF p. 12).

Gravel, Panario and Thomson define the composition in §2.1 and state Conjecture 1 in §4.1 after reporting a finite search. The TrureTuring dossier at commit 1161e97e2525bf5f234321685d4420c8c52f30a4 records a written proof for all parameters of the v3 conjecture.

Previous manuscript commit: `865122cb2280a05b526e82be183f43cc51cc53a8`

## 中文题面

设 $n$ 为任意正偶数，$Q\in\mathbb{F}_2[X]$ 为任意 $n$ 次不可约多项式，并令 $K=\mathbb{F}_2[X]/(Q)$。任取 $\beta\in K$，每一轮均使用同一个 $\beta$，定义
$$
s_k(x)=(x+\beta)^{2^n-2^k-1}\quad (0\le k<n),\qquad
s=s_{n-1}\circ\cdots\circ s_0 .
$$
猜想断言，$s$ 不含长度为 $2^n$ 的循环。

## 中文假设

系数映射把 $a=(a_0,\ldots,a_{n-1})\in\mathbb{F}_2^n$ 送到 $\sum_{i=0}^{n-1}a_iX^i$ 在 $K$ 中的剩余类。该映射把原文的扰动向量 $b$ 对应到 $\beta$，并把各轮 $\sigma_k$ 对应到 $s_k$。允许所有扰动，包括 $\beta=0$。先施加第 $0$ 轮 $s_0$。指数均为正整数，故公式也直接规定了 $x+\beta=0$ 时的取值。

$K$ 有 $2^n$ 个元素，且 $s$ 是置换。因此，$s$ 存在长度为 $2^n$ 的循环，当且仅当存在 $x\in K$，使对每个 $y\in K$，都存在满足 $0\le j<2^n$ 的整数 $j$，使得 $s^j(x)=y$。这里 $s^j$ 表示迭代 $j$ 次。
