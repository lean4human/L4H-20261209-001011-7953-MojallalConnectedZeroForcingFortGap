# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mojallal Question 6.2 on the unbounded zero forcing and fort number gap

## Original statement

    For a finite connected simple graph $G$, let $Z(G)$ be its zero forcing number, $\mathrm{ft}(G)$ its fort number, and $Z^*(G)$ its fractional zero forcing number. Is the gap $Z(G)-\mathrm{ft}(G)$ unbounded among such graphs with $Z^*(G)=Z(G)$?
    
    Equivalently, for every real $L$, does there exist such a graph $G$ with $Z^*(G)=Z(G)$ and $L<Z(G)-\mathrm{ft}(G)$?

## Source or original work

    Seyed Ahmad Mojallal, On two open problems concerning fractional zero forcing, arXiv:2612.08785v1, 5 December 2026. §6, p. 17, Question 6.2. The definitions are in §2, p. 2. Theorem 5.2 gives the corresponding unbounded gap for disjoint unions.

## Definitions and assumptions

    All graphs are finite, simple and undirected. The graph witnessing the gap must be connected. A fort is a nonempty vertex set $F$ such that every vertex outside $F$ has a number of neighbors in $F$ different from one. The zero forcing number $Z(G)$ is the minimum size of a vertex set meeting every fort. The fort number $\mathrm{ft}(G)$ is the maximum size of a pairwise disjoint family of forts. The fractional zero forcing number $Z^*(G)$ is the minimum total weight $\sum_{v\in V(G)} w_v$ over nonnegative weights with $\sum_{v\in F} w_v\ge 1$ for every fort $F$.
