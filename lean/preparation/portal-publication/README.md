# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Packing chromatic number of zero-saturated subcubic graphs with short local cycles

## Original statement

    Every finite simple undirected graph $G$ of maximum degree at most $3$ in which no two degree-three vertices are adjacent and every degree-three vertex lies on a cycle of length $3$ or $4$ has packing chromatic number $\chi_\rho(G)\le 4$.

## Source or original work

    Ayman El Zein and Maidoun Mortada, March 2026 preprint on local girth and packing colorings of subcubic graphs, version one. Section Five, Conjecture One, page twenty-three.

## Definitions and assumptions

    The local girth $g(v)$ of a vertex is the length of the shortest cycle containing it, with $g(v)=\infty$ if no cycle contains $v$. The condition $g_3(G)\le 4$ means that $g(v)\le 4$ for every vertex $v$ of degree $3$. Zero saturation means that every vertex of degree $3$ has zero neighbors of degree $3$.
    
    The conclusion means there is a vertex coloring $c\colon V(G)\to\{1,2,3,4\}$ such that any two distinct vertices $u,v$ of the same color $i$ satisfy $\operatorname{dist}_G(u,v)>i$. A color may go unused, and vertices in different components are at infinite distance.
