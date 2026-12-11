# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    La Piana’s quantum Birkhoff–von Neumann conjecture for the Petersen graph

## Original statement

    Let $\Gamma$ be the Petersen graph. Prove or disprove the conjecture
    $$
    \operatorname{mconv}(\mathcal{P}^{(\Gamma)}) \subsetneq \mathcal{M}^{(\Gamma)}.
    $$
    Explicitly, for every internal size $s\ge 1$ the level $\operatorname{mconv}(\mathcal{P}^{(\Gamma)})_s$ is contained in $\mathcal{M}^{(\Gamma)}_s$, and for some internal size $s\ge 1$ there exists $X\in\mathcal{M}^{(\Gamma)}_s$ with $X\notin\operatorname{mconv}(\mathcal{P}^{(\Gamma)})_s$.

## Source or original work

    Francesca La Piana, Graph Quantum Magic Squares and Free Spectrahedra, third arXiv version, March 2026. Question One dot Three on page three poses the question for a given graph. Section Four, subsection One, page twenty names the Petersen graph as a candidate for strict containment.

## Definitions and assumptions

    The Petersen graph has vertices $u_a,v_a$ indexed by $a\in\mathbb{Z}/5\mathbb{Z}$ and undirected edges $u_au_{a+1}$, $u_av_a$, and $v_av_{a+2}$ for every $a$. Write $i\sim j$ for adjacency.
    
    For each positive integer $s$, let $\mathcal{M}^{(\Gamma)}_s$ consist of the vertex-indexed block matrices $X=(X_{ij})$, with $X_{ij}\in\mathbb{C}^{s\times s}$ positive semidefinite, satisfying for all vertices $i,j$
    $$
    \sum_k X_{ik}=I_s,\qquad
    \sum_k X_{kj}=I_s,\qquad
    \sum_{k\sim j}X_{ik}=\sum_{k\sim i}X_{kj}.
    $$
    The family $\mathcal{P}^{(\Gamma)}$ has at level $s$ precisely the members of $\mathcal{M}^{(\Gamma)}_s$ with $X_{ij}^{2}=X_{ij}=X_{ij}^{*}$ for every $i,j$.
    
    A graded family whose matrices have Hermitian blocks is matrix convex if it is closed under the following combinations. For every finite number $m\ge 1$ of inputs, all positive input sizes $s_1,\ldots,s_m$ and every positive output size $t$, choose inputs $X^{(\ell)}$ from the corresponding family levels and matrices $V_\ell\in\mathbb{C}^{s_\ell\times t}$ with $\sum_{\ell=1}^m V_\ell^*V_\ell=I_t$. Then the block matrix with entries $\sum_{\ell=1}^m V_\ell^*X^{(\ell)}_{ij}V_\ell$ must belong to the family at level $t$. The matrix convex hull $\operatorname{mconv}(\mathcal{P}^{(\Gamma)})$ is the smallest such family containing $\mathcal{P}^{(\Gamma)}$ at every level.
