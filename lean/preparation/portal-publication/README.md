# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sokolovs’s coherence damping question for complex hopping

## Original statement

    Let $\rho_{ABD}=\operatorname{Tr}_E(|\psi\rangle\langle\psi|)$ for adjacent blocks $A,B,D$ in that order and their complement $E$. Define the ordinary spin partial trace $\rho^{\mathrm{spin}}_{AD}=\operatorname{Tr}_B(\rho_{ABD})$ and the parity-twisted partial trace $\rho^{\mathrm{tw}}_{AD}=\operatorname{Tr}_B[(-1)^{N_B}\rho_{ABD}]$, where $N_B$ counts the occupied modes in $B$. For occupation configurations $x=(x_A,x_D)$ and $y=(y_A,y_D)$ on $A\cup D$, suppose $x_D$ and $y_D$ have different occupation parities. Does
    $$\left|(\rho^{\mathrm{tw}}_{AD})_{xy}\right|\le \left|(\rho^{\mathrm{spin}}_{AD})_{xy}\right|$$
    hold for every such pair, every such partition and every ground state of the quadratic Hamiltonian below when the hopping coefficients may be complex?

## Source or original work

    A. Sokolovs, Parity superselection obstructs monogamy of mutual information in free fermions, arXiv:2603.14154v2 (18 March 2026). §7, p. 9, “Open problems”, the complex-hopping part of the sentence beginning “Theorem 1 settles the coherence damping inequality”. See §3, pp. 2–4, Proposition 1 and Theorem 1, Eq. (7), for the traces and the inequality.

## Definitions and assumptions

    There are finitely many ordered fermionic modes. For each mode count $N$, let $h\in\mathbb C^{N\times N}$ be Hermitian and set $H=\sum_{j,k} h_{jk}c_j^\dagger c_k$, with $c_j$ the Jordan–Wigner annihilation operators in the occupation basis. The vector $\psi$ is a unit vector minimizing the energy expectation of $H$ over all unit vectors in the full Fock space. The lengths of the three adjacent blocks and the portions of $E$ to their left and right are nonnegative integers whose sum is $N$.
