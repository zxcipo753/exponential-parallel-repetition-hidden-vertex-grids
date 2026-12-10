# Exponential Parallel Repetition from Hidden Vertex Grids

**Authors:** Peiwei Wu, Qian Peng (corresponding author: `qianpeng@student.unimelb.edu.au`)

This repository contains the preprint, LaTeX source, standalone zero-Mathlib Lean 4 formalization (`HiddenBitGrid`, checked by `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda_bin` across 5,372 declarations), and pure-Python verification suite for **Exponential Parallel Repetition from Hidden Vertex Grids**.

## Main Results

- **Seven-question integer slice $S_7 = \{(x,y,z) \in \{0,1,2\}^3 : x+y+z=3\}$ (Theorem 1):** True exponential parallel repetition $\operatorname{val}_\mu(G^{\otimes n}) \le (1 - \lambda + \lambda r_{k_0})^n \le \exp(-c\lambda n / k_0^2)$ for every $n \ge 1$, every positive law $\mu$, and every imperfect fixed-answer game, where $k_0$ is the number of accepting central answer triples.
- **Exact full-diagonal characterization (Theorems 4–5):** For any finite incidence hypergraph and product latent factorization $\Phi$, full-diagonal complete grids give exponential repetition for a fixed game iff $\pi^*G$ on the canonical relation $C_\Phi$ is imperfect, and uniformly over all imperfect predicates iff $\pi \colon C_\Phi \to S$ has a local section.
- **Multi-fiber collision-class rate & certified families (Theorem 6 & Corollary 7):** Exponential rate $(1 + \max_t K_t)^{-(m-1)}$ across all connected binary-vertex graphs ($2^{|V|}-1$ questions), partitioned collapsed-diagonal hypergraphs, and coboundaries of finite right-Sidon sets in arbitrary (including non-abelian) groups.
- **Product closure (Theorem 8):** Exponential (and polynomial) repetition transfers from any core $S$ to playerwise products $S \times T$ with arbitrary coupled predicates whenever $T$ is grid-certifiable (including every fixed power $S_7^r$).
- **Sharp slice boundaries & predicate criteria (Sections 6–7; Proposition 9, Theorems 10–11, Propositions 12–14):** Classification of independent-vertex presentations of full slices $P_{m,c}$, Behrend $\exp(-C\sqrt{\log n})$ growing-answer lower bounds on all nondegenerate slices, an arc-consistent full-support $18/19$ incidence-parity game on $P_{5,6}$ defeating both $C_\Phi$ and every fixed exposed-difference graph, and general domain-pruning and connected-pair flag-synchronization criteria.

## Reproducing Verification

### 1. Standalone Python Verifiers (Python 3.8+, Standard Library Only)

```sh
python3 -I -B verify/verify_grid.py
python3 -O    verify/verify_grid.py
python3 -I -B verify/verify_slices.py
python3 -O    verify/verify_slices.py
python3 -I -B verify/verify_hidden_grid.py
python3 -O    verify/verify_hidden_grid.py
python3 -I -B verify/verify_tensor_and_conditioning.py
python3 -O    verify/verify_tensor_and_conditioning.py
```

### 2. Zero-Mathlib Lean 4.35.0 & Triple-Kernel Replay

From `lean4/` with `leanprover/lean4:v4.35.0` (zero Mathlib dependencies):

```sh
cd lean4
LEAN_NUM_THREADS=1 lake build
gzip -dk verification/hidden-bit-grid.ndjson.gz
leanchecker --from-export verification/hidden-bit-grid.ndjson
leanchecker-paranoid --from-export verification/hidden-bit-grid.ndjson
nanoda_bin verification/nanoda.json
```

See `lean4/verification/kernel-receipt.json` for exact module hashes, export digest (`0041186e402665c2bf678f2b20a098c1a277675d96e3d82241d6d1f881bc2558`), and the 5,372-declaration `nanoda_bin` pass record (axioms strictly `{propext, Classical.choice, Quot.sound}`).

## License

- Code and Lean 4 formalization: MIT License (see `LICENSE`).
- Preprint manuscript (`paper/`): CC-BY-4.0.
