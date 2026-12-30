# A Systole–Cut Inequality for CSS Codes with a Graph-Like Sector

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue.svg)](lean-toolchain)
[![License](https://img.shields.io/badge/License-Apache--2.0-green.svg)](LICENSE)
[![CI](https://github.com/sjbevins/css-systole-cut-lean4/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/sjbevins/css-systole-cut-lean4/actions/workflows/lean_ci.yml)

Unconditional Lean 4 formalization and companion manuscript ([`manuscript/main.pdf`](manuscript/main.pdf)) proving the per-class systole–cut inequality for graph-like binary parity-check matrices and the resulting distance bounds for arbitrary binary CSS codes with a graph-like sector and **no assumption** on the complementary check matrix beyond CSS commutativity. The bundled manuscript is being prepared for arXiv submission; feedback, corrections, and comments on either the Lean 4 proof or the preprint are welcome via [GitHub Issues](https://github.com/sjbevins/css-systole-cut-lean4/issues).

For a line-by-line guide to `Challenge.lean`, the 1-to-1 prose-to-Lean correspondence, and all bookkeeping bridges, see [`docs/formalization.md`](docs/formalization.md).

## Main Formalized Results

All eight public theorems in [`Challenge.lean`](Challenge.lean) are proved unconditionally in [`CSSSystoleCut/`](CSSSystoleCut/) and re-exported by [`Solution.lean`](Solution.lean) (0 `sorry`, 0 custom axioms, axiom footprint strictly `[propext, Classical.choice, Quot.sound]`):

1. **Degeneracy equivalence** (`CSSSystoleCut.cut_eq_zero_iff_sys_eq_top`): For every binary matrix $H$ and $x \in \mathbb{F}_2^N$, $`\tau_H(x) = 0 \iff \sigma_H(x) = \infty`$.
2. **Sharp per-class systole–cut inequality** (`CSSSystoleCut.per_class_systole_cut_sharp`): If every column of $H$ has weight $\le 2$ ($`m = n_X(H)`$ nonzero columns) and every $`z \in Z_H(x)`$ has weight $\ge \sigma \ge 2$, then
   $$\tau_H(x) \le m \min\lbrace 1,\thinspace (m + 1)^{1 / \lfloor \sigma / 2 \rfloor} - 1 \rbrace.$$
3. **Logarithmic per-class inequality** (`CSSSystoleCut.per_class_systole_cut`): Whenever $\sigma_H(x) = \sigma \in \mathbb{N}$,
   $$\tau_H(x)(\sigma - 1) \le 4 m \ln(m + 1).$$
4. **Per-class CSS representative bound** (`CSSSystoleCut.css_graph_like_class_bound`): For any $`\mathrm{CSS}(H_X, H_Z)`$ with graph-like $H_X$, $K \ge 1$, and $d_Z \ge 2$, every $`X`$-logical class has a representative of weight $`\le n_X \min\lbrace 1,\thinspace (n_X + 1)^{1 / \lfloor d_Z / 2 \rfloor} - 1 \rbrace`$.
5. **CSS distance product bound** (`CSSSystoleCut.css_graph_like_distance_bound`): For any $`\mathrm{CSS}(H_X, H_Z)`$ on $N$ qubits with graph-like $H_X$ and $K \ge 1$,
   $$d_X(d_Z - 1) \le 4 n_X \ln(n_X + 1) \le 4 N \ln(N + 1).$$
6. **Minimum-distance corollary** (`CSSSystoleCut.css_graph_like_min_distance_bound`):
   $$\min(d_X, d_Z) \le 1 + 2(N \ln(N + 1))^{1/2}.$$
7. **Symmetric $`Z`$-sector bound** (`CSSSystoleCut.css_graph_like_Z_sector_bound`): If $H_Z$ is graph-like and $K \ge 1$, then $`d_Z(d_X - 1) \le 4 N \ln(N + 1)`$.
8. **Triangle tightness witness** (`CSSSystoleCut.triangle_tightness_witness`): On $K_3$ ($m = 3$, $\tau = 1$, $\sigma = 3$), the ratio $\tau(\sigma - 1) / (m \ln(m + 1)) = 2 / (3 \ln 4) > 0.48$.

## Proof Route

The formalization and manuscript follow the same simplified proof strategy (no spanning trees, forest decompositions, or cut duality):

1. Append a parity row $\mathbf{1}^{\mathsf{T}} H$ to turn any graph-like matrix into an even-column matrix (column weights $0$ or $2$) without changing $\ker$, $\mathrm{rowsp}$, `cut`, `sys`, or `activeQubits`.
2. Form the induced `SimpleGraph` on any remaining vertex subset $U$ with extended-distance balls (`edist`), avoiding unreachable `dist = 0` artifacts.
3. Run well-founded strong induction on $\lvert U \rvert$, carving balls of radius $r < R = \lfloor \sigma / 2 \rfloor$ with boundary count $\le \varepsilon(I + 1)$ and simultaneously setting the potential $`u(w) = \langle x, \mathbf{w}(p_w) \rangle`$ along chosen walks; short-walk telescoping cancels $`(x + M^{\mathsf{T}}u)_q`$ on all interior columns.
4. Convert the sharp exponential bound to $4m \ln(m + 1)$ via convexity of $\exp$ on $[0, 5/4]$.

## Repository Layout

```text
css-systole-cut-lean4/
├── Challenge.lean                 # Mathlib-only definitions + 8 unproved target theorems
├── Solution.lean                  # Re-exports proved theorems from CSSSystoleCut.Main
├── CSSSystoleCut.lean             # Package entrypoint
├── CSSSystoleCut/
│   ├── Spec.lean                  # Exact mirror of Challenge.lean definitions
│   ├── LinearAlgebra.lean         # F_2 duality, degeneracy, CSS inclusions, swap
│   ├── ParityGraph.lean           # Parity row, induced SimpleGraph, walk telescoping
│   ├── RegionGrow.lean            # Partition, ball growth, stopping radius, strong induction
│   ├── Calculus.lean              # exp bound, log conversion, min-distance lemma
│   └── Main.lean                  # Proofs of all 8 public theorems
├── docs/formalization.md          # Scope, prose-to-Lean map, bookkeeping bridges
├── manuscript/                    # REVTeX 4.2 source, TikZ figures, BibTeX, main.pdf
├── scripts/                       # Source checks, digest/axiom verifier, comparator wrapper
├── comparator.json
├── formalization.yaml
├── lakefile.toml
├── lake-manifest.json
├── lean-toolchain
├── CITATION.cff
└── LICENSE                        # Apache-2.0
```

## Reproducing the Verification

```bash
git clone https://github.com/sjbevins/css-systole-cut-lean4.git
cd css-systole-cut-lean4
python3 scripts/check_lean_sources.py
./scripts/verify_all.sh
# On Linux with bubblewrap:
./scripts/verify_comparator.sh
```

| Check | Configuration |
| :--- | :--- |
| **Toolchain** | Lean `v4.36.0` · Mathlib4 `fc4f59e5` (`module` system, `autoImplicit = false`) |
| **Axioms** | `[propext, Classical.choice, Quot.sound]` (zero custom axioms) |
| **Comparator config** | [`comparator.json`](comparator.json) |
| **Metadata** | [`formalization.yaml`](formalization.yaml) |
| **CI workflow** | [`.github/workflows/lean_ci.yml`](.github/workflows/lean_ci.yml) (build, `leanchecker --fresh`, `lake comparator`, `nanoda`) |
| **Citation & License** | [`CITATION.cff`](CITATION.cff) · [`LICENSE`](LICENSE) |

## Authors

- **Samuel Bevins** — Department of Physics, William & Mary
- **Yunus Bidav** — Independent Researcher

## Acknowledgments

We thank the Mathlib4 community and the Lean FRO for open-source verification infrastructure. We acknowledge assistance from the **Gemini 4 Neon** agent swarm (Antigravity multi-agent framework) in simplifying the proof route and formalizing the theorems in Lean 4; see `automation.methods` in [`formalization.yaml`](formalization.yaml) for provenance details.
