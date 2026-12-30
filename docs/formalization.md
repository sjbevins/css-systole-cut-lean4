# Formalization Notes and Prose-to-Lean Correspondence

This document accompanies the Lean 4 formalization (`CSSSystoleCut/`) of *A Systole–Cut Inequality for CSS Codes with a Graph-Like Sector*. It summarizes the verification scope, how to read `Challenge.lean` and `CSSSystoleCut/Spec.lean`, the 1-to-1 correspondence with `manuscript/main.tex`, every minor bookkeeping bridge between prose and Lean, and the module index.

---

## Verification Scope

Every result in the main theorem chain (Sections II–IV and the $K_3$ witness in Section V of `manuscript/main.tex`) is formalized **unconditionally** in Lean 4 with zero external mathematical hypotheses and zero custom axioms:

| Manuscript Result | Lean 4 Declaration | Module | Status |
| :--- | :--- | :--- | :--- |
| **Lemma 1(b)** — Degeneracy equivalence $`\tau_H(x) = 0 \iff \sigma_H(x) = \infty`$ | `CSSSystoleCut.cut_eq_zero_iff_sys_eq_top` | `CSSSystoleCut.Main` | Proved (unconditional) |
| **Theorem 1(i)** — Sharp per-class bound | `CSSSystoleCut.per_class_systole_cut_sharp` | `CSSSystoleCut.Main` | Proved (unconditional) |
| **Theorem 1(ii)** — Log per-class bound $\tau_H(x)(\sigma - 1) \le 4m\ln(m + 1)$ | `CSSSystoleCut.per_class_systole_cut` | `CSSSystoleCut.Main` | Proved (unconditional) |
| **Theorem 2(i)** — Per-class CSS representative bound | `CSSSystoleCut.css_graph_like_class_bound` | `CSSSystoleCut.Main` | Proved (unconditional) |
| **Theorem 2(ii)** — $`d_X(d_Z - 1) \le 4n_X\ln(n_X + 1) \le 4N\ln(N + 1)`$ | `CSSSystoleCut.css_graph_like_distance_bound` | `CSSSystoleCut.Main` | Proved (unconditional) |
| **Theorem 2(iii)** — $`\min(d_X, d_Z) \le 1 + 2(N\ln(N + 1))^{1/2}`$ | `CSSSystoleCut.css_graph_like_min_distance_bound` | `CSSSystoleCut.Main` | Proved (unconditional) |
| **Theorem 2(iv)** — Symmetric $`Z`$-sector bound | `CSSSystoleCut.css_graph_like_Z_sector_bound` | `CSSSystoleCut.Main` | Proved (unconditional) |
| **Proposition 2** — $K_3$ witness ($m = 3$, $\tau = 1$, $\sigma = 3$, ratio $> 0.48$) | `CSSSystoleCut.triangle_tightness_witness` | `CSSSystoleCut.Main` | Proved (unconditional) |

The external literature comparisons in Section V (Evra–Kaufman–Zémor Ramanujan complexes giving $`d_X d_Z = \Theta(N \log N)`$, Hastings's edge-subdivision corollary giving $`\min(d_X, d_Z) = \Theta((N \log N)^{1/2})`$, the Alpert–Balitskiy–Guth systolic-geometry discussion, and the Bravyi–Terhal energy-barrier context) are cited/analytic discussion outside the Lean 4 target theorems.

---

## Reading `Challenge.lean` and `Spec.lean`

Verifying that the formal statements match Theorems 1–2 and Proposition 2 requires inspecting only [`Challenge.lean`](../Challenge.lean) (mirrored verbatim in [`CSSSystoleCut/Spec.lean`](../CSSSystoleCut/Spec.lean) without the eight unproved target theorems):

1. **Header and imports:** Lean 4 `module` header, `set_option autoImplicit false`, and four Mathlib-only imports (`Mathlib.Data.ZMod.Basic`, `Mathlib.Data.ENat.Basic`, `Mathlib.LinearAlgebra.Matrix.ConjTranspose`, `Mathlib.Analysis.SpecialFunctions.Pow.Real`).
2. **Core definitions:** `hammingWt`, `colSupport`, `IsGraphLike` (every column support has cardinality $\le 2$), `activeQubits` ($n_X = m$), `cut` (computable `Finset.min'` of $|x + H^{\mathsf{T}}u|$), `oddCycles` ($`Z_H(x)`$), and `sys` ($`\sigma_H(x) \in \mathbb{N}^\infty`$, equal to `⊤` iff $`Z_H(x) = \emptyset`$).
3. **CSS codes:** `CSSCode mX mZ N` carrying `HX`, `HZ`, and `comm : HX * HZᵀ = 0`, together with `xLogicals`, `zLogicals`, `HasLogical` ($K \ge 1$), `dX`, and `dZ`.
4. **Target theorems:** Eight public theorems matching `comparator.json` verbatim. Exact line counts, byte sizes, and LF SHA-256 digests are pinned in [`scripts/verify_all.sh`](../scripts/verify_all.sh).

---

## Prose-to-Lean Proof Correspondence

Both `manuscript/main.tex` and `CSSSystoleCut/` use the **simplified direct route**: parity-row augmentation $\to$ induced `SimpleGraph` with `edist` balls $\to$ shortest-walk potential telescoping inside well-founded region growing $\to$ elementary convexity inequalities. No spanning trees, forest decompositions, or cut-duality lemma are used.

| Manuscript Item | Proof Strategy | Lean Module & Key Declarations |
| :--- | :--- | :--- |
| **Defs. 1–2** (Sec. II) | Matrix column supports, `Finset.min'` cut/systole, CSS orthogonality. | [`Spec.lean`](../CSSSystoleCut/Spec.lean), [`Challenge.lean`](../Challenge.lean) |
| **Lemma 1(a)–(d)** (Sec. II) | Generic-field rank/dual-annihilator dimension count gives $\mathrm{rowsp}\thinspace H = (\ker H)^\perp$ over $\mathbb{F}_2$; degeneracy, coset invariance, CSS inclusions, sector swap. | [`LinearAlgebra.lean`](../CSSSystoleCut/LinearAlgebra.lean): `rowsp_eq_ker_perp`, `cut_eq_zero_iff_oddCycles_empty`, `cut_eq_zero_iff_sys_eq_top_aux`, `cut_congr_rowsp`, `oddCycles_subset_zLogicals`, `dZ_le_of_mem_oddCycles`, `dX_le_cut_of_xLogical`, `CSSCode.swap` |
| **Def. 3 & Lemma 2** (Sec. III) | Append parity row $`\sum_j H_{j,q}`$ to get even-column matrix preserving `activeQubits`, `ker`, `rowsp`, `cut`, `oddCycles`, `sys`. | [`ParityGraph.lean`](../CSSSystoleCut/ParityGraph.lean): `parityMat`, `isEvenColMat_parityMat`, `activeQubits_parityMat`, `mulVec_parityMat_eq_zero_iff`, `rowsp_parityMat_iff`, `cut_parityMat`, `sys_parityMat` |
| **Def. 4 & Lemma 3** (Sec. III) | Induced simple graph on $U$, `edist` balls, structural induction telescoping walk boundary to $`\mathbf{e}_a + \mathbf{e}_b`$ with weight $\le \mathrm{len}(p)$. | [`ParityGraph.lean`](../CSSSystoleCut/ParityGraph.lean): `inducedGraph`, `ball`, `adjCol`, `walkVec`, `mulVec_walkVec`, `hammingWt_walkVec_le`, `exists_walk_of_mem_ball` |
| **Lemma 4** (Sec. IV) | Disjoint partition $A(U) = I(U,B) \sqcup b(U,B) \sqcup A(U \setminus B)$ and ball growth $I(r) + b(r) \le I(r+1)$. | [`RegionGrow.lean`](../CSSSystoleCut/RegionGrow.lean): `activeIn_partition_card`, `ball_growth_le` |
| **Lemma 5** (Sec. IV) | Contradiction using $(1 + \varepsilon)^R = m + 1$ and $I(R) \le m$. | [`RegionGrow.lean`](../CSSSystoleCut/RegionGrow.lean): `exists_stopping_radius` |
| **Prop. 1** (Sec. IV) | Strong induction on $\lvert U \rvert$ setting $`u(w) = \langle x, \mathbf{w}(p_w) \rangle`$ on $B$ and recursing on $U \setminus B$; cases $\lvert b \rvert = 0$ and $\lvert b \rvert \ge 1$. | [`RegionGrow.lean`](../CSSSystoleCut/RegionGrow.lean): `region_grow_potential` |
| **Lemma 6(a)–(c)** (Sec. IV) | $e^{5/4} \le 7/2$ + `convexOn_exp`, case split on $\lambda = \ln(m + 1)/R$ at $5/4$, quadratic bound for $\min(a,b)$. | [`Calculus.lean`](../CSSSystoleCut/Calculus.lean): `exp_sub_one_le_two_mul`, `sharp_le_log_bound`, `min_le_one_add_two_sqrt` |
| **Theorems 1–2 & Prop. 2** (Secs. IV–V) | Parity-row reduction + zero-column cleanup, log conversion, CSS wrapper, swap symmetry, explicit $K_3$ calculation. | [`Main.lean`](../CSSSystoleCut/Main.lean): all 8 public theorems in `comparator.json` |

---

## Bookkeeping Bridges (Mirrored in Manuscript Appendix A)

1. **Index types and parity row:** $[r], [N]$ are modeled as `Fin r`, `Fin N`. The parity row $\infty$ in $\widehat{H}$ is `Fin.last r` inside `Fin (r + 1)`, with original rows embedded via `Fin.castSucc` and extensions constructed with `Fin.lastCases` and `Fin.snoc`.
2. **Finite minima vs. `sInf`:** `cut`, `sys`, `dX`, and `dZ` use computable `Finset.min'` over explicit finite images rather than `sInf`, avoiding empty-set junk values; `sys` takes values in `ℕ∞` (`WithTop ℕ`) so $\sigma_H(x) = \infty$ maps directly to `⊤`.
3. **Truncated subtraction and `ℕ`-to-`ℝ` casts:** To avoid truncated `Nat` subtraction on $\sigma - 1$, Theorem 1(ii) and Theorem 2(ii),(iv) state `(σ : ℝ) - 1` and `(C.dZ : ℝ) - 1` over $\mathbb{R}$, with explicit guards `2 ≤ σ` or `1 ≤ C.dZ` proved internally in `sharp_le_log_bound` and `css_graph_like_distance_bound`.
4. **Extended distance in balls:** Mathlib's `SimpleGraph.dist` evaluates to `0` on unreachable pairs; `ball` therefore uses `SimpleGraph.edist v w ≤ (r : ℕ∞)`, which automatically enforces reachability.
5. **Edge-column choice for walks:** For adjacent vertices $x \neq y$ in $G_U$, `adjCol` uses `Classical.choose` to pick a witnessing column $q(x,y)$ without requiring symmetry $q(x,y) = q(y,x)$, because walk telescoping (Lemma 3) uses only that $q(x,y)$ has exact support $\lbrace x, y \rbrace$.
6. **Binary arithmetic and decidability:** Elementary $\mathbb{F}_2$ identities ($a + a = 0$, $a + b = 0 \iff a = b$, $a \neq 0 \iff a = 1$) are proved by `fin_cases` with `rfl`, `zero_ne_one`, and `one_ne_zero` in `LinearAlgebra.lean`. Membership in `oddCycles`, `xLogicals`, and `zLogicals` is decidable via finite quantification over `Fin r → ZMod 2`.
7. **Transposition and sector swap:** `CSSCode.swap` exchanges `HX` and `HZ`, giving `swap.dX = C.dZ` and `swap.dZ = C.dX` by `rfl`; `swap.comm` applies `Matrix.transpose_mul` to `C.comm`.
8. **Numeric constants:** In Lemma 6(a), $e^{5/4} \le 7/2$ uses Mathlib's `Real.exp_one_lt_d9` plus `norm_num` on fourth/fifth powers. In Proposition 2, $0.48 \cdot 3\ln 4 < 2$ uses `Real.log_two_lt_d9`.
9. **Zero-column cleanup:** In Theorem 1(i), `per_class_systole_cut_sharp_even` handles inactive columns $q \notin A(V)$ separately from `region_grow_potential` via the weight-1 basis vector $`\mathbf{e}_q`$ ($1 < 2R$).
10. **Region-growing strong induction:** Instead of building a partition list $`B_1, \dots, B_s`$ and double-counting $`m_{\mathrm{out}} = \sum_i b_i`$, `region_grow_potential` runs `Nat.strong_induction_on` directly on `U.card`, splitting into cases $\lvert b(U, B) \rvert = 0$ and $\lvert b(U, B) \rvert \ge 1$.
11. **Generic-field duality helper:** To avoid typeclass-diamond unfolding between `CommRing` and `Field` instances on `ZMod 2`, Lemma 1(a) is proved as a private helper `rowsp_eq_ker_perp_field` over an arbitrary `[Field K]` and instantiated once with `Fact (Nat.Prime 2)`.
12. **Unused partition hypotheses:** In Lemma 4(a), `activeIn_partition_card` prefixes `_hE` and `_hBU` because the disjoint column partition holds set-theoretically for any matrix and any $B, U$.

---

## Pinned Specification Digests (LF)

- `Challenge.lean`: `165` physical lines (`135` non-empty), `7,771` bytes, SHA-256 `bd82b51731133cccefd9764f6dbe1ee57c023064d9be0695895231707c55985b`
- `CSSSystoleCut/Spec.lean`: `90` physical lines (`69` non-empty), `3,921` bytes, SHA-256 `7b6f7c9652e9acebf83c4470d1c8ba1a7414b224f70779415dc4924dd3edc670`

---

## Module Index

| File | Physical Lines | Non-empty LOC | Role |
| :--- | ---: | ---: | :--- |
| `Challenge.lean` | 165 | 135 | Self-contained Mathlib-only definitions and 8 unproved target theorems |
| `Solution.lean` | 10 | 7 | Re-exports all 8 proved theorems from `CSSSystoleCut.Main` |
| `CSSSystoleCut.lean` | 10 | 7 | Package entrypoint importing `Spec` and `Main` |
| `CSSSystoleCut/Spec.lean` | 90 | 69 | Exact mirror of `Challenge.lean` definitions (zero tactics) |
| `CSSSystoleCut/LinearAlgebra.lean` | 388 | 348 | $\mathbb{F}_2$ orthogonality, degeneracy, coset invariance, CSS basics, `swap` |
| `CSSSystoleCut/ParityGraph.lean` | 389 | 352 | Parity-row augmentation, induced `SimpleGraph`, `edist` balls, walk telescoping |
| `CSSSystoleCut/RegionGrow.lean` | 401 | 382 | Column partition, ball growth, stopping radius, strong-induction region growing |
| `CSSSystoleCut/Calculus.lean` | 124 | 115 | Convexity bound $e^y - 1 \le 2y$, log conversion, quadratic $\min(a,b)$ bound |
| `CSSSystoleCut/Main.lean` | 207 | 193 | Proofs and exports of all 8 public theorems (including $K_3$ witness) |
