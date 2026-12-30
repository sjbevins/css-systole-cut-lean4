module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

/-!
# A Systole-Cut Inequality for CSS Codes with a Graph-Like Sector: Challenge

Self-contained definitions and formal statements of the main theorems of
*A systole-cut inequality for CSS codes with a graph-like sector:
`d_X (d_Z - 1) <= 4 N ln(N + 1)`*.
Contains definitions and unproved target theorem statements only.
-/

@[expose] public section
namespace CSSSystoleCut
open Matrix

/-! ## Hamming Weight, Graph-Like Matrices, Cut, and Systole -/

/-- Hamming weight of a binary vector over `𝔽₂`. -/
def hammingWt {N : ℕ} (v : Fin N → ZMod 2) : ℕ :=
  (Finset.univ.filter fun q : Fin N => v q ≠ 0).card

/-- Set of check rows containing qubit `q`. -/
def colSupport {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2)) (q : Fin N) : Finset (Fin r) :=
  Finset.univ.filter fun i : Fin r => H i q ≠ 0

/-- A binary parity-check matrix is graph-like if every column has weight at most `2`. -/
def IsGraphLike {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2)) : Prop :=
  ∀ q : Fin N, (colSupport H q).card ≤ 2

/-- Number of active qubits meeting at least one check row (`n_X`, equal to non-loop edges `m`). -/
def activeQubits {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2)) : ℕ :=
  (Finset.univ.filter fun q : Fin N => (colSupport H q).Nonempty).card

/-- Minimum Hamming weight in the coset `x + rowsp H` (`τ_H(x)`, or `cut(α)`). -/
def cut {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2)) (x : Fin N → ZMod 2) : ℕ :=
  (Finset.univ.image fun u : Fin r → ZMod 2 => hammingWt (x + Hᵀ.mulVec u)).min'
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_univ _⟩)

/-- Finset of `x`-odd kernel vectors `Z_H(x) = {z ∈ ker H : ⟨x, z⟩ = 1}`. -/
def oddCycles {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2)) (x : Fin N → ZMod 2) :
    Finset (Fin N → ZMod 2) :=
  Finset.univ.filter fun z : Fin N → ZMod 2 => H.mulVec z = 0 ∧ dotProduct x z = 1

/-- Systole `σ_H(x) ∈ ℕ∞`: minimum Hamming weight in `Z_H(x)`, or `⊤` if `Z_H(x) = ∅`. -/
def sys {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2)) (x : Fin N → ZMod 2) : ℕ∞ :=
  if h : (oddCycles H x).Nonempty then
    (((oddCycles H x).image hammingWt).min' (Finset.image_nonempty.mpr h) : ℕ∞)
  else ⊤

/-! ## Binary CSS Codes -/

/-- A binary CSS code `CSS(H_X, H_Z)` on `N` qubits with `m_X` X-checks and `m_Z` Z-checks. -/
structure CSSCode (mX mZ N : ℕ) where
  /-- `X`-sector parity-check matrix `H_X`. -/
  HX : Matrix (Fin mX) (Fin N) (ZMod 2)
  /-- `Z`-sector parity-check matrix `H_Z`. -/
  HZ : Matrix (Fin mZ) (Fin N) (ZMod 2)
  /-- CSS orthogonality `H_X H_Zᵀ = 0`. -/
  comm : HX * HZᵀ = 0

/-- Nontrivial `X`-logicals `ker H_Z \ rowsp H_X`. -/
def CSSCode.xLogicals {mX mZ N : ℕ} (C : CSSCode mX mZ N) : Finset (Fin N → ZMod 2) :=
  Finset.univ.filter fun x => C.HZ.mulVec x = 0 ∧ ∀ u : Fin mX → ZMod 2, x ≠ C.HXᵀ.mulVec u

/-- Nontrivial `Z`-logicals `ker H_X \ rowsp H_Z`. -/
def CSSCode.zLogicals {mX mZ N : ℕ} (C : CSSCode mX mZ N) : Finset (Fin N → ZMod 2) :=
  Finset.univ.filter fun z => C.HX.mulVec z = 0 ∧ ∀ v : Fin mZ → ZMod 2, z ≠ C.HZᵀ.mulVec v

/-- `K ≥ 1`: existence of at least one nontrivial `X`-logical operator. -/
def CSSCode.HasLogical {mX mZ N : ℕ} (C : CSSCode mX mZ N) : Prop :=
  C.xLogicals.Nonempty

/-- `X`-distance `d_X = min {|x| : x ∈ ker H_Z \ rowsp H_X}` (`0` if `K = 0`). -/
def CSSCode.dX {mX mZ N : ℕ} (C : CSSCode mX mZ N) : ℕ :=
  if h : C.xLogicals.Nonempty then
    (C.xLogicals.image hammingWt).min' (Finset.image_nonempty.mpr h)
  else 0

/-- `Z`-distance `d_Z = min {|z| : z ∈ ker H_X \ rowsp H_Z}` (`0` if `K = 0`). -/
def CSSCode.dZ {mX mZ N : ℕ} (C : CSSCode mX mZ N) : ℕ :=
  if h : C.zLogicals.Nonempty then
    (C.zLogicals.image hammingWt).min' (Finset.image_nonempty.mpr h)
  else 0

/-! ## Target Theorems -/

/-- Degeneracy equivalence: `cut(H, x) = 0 ↔ sys(H, x) = ⊤`. -/
theorem cut_eq_zero_iff_sys_eq_top {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2))
    (x : Fin N → ZMod 2) :
    cut H x = 0 ↔ sys H x = ⊤ := by
  sorry

/-- Sharp per-class systole-cut inequality (Theorem 1(i)): for any graph-like `H` and
    `σ ≥ 2` bounding every `x`-odd kernel vector weight from below,
    `cut(H, x) ≤ m * min(1, (m + 1)^(1 / ⌊σ/2⌋) - 1)` where `m = activeQubits H`. -/
theorem per_class_systole_cut_sharp {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2))
    (x : Fin N → ZMod 2) (hG : IsGraphLike H) {σ : ℕ} (hσ : 2 ≤ σ)
    (hmin : ∀ z ∈ oddCycles H x, σ ≤ hammingWt z) :
    (cut H x : ℝ) ≤
      (activeQubits H : ℝ) *
        min 1 (((activeQubits H : ℝ) + 1) ^ (1 / ((σ / 2 : ℕ) : ℝ)) - 1) := by
  sorry

/-- Logarithmic per-class systole-cut inequality (Theorem 1(ii)):
    `cut(H, x) * (σ - 1) ≤ 4 m ln(m + 1)` whenever `sys(H, x) = σ`. -/
theorem per_class_systole_cut {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2))
    (x : Fin N → ZMod 2) (hG : IsGraphLike H) {σ : ℕ} (hsys : sys H x = (σ : ℕ∞)) :
    (cut H x : ℝ) * ((σ : ℝ) - 1) ≤
      4 * (activeQubits H : ℝ) * Real.log ((activeQubits H : ℝ) + 1) := by
  sorry

/-- Per-class CSS representative bound (Theorem 2(i)): for a graph-like `X`-sector with
    `K ≥ 1` and `d_Z ≥ 2`, every `X`-logical class has a representative of weight at most
    `n_X * min(1, (n_X + 1)^(1 / ⌊d_Z/2⌋) - 1)`. -/
theorem css_graph_like_class_bound {mX mZ N : ℕ} (C : CSSCode mX mZ N)
    (hG : IsGraphLike C.HX) (hK : C.HasLogical) (hdZ : 2 ≤ C.dZ)
    {x : Fin N → ZMod 2} (hx : x ∈ C.xLogicals) :
    (cut C.HX x : ℝ) ≤
      (activeQubits C.HX : ℝ) *
        min 1 (((activeQubits C.HX : ℝ) + 1) ^ (1 / ((C.dZ / 2 : ℕ) : ℝ)) - 1) := by
  sorry

/-- Main CSS distance bound (Theorem 2(ii)): for any CSS code with a graph-like
    `X`-sector and `K ≥ 1` (with no assumption on `H_Z`),
    `d_X (d_Z - 1) ≤ 4 n_X ln(n_X + 1) ≤ 4 N ln(N + 1)`. -/
theorem css_graph_like_distance_bound {mX mZ N : ℕ} (C : CSSCode mX mZ N)
    (hG : IsGraphLike C.HX) (hK : C.HasLogical) :
    (C.dX : ℝ) * ((C.dZ : ℝ) - 1) ≤
      4 * (activeQubits C.HX : ℝ) * Real.log ((activeQubits C.HX : ℝ) + 1) ∧
    4 * (activeQubits C.HX : ℝ) * Real.log ((activeQubits C.HX : ℝ) + 1) ≤
      4 * (N : ℝ) * Real.log ((N : ℝ) + 1) := by
  sorry

/-- Minimum-distance corollary (Theorem 2(iii)):
    `min(d_X, d_Z) ≤ 1 + 2 √(N ln(N + 1))`. -/
theorem css_graph_like_min_distance_bound {mX mZ N : ℕ} (C : CSSCode mX mZ N)
    (hG : IsGraphLike C.HX) (hK : C.HasLogical) :
    (min C.dX C.dZ : ℝ) ≤ 1 + 2 * Real.sqrt ((N : ℝ) * Real.log ((N : ℝ) + 1)) := by
  sorry

/-- Symmetric `Z`-sector CSS bound (Theorem 2(iv)): if `H_Z` is graph-like and `K ≥ 1`,
    then `d_Z (d_X - 1) ≤ 4 N ln(N + 1)`. -/
theorem css_graph_like_Z_sector_bound {mX mZ N : ℕ} (C : CSSCode mX mZ N)
    (hG : IsGraphLike C.HZ) (hK : C.HasLogical) :
    (C.dZ : ℝ) * ((C.dX : ℝ) - 1) ≤ 4 * (N : ℝ) * Real.log ((N : ℝ) + 1) := by
  sorry

/-- Concrete tightness/sanity witness on the triangle `K_3` (`m = 3`, `cut = 1`, `sys = 3`),
    achieving `cut(α) (sys(α) - 1) / (m ln(m + 1)) > 0.48`. -/
theorem triangle_tightness_witness :
    ∃ (H : Matrix (Fin 3) (Fin 3) (ZMod 2)) (x : Fin 3 → ZMod 2),
      IsGraphLike H ∧ activeQubits H = 3 ∧ cut H x = 1 ∧ sys H x = (3 : ℕ∞) ∧
      (0.48 : ℝ) * (activeQubits H : ℝ) * Real.log ((activeQubits H : ℝ) + 1) <
        (cut H x : ℝ) * ((3 : ℝ) - 1) := by
  sorry

end CSSSystoleCut
end
