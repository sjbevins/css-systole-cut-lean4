module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

/-!
# A Systole-Cut Inequality for CSS Codes with a Graph-Like Sector: Specification

Exact mirror of the definitions in `Challenge.lean` (definitions only, zero proof tactics).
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

end CSSSystoleCut
end
