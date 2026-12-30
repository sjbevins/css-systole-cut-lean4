module

public import CSSSystoleCut.Spec
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

/-!
# Elementary Linear Algebra over `𝔽₂` and CSS Basics

Establishes `rowsp H = (ker H)ᗮ` over `ZMod 2`, the degeneracy equivalence
`cut H x = 0 ↔ sys H x = ⊤`, and elementary CSS inequalities relating
`d_X`, `d_Z`, `cut`, and `sys`.
-/

@[expose] public section
namespace CSSSystoleCut
open Matrix

section BinaryHelpers

/-- Over `ZMod 2`, every element is `0` or `1`. -/
lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Over `ZMod 2`, `a ≠ 0 ↔ a = 1`. -/
lemma zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  fin_cases a
  · exact ⟨fun h => absurd rfl h, fun h => absurd h zero_ne_one⟩
  · exact ⟨fun _ => rfl, fun _ => one_ne_zero⟩

/-- Over `ZMod 2`, `a + a = 0`. -/
lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

/-- Over `ZMod 2`, `a + b = 0 ↔ a = b`. -/
lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  fin_cases a <;> fin_cases b
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => absurd h one_ne_zero, fun h => absurd h zero_ne_one⟩
  · exact ⟨fun h => absurd h one_ne_zero, fun h => absurd h one_ne_zero⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Over `ZMod 2`, `a = 0` iff `a ≠ 1`. -/
lemma zmod2_eq_zero_iff_ne_one (a : ZMod 2) : a = 0 ↔ a ≠ 1 := by
  fin_cases a
  · exact ⟨fun _ => zero_ne_one, fun _ => rfl⟩
  · exact ⟨fun h => absurd h one_ne_zero, fun h => absurd rfl h⟩

/-- Hamming weight is `0` iff the vector is `0`. -/
lemma hammingWt_eq_zero_iff {N : ℕ} (v : Fin N → ZMod 2) : hammingWt v = 0 ↔ v = 0 := by
  simp [hammingWt, Finset.filter_eq_empty_iff, funext_iff]

/-- Hamming weight of `0` is `0`. -/
lemma hammingWt_zero {N : ℕ} : hammingWt (0 : Fin N → ZMod 2) = 0 := by
  simp [hammingWt]

/-- Hamming weight of `Pi.single q 1` is `1`. -/
lemma hammingWt_single {N : ℕ} (q : Fin N) : hammingWt (Pi.single q (1 : ZMod 2)) = 1 := by
  unfold hammingWt
  have hset : (Finset.univ.filter fun p : Fin N =>
      (Pi.single q (1 : ZMod 2) : Fin N → ZMod 2) p ≠ 0) = {q} := by
    ext p
    by_cases hp : p = q <;> simp [hp, Pi.single_apply]
  rw [hset, Finset.card_singleton]

/-- Subadditivity of Hamming weight. -/
lemma hammingWt_add_le {N : ℕ} (u v : Fin N → ZMod 2) :
    hammingWt (u + v) ≤ hammingWt u + hammingWt v := by
  have hsub : (Finset.univ.filter fun q : Fin N => (u + v) q ≠ 0) ⊆
      (Finset.univ.filter fun q : Fin N => u q ≠ 0) ∪
      (Finset.univ.filter fun q : Fin N => v q ≠ 0) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union] at hq ⊢
    by_contra h
    push Not at h
    exact hq (by simp [h.1, h.2])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Hamming weight is bounded by the cardinality of any containing finset. -/
lemma hammingWt_le_card_of_subset {N : ℕ} (v : Fin N → ZMod 2) (S : Finset (Fin N))
    (hS : ∀ q, v q ≠ 0 → q ∈ S) : hammingWt v ≤ S.card := by
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  exact hS q hq

/-- `activeQubits H ≤ N`. -/
lemma activeQubits_le {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2)) :
    activeQubits H ≤ N := by
  simpa [activeQubits] using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin N)))
    (p := fun q => (colSupport H q).Nonempty))

/-- `cut H x` is achieved by some `u`. -/
lemma exists_cut_eq {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2)) (x : Fin N → ZMod 2) :
    ∃ u : Fin r → ZMod 2, hammingWt (x + Hᵀ.mulVec u) = cut H x := by
  have hmem := Finset.min'_mem
    (Finset.univ.image fun u : Fin r → ZMod 2 => hammingWt (x + Hᵀ.mulVec u))
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_univ _⟩)
  simpa [cut] using hmem

/-- `cut H x ≤ hammingWt (x + Hᵀ.mulVec u)` for all `u`. -/
lemma cut_le {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2)) (x : Fin N → ZMod 2)
    (u : Fin r → ZMod 2) : cut H x ≤ hammingWt (x + Hᵀ.mulVec u) :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))

/-- Adjoint identity for `dotProduct` and `mulVec`. -/
lemma dotProduct_transpose_mulVec {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2))
    (u : Fin r → ZMod 2) (z : Fin N → ZMod 2) :
    dotProduct (Hᵀ.mulVec u) z = dotProduct u (H.mulVec z) := by
  simp only [dotProduct, Matrix.mulVec, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
  ring

/-- Every element of `rowsp H` is orthogonal to `ker H`. -/
lemma dotProduct_eq_zero_of_rowsp {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2))
    {x z : Fin N → ZMod 2} (hx : ∃ u : Fin r → ZMod 2, x = Hᵀ.mulVec u)
    (hz : H.mulVec z = 0) : dotProduct x z = 0 := by
  rcases hx with ⟨u, rfl⟩
  rw [dotProduct_transpose_mulVec, hz, dotProduct_zero]

/-- Over any field `K`, `rowsp H = (ker H)ᗮ`. -/
private lemma rowsp_eq_ker_perp_field {K : Type*} [Field K] {r N : ℕ}
    (H : Matrix (Fin r) (Fin N) K) (x : Fin N → K) :
    (∃ u : Fin r → K, x = Hᵀ.mulVec u) ↔
      ∀ z : Fin N → K, H.mulVec z = 0 → dotProduct x z = 0 := by
  constructor
  · rintro ⟨u, rfl⟩ z hz
    have hadj : dotProduct (Hᵀ.mulVec u) z = dotProduct u (H.mulVec z) := by
      simp only [dotProduct, Matrix.mulVec, transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hadj, hz, dotProduct_zero]
  · intro horth
    let f : (Fin N → K) →ₗ[K] (Fin r → K) := Matrix.mulVecLin H
    let g : (Fin r → K) →ₗ[K] (Fin N → K) := Matrix.mulVecLin Hᵀ
    let dotMap : (Fin N → K) →ₗ[K] Module.Dual K (Fin N → K) :=
      { toFun := fun y =>
          { toFun := fun z => dotProduct y z
            map_add' := fun z1 z2 => dotProduct_add y z1 z2
            map_smul' := fun c z => by simp [dotProduct_smul] }
        map_add' := fun y1 y2 => LinearMap.ext fun z => add_dotProduct y1 y2 z
        map_smul' := fun c y => LinearMap.ext fun z => by simp [smul_dotProduct] }
    have hdot_inj : Function.Injective dotMap := by
      intro y1 y2 h
      ext q
      have hq := LinearMap.congr_fun h (Pi.single q 1)
      simpa [dotMap, dotProduct_single] using hq
    let S := (LinearMap.range g).map dotMap
    let T := (LinearMap.ker f).dualAnnihilator
    have hST : S ≤ T := by
      rintro _ ⟨y, ⟨u, rfl⟩, rfl⟩
      rw [Submodule.mem_dualAnnihilator]
      intro z hz
      change dotProduct (Hᵀ.mulVec u) z = 0
      have hadj : dotProduct (Hᵀ.mulVec u) z = dotProduct u (H.mulVec z) := by
        simp only [dotProduct, Matrix.mulVec, transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hadj, show H.mulVec z = 0 from hz, dotProduct_zero]
    have hfin_rank : Module.finrank K (LinearMap.range g) =
        Module.finrank K (LinearMap.range f) := Matrix.rank_transpose H
    have hfin_S : Module.finrank K S = Module.finrank K (LinearMap.range f) :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective dotMap hdot_inj
        (LinearMap.range g))).symm.trans hfin_rank
    have hfin_T : Module.finrank K T = Module.finrank K (LinearMap.range f) := by
      have h1 : Module.finrank K (LinearMap.ker f) + Module.finrank K T =
          Module.finrank K (Fin N → K) :=
        Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker f)
      have h2 := LinearMap.finrank_range_add_finrank_ker f
      omega
    have hEq : S = T := Submodule.eq_of_le_of_finrank_eq hST (hfin_S.trans hfin_T.symm)
    have hxT : dotMap x ∈ T := by
      rw [Submodule.mem_dualAnnihilator]
      intro z hz
      exact horth z hz
    rw [← hEq] at hxT
    rcases hxT with ⟨y, ⟨u, rfl⟩, hy⟩
    exact ⟨u, (hdot_inj hy).symm⟩

/-- Elementary duality over `𝔽₂`: `rowsp H = (ker H)ᗮ`. -/
lemma rowsp_eq_ker_perp {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2))
    (x : Fin N → ZMod 2) :
    (∃ u : Fin r → ZMod 2, x = Hᵀ.mulVec u) ↔
      ∀ z : Fin N → ZMod 2, H.mulVec z = 0 → dotProduct x z = 0 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact rowsp_eq_ker_perp_field H x

/-- Degeneracy equivalence (Lemma 1(b)): `cut H x = 0 ↔ oddCycles H x = ∅`. -/
lemma cut_eq_zero_iff_oddCycles_empty {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2))
    (x : Fin N → ZMod 2) :
    cut H x = 0 ↔ oddCycles H x = ∅ := by
  constructor
  · intro hcut
    rcases exists_cut_eq H x with ⟨u, hu⟩
    rw [hcut, hammingWt_eq_zero_iff] at hu
    have hx : x = Hᵀ.mulVec u := by
      ext q
      have hq := congr_fun hu q
      simp only [Pi.add_apply, Pi.zero_apply, zmod2_add_eq_zero_iff] at hq
      exact hq
    ext z
    simp only [oddCycles, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and]
    intro hz
    rw [dotProduct_eq_zero_of_rowsp H ⟨u, hx⟩ hz]
    decide
  · intro hemp
    have horth : ∀ z : Fin N → ZMod 2, H.mulVec z = 0 → dotProduct x z = 0 := by
      intro z hz
      rw [zmod2_eq_zero_iff_ne_one]
      intro h1
      have : z ∈ oddCycles H x := by
        simp [oddCycles, hz, h1]
      rw [hemp] at this
      exact Finset.notMem_empty z this
    rcases (rowsp_eq_ker_perp H x).mpr horth with ⟨u, rfl⟩
    have h0 : hammingWt (Hᵀ.mulVec u + Hᵀ.mulVec u) = 0 := by
      rw [hammingWt_eq_zero_iff]
      ext q
      exact zmod2_add_self _
    exact Nat.eq_zero_of_le_zero ((cut_le H _ u).trans (le_of_eq h0))

/-- Degeneracy equivalence: `cut H x = 0 ↔ sys H x = ⊤`. -/
lemma cut_eq_zero_iff_sys_eq_top_aux {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2))
    (x : Fin N → ZMod 2) :
    cut H x = 0 ↔ sys H x = ⊤ := by
  rw [cut_eq_zero_iff_oddCycles_empty]
  unfold sys
  split_ifs with h
  · simp [h.ne_empty]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- If `sys H x = (σ : ℕ∞)`, then `oddCycles H x` is nonempty and every element has weight `≥ σ`. -/
lemma le_hammingWt_of_sys_eq {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2))
    (x : Fin N → ZMod 2) {σ : ℕ} (hsys : sys H x = (σ : ℕ∞)) :
    (oddCycles H x).Nonempty ∧ ∀ z ∈ oddCycles H x, σ ≤ hammingWt z := by
  unfold sys at hsys
  split_ifs at hsys with h
  · have hσ : ((oddCycles H x).image hammingWt).min' (Finset.image_nonempty.mpr h) = σ := by
      exact_mod_cast hsys
    refine ⟨h, fun z hz => ?_⟩
    rw [← hσ]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem hammingWt hz)
  · simp at hsys

/-- If `sys H x = (σ : ℕ∞)`, then `1 ≤ σ`. -/
lemma one_le_of_sys_eq {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2))
    (x : Fin N → ZMod 2) {σ : ℕ} (hsys : sys H x = (σ : ℕ∞)) : 1 ≤ σ := by
  unfold sys at hsys
  split_ifs at hsys with h
  · have hσ : ((oddCycles H x).image hammingWt).min' (Finset.image_nonempty.mpr h) = σ := by
      exact_mod_cast hsys
    have hmem := Finset.min'_mem ((oddCycles H x).image hammingWt) (Finset.image_nonempty.mpr h)
    rw [hσ, Finset.mem_image] at hmem
    rcases hmem with ⟨z, hz, hw⟩
    by_contra hlt
    have hw0 : hammingWt z = 0 := by omega
    rw [hammingWt_eq_zero_iff] at hw0
    subst hw0
    simp [oddCycles] at hz
  · simp at hsys

/-- Coset invariance of `cut`. -/
lemma cut_congr_rowsp {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2))
    (x : Fin N → ZMod 2) (v : Fin r → ZMod 2) :
    cut H (x + Hᵀ.mulVec v) = cut H x := by
  apply le_antisymm
  · rcases exists_cut_eq H x with ⟨u, hu⟩
    calc cut H (x + Hᵀ.mulVec v)
        ≤ hammingWt ((x + Hᵀ.mulVec v) + Hᵀ.mulVec (v + u)) := cut_le H _ (v + u)
      _ = hammingWt (x + Hᵀ.mulVec u) := by
          congr 1; ext q
          simp only [Matrix.mulVec_add, Pi.add_apply]
          rw [add_assoc (x q), ← add_assoc ((Hᵀ.mulVec v) q), zmod2_add_self, zero_add]
      _ = cut H x := hu
  · rcases exists_cut_eq H (x + Hᵀ.mulVec v) with ⟨u, hu⟩
    calc cut H x
        ≤ hammingWt (x + Hᵀ.mulVec (v + u)) := cut_le H _ (v + u)
      _ = hammingWt ((x + Hᵀ.mulVec v) + Hᵀ.mulVec u) := by
          congr 1; ext q
          simp [Matrix.mulVec_add, add_assoc]
      _ = cut H (x + Hᵀ.mulVec v) := hu

/-- Every `z ∈ oddCycles` of an `X`-logical `x` is a nontrivial `Z`-logical (Lemma 1(d)). -/
lemma oddCycles_subset_zLogicals {mX mZ N : ℕ} (C : CSSCode mX mZ N)
    {x : Fin N → ZMod 2} (hx : x ∈ C.xLogicals) :
    oddCycles C.HX x ⊆ C.zLogicals := by
  intro z hz
  simp only [CSSCode.xLogicals, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  simp only [oddCycles, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  simp only [CSSCode.zLogicals, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hz.1, fun v hv => ?_⟩
  subst hv
  have hzero : dotProduct x (C.HZᵀ.mulVec v) = 0 := by
    rw [dotProduct_comm, dotProduct_transpose_mulVec, hx.1, dotProduct_zero]
  rw [hz.2] at hzero
  exact absurd hzero (by decide)

/-- An `X`-logical has nonempty `oddCycles C.HX x` and `C.zLogicals` (Lemma 1(b,d)). -/
lemma oddCycles_nonempty_of_xLogical {mX mZ N : ℕ} (C : CSSCode mX mZ N)
    {x : Fin N → ZMod 2} (hx : x ∈ C.xLogicals) :
    (oddCycles C.HX x).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hcut0 : cut C.HX x = 0 := (cut_eq_zero_iff_oddCycles_empty C.HX x).mpr hemp
  rcases exists_cut_eq C.HX x with ⟨u, hu⟩
  rw [hcut0, hammingWt_eq_zero_iff] at hu
  have hxeq : x = C.HXᵀ.mulVec u := by
    ext q
    have hq := congr_fun hu q
    simp only [Pi.add_apply, Pi.zero_apply, zmod2_add_eq_zero_iff] at hq
    exact hq
  simp only [CSSCode.xLogicals, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact hx.2 u hxeq

/-- For any `X`-logical `x`, `C.dZ ≤ hammingWt z` for every `z ∈ oddCycles C.HX x`. -/
lemma dZ_le_of_mem_oddCycles {mX mZ N : ℕ} (C : CSSCode mX mZ N)
    {x z : Fin N → ZMod 2} (hx : x ∈ C.xLogicals) (hz : z ∈ oddCycles C.HX x) :
    C.dZ ≤ hammingWt z := by
  have hzmem : z ∈ C.zLogicals := oddCycles_subset_zLogicals C hx hz
  have hzN : C.zLogicals.Nonempty := ⟨z, hzmem⟩
  unfold CSSCode.dZ
  simp only [hzN, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem hammingWt hzmem)

/-- For any `X`-logical `x`, `C.dX ≤ cut C.HX x`. -/
lemma dX_le_cut_of_xLogical {mX mZ N : ℕ} (C : CSSCode mX mZ N)
    {x : Fin N → ZMod 2} (hx : x ∈ C.xLogicals) :
    C.dX ≤ cut C.HX x := by
  rcases exists_cut_eq C.HX x with ⟨u, hu⟩
  have hmem : x + C.HXᵀ.mulVec u ∈ C.xLogicals := by
    simp only [CSSCode.xLogicals, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    constructor
    · rw [Matrix.mulVec_add, hx.1, zero_add, Matrix.mulVec_mulVec]
      have hcomm : C.HZ * C.HXᵀ = 0 := by
        have := congr_arg Matrix.transpose C.comm
        simpa [Matrix.transpose_mul] using this
      simp [hcomm]
    · intro v hv
      apply hx.2 (u + v)
      ext q
      have hq := congr_fun hv q
      simp only [Pi.add_apply, Matrix.mulVec_add] at hq ⊢
      have := congr_arg (· + (C.HXᵀ.mulVec u) q) hq
      simp only [add_assoc, zmod2_add_self, add_zero] at this
      rw [add_comm ((C.HXᵀ.mulVec v) q)] at this
      exact this
  unfold CSSCode.dX
  simp only [show C.xLogicals.Nonempty from ⟨_, hmem⟩, ↓reduceDIte]
  rw [← hu]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem hammingWt hmem)

/-- Swap `X` and `Z` sectors of a CSS code. -/
def CSSCode.swap {mX mZ N : ℕ} (C : CSSCode mX mZ N) : CSSCode mZ mX N where
  HX := C.HZ
  HZ := C.HX
  comm := by
    have := congr_arg Matrix.transpose C.comm
    simpa [Matrix.transpose_mul] using this

lemma CSSCode.swap_xLogicals {mX mZ N : ℕ} (C : CSSCode mX mZ N) :
    C.swap.xLogicals = C.zLogicals := rfl

lemma CSSCode.swap_zLogicals {mX mZ N : ℕ} (C : CSSCode mX mZ N) :
    C.swap.zLogicals = C.xLogicals := rfl

lemma CSSCode.swap_dX {mX mZ N : ℕ} (C : CSSCode mX mZ N) : C.swap.dX = C.dZ := rfl

lemma CSSCode.swap_dZ {mX mZ N : ℕ} (C : CSSCode mX mZ N) : C.swap.dZ = C.dX := rfl

lemma CSSCode.swap_hasLogical {mX mZ N : ℕ} (C : CSSCode mX mZ N) (hK : C.HasLogical) :
    C.swap.HasLogical := by
  rcases hK with ⟨x, hx⟩
  rcases oddCycles_nonempty_of_xLogical C hx with ⟨z, hz⟩
  exact ⟨z, oddCycles_subset_zLogicals C hx hz⟩

end BinaryHelpers

end CSSSystoleCut
end
