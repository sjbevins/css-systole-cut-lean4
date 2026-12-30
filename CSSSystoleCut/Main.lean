module

public import CSSSystoleCut.RegionGrow
public import CSSSystoleCut.Calculus

set_option autoImplicit false

/-!
# Main Theorems for `CSSSystoleCut`

Exports the eight proved theorems matching `Challenge.lean` and `comparator.json`.
-/

@[expose] public section
namespace CSSSystoleCut
open Matrix

/-- Degeneracy equivalence: `cut(H, x) = 0 ↔ sys(H, x) = ⊤`. -/
theorem cut_eq_zero_iff_sys_eq_top {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2))
    (x : Fin N → ZMod 2) :
    cut H x = 0 ↔ sys H x = ⊤ :=
  cut_eq_zero_iff_sys_eq_top_aux H x

/-- Sharp per-class systole-cut inequality (Theorem 1(i)): for any graph-like `H` and
    `σ ≥ 2` bounding every `x`-odd kernel vector weight from below,
    `cut(H, x) ≤ m * min(1, (m + 1)^(1 / ⌊σ/2⌋) - 1)` where `m = activeQubits H`. -/
theorem per_class_systole_cut_sharp {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2))
    (x : Fin N → ZMod 2) (hG : IsGraphLike H) {σ : ℕ} (hσ : 2 ≤ σ)
    (hmin : ∀ z ∈ oddCycles H x, σ ≤ hammingWt z) :
    (cut H x : ℝ) ≤
      (activeQubits H : ℝ) *
        min 1 (((activeQubits H : ℝ) + 1) ^ (1 / ((σ / 2 : ℕ) : ℝ)) - 1) := by
  have hmin' : ∀ z ∈ oddCycles (parityMat H) x, σ ≤ hammingWt z := by
    simpa [oddCycles_parityMat] using hmin
  have h := per_class_systole_cut_sharp_even (parityMat H) (isEvenColMat_parityMat hG) x hσ hmin'
  simpa [cut_parityMat, activeQubits_parityMat] using h

/-- Logarithmic per-class systole-cut inequality (Theorem 1(ii)):
    `cut(H, x) * (σ - 1) ≤ 4 m ln(m + 1)` whenever `sys(H, x) = σ`. -/
theorem per_class_systole_cut {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2))
    (x : Fin N → ZMod 2) (hG : IsGraphLike H) {σ : ℕ} (hsys : sys H x = (σ : ℕ∞)) :
    (cut H x : ℝ) * ((σ : ℝ) - 1) ≤
      4 * (activeQubits H : ℝ) * Real.log ((activeQubits H : ℝ) + 1) := by
  have h1 : 1 ≤ σ := one_le_of_sys_eq H x hsys
  by_cases hσ2 : 2 ≤ σ
  · have ⟨_, hmin⟩ := le_hammingWt_of_sys_eq H x hsys
    have hsharp := per_class_systole_cut_sharp H x hG hσ2 hmin
    have hσ_sub_nn : (0 : ℝ) ≤ (σ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast h1
      linarith
    calc (cut H x : ℝ) * ((σ : ℝ) - 1)
        ≤ (activeQubits H : ℝ) *
            min 1 (((activeQubits H : ℝ) + 1) ^ (1 / ((σ / 2 : ℕ) : ℝ)) - 1) * ((σ : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right hsharp hσ_sub_nn
      _ ≤ 4 * (activeQubits H : ℝ) * Real.log ((activeQubits H : ℝ) + 1) :=
          sharp_le_log_bound (activeQubits H) σ hσ2
  · have hσ1 : σ = 1 := by omega
    subst hσ1
    simp only [Nat.cast_one, sub_self, mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (activeQubits H)]))

/-- Per-class CSS representative bound (Theorem 2(i)): for a graph-like `X`-sector with
    `K ≥ 1` and `d_Z ≥ 2`, every `X`-logical class has a representative of weight at most
    `n_X * min(1, (n_X + 1)^(1 / ⌊d_Z/2⌋) - 1)`. -/
theorem css_graph_like_class_bound {mX mZ N : ℕ} (C : CSSCode mX mZ N)
    (hG : IsGraphLike C.HX) (_hK : C.HasLogical) (hdZ : 2 ≤ C.dZ)
    {x : Fin N → ZMod 2} (hx : x ∈ C.xLogicals) :
    (cut C.HX x : ℝ) ≤
      (activeQubits C.HX : ℝ) *
        min 1 (((activeQubits C.HX : ℝ) + 1) ^ (1 / ((C.dZ / 2 : ℕ) : ℝ)) - 1) :=
  per_class_systole_cut_sharp C.HX x hG hdZ fun _ hz => dZ_le_of_mem_oddCycles C hx hz

/-- Main CSS distance bound (Theorem 2(ii)): for any CSS code with a graph-like
    `X`-sector and `K ≥ 1` (with no assumption on `H_Z`),
    `d_X (d_Z - 1) ≤ 4 n_X ln(n_X + 1) ≤ 4 N ln(N + 1)`. -/
theorem css_graph_like_distance_bound {mX mZ N : ℕ} (C : CSSCode mX mZ N)
    (hG : IsGraphLike C.HX) (hK : C.HasLogical) :
    (C.dX : ℝ) * ((C.dZ : ℝ) - 1) ≤
      4 * (activeQubits C.HX : ℝ) * Real.log ((activeQubits C.HX : ℝ) + 1) ∧
    4 * (activeQubits C.HX : ℝ) * Real.log ((activeQubits C.HX : ℝ) + 1) ≤
      4 * (N : ℝ) * Real.log ((N : ℝ) + 1) := by
  constructor
  · rcases hK with ⟨x, hx⟩
    have hne : (oddCycles C.HX x).Nonempty := oddCycles_nonempty_of_xLogical C hx
    have hsys_eq : sys C.HX x =
        ((((oddCycles C.HX x).image hammingWt).min' (Finset.image_nonempty.mpr hne) : ℕ) : ℕ∞) := by
      simp [sys, hne]
    set σ := ((oddCycles C.HX x).image hammingWt).min' (Finset.image_nonempty.mpr hne)
    have hdX_le : C.dX ≤ cut C.HX x := dX_le_cut_of_xLogical C hx
    have hdZ_le : C.dZ ≤ σ := by
      have hmem := Finset.min'_mem ((oddCycles C.HX x).image hammingWt) (Finset.image_nonempty.mpr hne)
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨z, hz, hw⟩
      rw [show σ = hammingWt z from hw.symm]
      exact dZ_le_of_mem_oddCycles C hx hz
    have hdZ_pos : 1 ≤ C.dZ := by
      have hz := oddCycles_subset_zLogicals C hx hne.choose_spec
      unfold CSSCode.dZ
      simp only [show C.zLogicals.Nonempty from ⟨_, hz⟩, ↓reduceDIte]
      have hmem := Finset.min'_mem (C.zLogicals.image hammingWt)
        (Finset.image_nonempty.mpr ⟨_, hz⟩)
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨z0, hz0, hw0⟩
      by_contra hlt
      have h0 : hammingWt z0 = 0 := by omega
      rw [hammingWt_eq_zero_iff] at h0
      subst h0
      simp only [CSSCode.zLogicals, Finset.mem_filter, Finset.mem_univ, true_and] at hz0
      exact hz0.2 0 (by simp)
    have hcut_nn : (0 : ℝ) ≤ (cut C.HX x : ℝ) := Nat.cast_nonneg _
    have hdZ_sub_nn : (0 : ℝ) ≤ (C.dZ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (C.dZ : ℝ) := by exact_mod_cast hdZ_pos
      linarith
    calc (C.dX : ℝ) * ((C.dZ : ℝ) - 1)
        ≤ (cut C.HX x : ℝ) * ((σ : ℝ) - 1) := by
          apply mul_le_mul
          · exact_mod_cast hdX_le
          · linarith [show (C.dZ : ℝ) ≤ (σ : ℝ) by exact_mod_cast hdZ_le]
          · exact hdZ_sub_nn
          · exact hcut_nn
      _ ≤ 4 * (activeQubits C.HX : ℝ) * Real.log ((activeQubits C.HX : ℝ) + 1) :=
          per_class_systole_cut C.HX x hG hsys_eq
  · have hnX_le : (activeQubits C.HX : ℝ) ≤ (N : ℝ) := by exact_mod_cast activeQubits_le C.HX
    have hlog_le : Real.log ((activeQubits C.HX : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog_nn : 0 ≤ Real.log ((activeQubits C.HX : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (activeQubits C.HX)])
    nlinarith

/-- Minimum-distance corollary (Theorem 2(iii)):
    `min(d_X, d_Z) ≤ 1 + 2 √(N ln(N + 1))`. -/
theorem css_graph_like_min_distance_bound {mX mZ N : ℕ} (C : CSSCode mX mZ N)
    (hG : IsGraphLike C.HX) (hK : C.HasLogical) :
    (min C.dX C.dZ : ℝ) ≤ 1 + 2 * Real.sqrt ((N : ℝ) * Real.log ((N : ℝ) + 1)) := by
  have ⟨h1, h2⟩ := css_graph_like_distance_bound C hG hK
  have hprod : (C.dX : ℝ) * ((C.dZ : ℝ) - 1) ≤ 4 * ((N : ℝ) * Real.log ((N : ℝ) + 1)) := by
    linarith
  have hc : 0 ≤ (N : ℝ) * Real.log ((N : ℝ) + 1) :=
    mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N]))
  exact min_le_one_add_two_sqrt hc hprod

/-- Symmetric `Z`-sector CSS bound (Theorem 2(iv)): if `H_Z` is graph-like and `K ≥ 1`,
    then `d_Z (d_X - 1) ≤ 4 N ln(N + 1)`. -/
theorem css_graph_like_Z_sector_bound {mX mZ N : ℕ} (C : CSSCode mX mZ N)
    (hG : IsGraphLike C.HZ) (hK : C.HasLogical) :
    (C.dZ : ℝ) * ((C.dX : ℝ) - 1) ≤ 4 * (N : ℝ) * Real.log ((N : ℝ) + 1) := by
  have ⟨h1, h2⟩ := css_graph_like_distance_bound C.swap hG (C.swap_hasLogical hK)
  rw [C.swap_dX, C.swap_dZ] at h1
  linarith

/-- Concrete tightness/sanity witness on the triangle `K_3` (`m = 3`, `cut = 1`, `sys = 3`),
    achieving `cut(α) (sys(α) - 1) / (m ln(m + 1)) > 0.48`. -/
theorem triangle_tightness_witness :
    ∃ (H : Matrix (Fin 3) (Fin 3) (ZMod 2)) (x : Fin 3 → ZMod 2),
      IsGraphLike H ∧ activeQubits H = 3 ∧ cut H x = 1 ∧ sys H x = (3 : ℕ∞) ∧
      (0.48 : ℝ) * (activeQubits H : ℝ) * Real.log ((activeQubits H : ℝ) + 1) <
        (cut H x : ℝ) * ((3 : ℝ) - 1) := by
  let H : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    Matrix.of fun i j => if i = j then 0 else 1
  let x : Fin 3 → ZMod 2 := ![1, 0, 0]
  have hG : IsGraphLike H := by
    intro q; fin_cases q <;> decide
  have hm : activeQubits H = 3 := by decide
  have hcut : cut H x = 1 := by
    apply le_antisymm
    · calc cut H x ≤ hammingWt (x + Hᵀ.mulVec 0) := cut_le H x 0
        _ = hammingWt x := by simp
        _ = 1 := by decide
    · have hne : cut H x ≠ 0 := by
        rw [ne_eq, cut_eq_zero_iff_oddCycles_empty]
        intro hemp
        have hmem : (![1, 1, 1] : Fin 3 → ZMod 2) ∈ oddCycles H x := by decide
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      omega
  have hsys : sys H x = (3 : ℕ∞) := by
    have hset : oddCycles H x = {![1, 1, 1]} := by
      ext z
      simp only [oddCycles, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ⟨hz, hx⟩
        have h0 := congr_fun hz 0
        have h1 := congr_fun hz 1
        have h2 := congr_fun hz 2
        have hdot : z 0 = 1 := by simpa [x, dotProduct, Fin.sum_univ_three] using hx
        have hsum1 : z 1 + z 2 = 0 := by
          simpa [H, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h0
        have hsum2 : z 0 + z 2 = 0 := by
          simpa [H, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h1
        have hz2 : z 2 = 1 := by rw [hdot] at hsum2; exact (zmod2_add_eq_zero_iff 1 (z 2)).mp hsum2 |>.symm
        have hz1 : z 1 = 1 := by rw [hz2] at hsum1; exact (zmod2_add_eq_zero_iff (z 1) 1).mp hsum1
        ext i; fin_cases i <;> simp [hdot, hz1, hz2]
      · intro hz; subst hz; decide
    simp only [sys, hset, Finset.singleton_nonempty, ↓reduceDIte, Finset.image_singleton,
      Finset.min'_singleton]
    exact_mod_cast (by decide : hammingWt (![1, 1, 1] : Fin 3 → ZMod 2) = 3)
  refine ⟨H, x, hG, hm, hcut, hsys, ?_⟩
  rw [hm, hcut]
  norm_num
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [hlog4]
  linarith [Real.log_two_lt_d9]

end CSSSystoleCut
end
