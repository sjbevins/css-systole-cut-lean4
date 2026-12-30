module

public import CSSSystoleCut.ParityGraph

set_option autoImplicit false

/-!
# Well-Founded Region Growing and Potential Telescoping

Proves the sharp per-class systole-cut inequality (Theorem 1(i)) directly by
well-founded induction on the remaining vertex set `U` combined with shortest-walk
potential telescoping — without spanning trees, forests, or cut duality.
-/

@[expose] public section
namespace CSSSystoleCut
open Matrix

section RegionGrowing

/-- Active columns with all nonzero entries lying inside `U`. -/
def activeIn {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2)) (U : Finset (Fin V)) :
    Finset (Fin N) :=
  Finset.univ.filter fun q => (colSupport M q).Nonempty ∧ colSupport M q ⊆ U

/-- Interior columns: active columns inside `U` whose support lies wholly in `B`. -/
def interiorCols {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2))
    (U B : Finset (Fin V)) : Finset (Fin N) :=
  (activeIn M U).filter fun q => colSupport M q ⊆ B

/-- Boundary columns: active columns inside `U` meeting both `B` and `U \ B`. -/
def boundaryCols {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2))
    (U B : Finset (Fin V)) : Finset (Fin N) :=
  (activeIn M U).filter fun q =>
    (colSupport M q ∩ B).Nonempty ∧ (colSupport M q ∩ (U \ B)).Nonempty

lemma activeIn_univ {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2)) :
    (activeIn M Finset.univ).card = activeQubits M := by
  simp [activeIn, activeQubits]

lemma activeIn_mono {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2))
    {U1 U2 : Finset (Fin V)} (h : U1 ⊆ U2) : activeIn M U1 ⊆ activeIn M U2 := by
  intro q hq
  simp only [activeIn, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  exact ⟨hq.1, hq.2.trans h⟩

lemma interiorCols_le_activeIn {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2))
    (U B : Finset (Fin V)) : (interiorCols M U B).card ≤ (activeIn M U).card :=
  Finset.card_filter_le _ _

/-- Partition of `activeIn M U` into interior, boundary, and remaining columns. -/
lemma activeIn_partition_card {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2))
    (_hE : IsEvenColMat M) {U B : Finset (Fin V)} (_hBU : B ⊆ U) :
    (activeIn M U).card =
      (interiorCols M U B).card + (boundaryCols M U B).card + (activeIn M (U \ B)).card := by
  have hd12 : Disjoint (interiorCols M U B) (boundaryCols M U B) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [interiorCols, boundaryCols, Finset.mem_filter] at h1 h2
    rcases h2.2.2 with ⟨w, hw⟩
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hw
    exact hw.2.2 (h1.2 hw.1)
  have hd13 : Disjoint (interiorCols M U B) (activeIn M (U \ B)) := by
    rw [Finset.disjoint_left]
    intro q h1 h3
    simp only [interiorCols, activeIn, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h3
    rcases h3.1 with ⟨w, hw⟩
    have hwB := h1.2 hw
    have hwUB := h3.2 hw
    simp only [Finset.mem_sdiff] at hwUB
    exact hwUB.2 hwB
  have hd23 : Disjoint (boundaryCols M U B) (activeIn M (U \ B)) := by
    rw [Finset.disjoint_left]
    intro q h2 h3
    simp only [boundaryCols, activeIn, Finset.mem_filter, Finset.mem_univ, true_and] at h2 h3
    rcases h2.2.1 with ⟨w, hw⟩
    simp only [Finset.mem_inter] at hw
    have hwUB := h3.2 hw.1
    simp only [Finset.mem_sdiff] at hwUB
    exact hwUB.2 hw.2
  have hunion : activeIn M U =
      (interiorCols M U B ∪ boundaryCols M U B) ∪ activeIn M (U \ B) := by
    ext q
    simp only [Finset.mem_union, interiorCols, boundaryCols, activeIn, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hsub⟩
      by_cases hB : colSupport M q ⊆ B
      · exact Or.inl (Or.inl ⟨⟨hne, hsub⟩, hB⟩)
      · by_cases hUB : colSupport M q ⊆ U \ B
        · exact Or.inr ⟨hne, hUB⟩
        · left; right
          refine ⟨⟨hne, hsub⟩, ?_, ?_⟩
          · rw [Finset.not_subset] at hUB
            rcases hUB with ⟨w, hwq, hwUB⟩
            refine ⟨w, Finset.mem_inter.mpr ⟨hwq, ?_⟩⟩
            by_contra hwnB
            exact hwUB (Finset.mem_sdiff.mpr ⟨hsub hwq, hwnB⟩)
          · rw [Finset.not_subset] at hB
            rcases hB with ⟨w, hwq, hwnB⟩
            exact ⟨w, Finset.mem_inter.mpr ⟨hwq, Finset.mem_sdiff.mpr ⟨hsub hwq, hwnB⟩⟩⟩
    · rintro ((h | h) | ⟨hne, hsub⟩)
      · exact h.1
      · exact h.1
      · exact ⟨hne, hsub.trans Finset.sdiff_subset⟩
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.card_union_of_disjoint hd12]

/-- Ball-growth inequality (Lemma 4(b)): `I(r) + b(r) ≤ I(r + 1)`. -/
lemma ball_growth_le {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2))
    (hE : IsEvenColMat M) (U : Finset (Fin V)) (v : Fin V) (r : ℕ) :
    (interiorCols M U (ball M U v r)).card + (boundaryCols M U (ball M U v r)).card ≤
      (interiorCols M U (ball M U v (r + 1))).card := by
  have hdisj : Disjoint (interiorCols M U (ball M U v r)) (boundaryCols M U (ball M U v r)) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [interiorCols, boundaryCols, Finset.mem_filter] at h1 h2
    rcases h2.2.2 with ⟨w, hw⟩
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hw
    exact hw.2.2 (h1.2 hw.1)
  rw [← Finset.card_union_of_disjoint hdisj]
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_union, interiorCols, boundaryCols, Finset.mem_filter] at hq ⊢
  rcases hq with ⟨hact, hsub⟩ | ⟨hact, ⟨x, hx⟩, ⟨y, hy⟩⟩
  · exact ⟨hact, hsub.trans (ball_mono M U v (Nat.le_succ r))⟩
  · refine ⟨hact, ?_⟩
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hx hy
    have hxM : M x q ≠ 0 := by simpa [colSupport] using hx.1
    have hyM : M y q ≠ 0 := by simpa [colSupport] using hy.1
    have hxy : x ≠ y := fun heq => hy.2.2 (heq ▸ hx.2)
    have hadj : (inducedGraph M U).Adj x y := ⟨hxy, (ball_subset M U v r hx.2), hy.2.1, ⟨q, hxM, hyM⟩⟩
    have hy1 : y ∈ ball M U v (r + 1) := mem_ball_succ_of_adj M hx.2 hadj
    have hx1 : x ∈ ball M U v (r + 1) := ball_mono M U v (Nat.le_succ r) hx.2
    rcases hE q with hz | ⟨a, b, _, huv⟩
    · exact absurd (hz x) hxM
    · intro w hw
      have hwM : M w q ≠ 0 := by simpa [colSupport] using hw
      have hxw := (huv x).mp hxM
      have hyw := (huv y).mp hyM
      have hww := (huv w).mp hwM
      rcases hxw with rfl | rfl <;> rcases hyw with rfl | rfl
      · exact absurd rfl hxy
      · rcases hww with rfl | rfl <;> assumption
      · rcases hww with rfl | rfl <;> assumption
      · exact absurd rfl hxy

/-- Existence of a low-boundary stopping radius `r < R` (Lemma 5). -/
lemma exists_stopping_radius {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2))
    (hE : IsEvenColMat M) {U : Finset (Fin V)} {v : Fin V} {m R : ℕ}
    (hR : 1 ≤ R) (hmU : (activeIn M U).card ≤ m) :
    let ε : ℝ := ((m : ℝ) + 1) ^ (1 / (R : ℝ)) - 1
    ∃ r < R,
      ((boundaryCols M U (ball M U v r)).card : ℝ) ≤
        ε * (((interiorCols M U (ball M U v r)).card : ℝ) + 1) := by
  intro ε
  by_contra hno
  push Not at hno
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have h1e : 1 + ε = ((m : ℝ) + 1) ^ (1 / (R : ℝ)) := by simp [ε]
  have h1e_pos : 0 < 1 + ε := by rw [h1e]; positivity
  have hstep : ∀ r < R,
      (1 + ε) * (((interiorCols M U (ball M U v r)).card : ℝ) + 1) <
        ((interiorCols M U (ball M U v (r + 1))).card : ℝ) + 1 := by
    intro r hr
    have hgt := hno r hr
    have hgr : ((interiorCols M U (ball M U v r)).card : ℝ) +
        ((boundaryCols M U (ball M U v r)).card : ℝ) ≤
        ((interiorCols M U (ball M U v (r + 1))).card : ℝ) := by
      exact_mod_cast ball_growth_le M hE U v r
    linarith
  have hpow : ∀ k ≤ R,
      (1 + ε) ^ k * (((interiorCols M U (ball M U v 0)).card : ℝ) + 1) ≤
        ((interiorCols M U (ball M U v k)).card : ℝ) + 1 ∧
      (1 ≤ k → (1 + ε) ^ k * (((interiorCols M U (ball M U v 0)).card : ℝ) + 1) <
        ((interiorCols M U (ball M U v k)).card : ℝ) + 1) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have ⟨hle, _⟩ := ih (Nat.le_of_succ_le hk)
      have hst := hstep k hk
      have hlt : (1 + ε) ^ (k + 1) * (((interiorCols M U (ball M U v 0)).card : ℝ) + 1) <
          ((interiorCols M U (ball M U v (k + 1))).card : ℝ) + 1 := by
        calc (1 + ε) ^ (k + 1) * (((interiorCols M U (ball M U v 0)).card : ℝ) + 1)
            = (1 + ε) * ((1 + ε) ^ k * (((interiorCols M U (ball M U v 0)).card : ℝ) + 1)) := by
              ring
          _ ≤ (1 + ε) * (((interiorCols M U (ball M U v k)).card : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hle (le_of_lt h1e_pos)
          _ < ((interiorCols M U (ball M U v (k + 1))).card : ℝ) + 1 := hst
      exact ⟨le_of_lt hlt, fun _ => hlt⟩
  have hfinal := (hpow R le_rfl).2 hR
  have hpow_eq : (1 + ε) ^ R = (m : ℝ) + 1 := by
    rw [h1e, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hm1_pos)]
    simp [ne_of_gt hR_pos]
  rw [hpow_eq] at hfinal
  have hI0 : (1 : ℝ) ≤ ((interiorCols M U (ball M U v 0)).card : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (interiorCols M U (ball M U v 0)).card]
  have hIR : ((interiorCols M U (ball M U v R)).card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (interiorCols_le_activeIn M U (ball M U v R)).trans hmU
  nlinarith

/-- Well-founded region growing with simultaneous shortest-walk potential telescoping:
    yields `u : Fin V → ZMod 2` and a bad column set `bad ⊆ activeIn M U` of size
    `≤ ε * activeIn M U` such that `α + Mᵀ u` vanishes on all columns inside `U` outside `bad`. -/
lemma region_grow_potential {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2))
    (hE : IsEvenColMat M) (α : Fin N → ZMod 2) {m R : ℕ} (hR : 1 ≤ R)
    (hsys : ∀ z : Fin N → ZMod 2, M.mulVec z = 0 → dotProduct α z = 1 → 2 * R ≤ hammingWt z) :
    let ε : ℝ := ((m : ℝ) + 1) ^ (1 / (R : ℝ)) - 1
    ∀ U : Finset (Fin V), (activeIn M U).card ≤ m →
      ∃ (u : Fin V → ZMod 2) (bad : Finset (Fin N)),
        bad ⊆ activeIn M U ∧
        (∀ q : Fin N, colSupport M q ⊆ U → (colSupport M q).Nonempty →
          q ∉ bad → (α + Mᵀ.mulVec u) q = 0) ∧
        (bad.card : ℝ) ≤ ε * ((activeIn M U).card : ℝ) := by
  intro ε U
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    intro hmU
    by_cases hne : U.Nonempty
    · rcases hne with ⟨v, hv⟩
      have hε_nonneg : 0 ≤ ε := by
        have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ (1 / (R : ℝ)) :=
          Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
        linarith
      rcases exists_stopping_radius M hE hR hmU (v := v) with ⟨r, hrR, hbdry⟩
      let B := ball M U v r
      have hBU : B ⊆ U := ball_subset M U v r
      have hvB : v ∈ B := mem_ball_self M hv r
      have hcard_lt : (U \ B).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hBU ⟨v, hvB⟩)
      have hm_rest : (activeIn M (U \ B)).card ≤ m :=
        (Finset.card_le_card (activeIn_mono M Finset.sdiff_subset)).trans hmU
      rcases ih (U \ B).card hcard_lt (U \ B) rfl hm_rest with
        ⟨uRest, badRest, hbadRest_sub, hbadRest_zero, hbadRest_card⟩
      -- Choose a shortest walk from `v` to each `a ∈ B` and define the local potential `uB`.
      let pOf (a : Fin V) (ha : a ∈ B) : (inducedGraph M U).Walk v a :=
        Classical.choose (exists_walk_of_mem_ball ha)
      have hpOf_len : ∀ a (ha : a ∈ B), (pOf a ha).length ≤ r :=
        fun a ha => Classical.choose_spec (exists_walk_of_mem_ball ha)
      let u : Fin V → ZMod 2 := fun w =>
        if hw : w ∈ B then dotProduct α (walkVec (pOf w hw)) else uRest w
      let bad : Finset (Fin N) := boundaryCols M U B ∪ badRest
      refine ⟨u, bad, ?_, ?_, ?_⟩
      · intro q hq
        simp only [bad, Finset.mem_union] at hq
        rcases hq with hq | hq
        · exact (Finset.mem_filter.mp hq).1
        · exact activeIn_mono M Finset.sdiff_subset (hbadRest_sub hq)
      · intro q hqU hqne hqnotbad
        simp only [bad, Finset.mem_union, not_or] at hqnotbad
        rcases hE q with hz | ⟨a, b, hab, hends⟩
        · rcases hqne with ⟨w, hw⟩
          exact absurd (hz w) (by simpa [colSupport] using hw)
        · have ha_supp : a ∈ colSupport M q := by simp [colSupport, (hends a).mpr (Or.inl rfl)]
          have hb_supp : b ∈ colSupport M q := by simp [colSupport, (hends b).mpr (Or.inr rfl)]
          have haU : a ∈ U := hqU ha_supp
          have hbU : b ∈ U := hqU hb_supp
          by_cases haB : a ∈ B
          · by_cases hbB : b ∈ B
            · -- Both ends lie in `B`: form the closed chain `z = e_q + walkVec p_a + walkVec p_b`.
              let z : Fin N → ZMod 2 :=
                Pi.single q 1 + walkVec (pOf a haB) + walkVec (pOf b hbB)
              have hMz : M.mulVec z = 0 := by
                simp only [z, Matrix.mulVec_add, mulVec_single_of_ends hab hends,
                  mulVec_walkVec hE]
                ext w
                simp only [Pi.add_apply, Pi.zero_apply]
                let ea : ZMod 2 := (Pi.single a (1 : ZMod 2) : Fin V → ZMod 2) w
                let eb : ZMod 2 := (Pi.single b (1 : ZMod 2) : Fin V → ZMod 2) w
                let ev : ZMod 2 := (Pi.single v (1 : ZMod 2) : Fin V → ZMod 2) w
                change ((ea + eb) + (ev + ea)) + (ev + eb) = 0
                calc ((ea + eb) + (ev + ea)) + (ev + eb)
                    = (ea + ea) + (eb + eb) + (ev + ev) := by ring
                  _ = 0 := by rw [zmod2_add_self ea, zmod2_add_self eb, zmod2_add_self ev]; simp
              have hwt : hammingWt z < 2 * R := by
                have h1 : hammingWt z ≤
                    hammingWt (Pi.single q (1 : ZMod 2)) +
                    hammingWt (walkVec (pOf a haB)) +
                    hammingWt (walkVec (pOf b hbB)) :=
                  (hammingWt_add_le _ _).trans
                    (Nat.add_le_add_right (hammingWt_add_le _ _) _)
                rw [hammingWt_single] at h1
                have hla := (hammingWt_walkVec_le (pOf a haB)).trans (hpOf_len a haB)
                have hlb := (hammingWt_walkVec_le (pOf b hbB)).trans (hpOf_len b hbB)
                omega
              have hdot0 : dotProduct α z = 0 := by
                rw [zmod2_eq_zero_iff_ne_one]
                intro hdot1
                exact absurd (hsys z hMz hdot1) (not_le_of_gt hwt)
              have hu_eq : (α + Mᵀ.mulVec u) q = dotProduct α z := by
                simp only [Pi.add_apply, transpose_mulVec_of_ends u hab hends, u, haB, hbB,
                  ↓reduceDIte, z, dotProduct_add, dotProduct_single, mul_one]
                ring
              rw [hu_eq, hdot0]
            · -- `a ∈ B`, `b ∈ U \ B`: contradiction since `q ∉ boundaryCols M U B`.
              exfalso; apply hqnotbad.1
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqne, hqU⟩,
                ⟨a, Finset.mem_inter.mpr ⟨ha_supp, haB⟩⟩,
                ⟨b, Finset.mem_inter.mpr ⟨hb_supp, Finset.mem_sdiff.mpr ⟨hbU, hbB⟩⟩⟩⟩
          · by_cases hbB : b ∈ B
            · -- `b ∈ B`, `a ∈ U \ B`: contradiction since `q ∉ boundaryCols M U B`.
              exfalso; apply hqnotbad.1
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqne, hqU⟩,
                ⟨b, Finset.mem_inter.mpr ⟨hb_supp, hbB⟩⟩,
                ⟨a, Finset.mem_inter.mpr ⟨ha_supp, Finset.mem_sdiff.mpr ⟨haU, haB⟩⟩⟩⟩
            · -- Both ends lie in `U \ B`: `u` agrees with `uRest` on `{a, b}`.
              have hqUB : colSupport M q ⊆ U \ B := by
                intro w hw
                have hwM : M w q ≠ 0 := by simpa [colSupport] using hw
                rcases (hends w).mp hwM with rfl | rfl
                · exact Finset.mem_sdiff.mpr ⟨haU, haB⟩
                · exact Finset.mem_sdiff.mpr ⟨hbU, hbB⟩
              have hval : (α + Mᵀ.mulVec u) q = (α + Mᵀ.mulVec uRest) q := by
                simp only [Pi.add_apply, transpose_mulVec_of_ends u hab hends,
                  transpose_mulVec_of_ends uRest hab hends, u, haB, hbB, ↓reduceDIte]
              rw [hval]
              exact hbadRest_zero q hqUB hqne hqnotbad.2
      · -- Cardinality bound `|bad| ≤ ε * |activeIn M U|`.
        have hpart : ((activeIn M U).card : ℝ) =
            ((interiorCols M U B).card : ℝ) + ((boundaryCols M U B).card : ℝ) +
            ((activeIn M (U \ B)).card : ℝ) := by
          exact_mod_cast activeIn_partition_card M hE hBU
        have hunion : (bad.card : ℝ) ≤
            ((boundaryCols M U B).card : ℝ) + (badRest.card : ℝ) := by
          exact_mod_cast Finset.card_union_le (boundaryCols M U B) badRest
        by_cases hb0 : (boundaryCols M U B).card = 0
        · have hb0r : ((boundaryCols M U B).card : ℝ) = 0 := by exact_mod_cast hb0
          have hI0 : (0 : ℝ) ≤ ((interiorCols M U B).card : ℝ) := Nat.cast_nonneg _
          nlinarith
        · have hb1 : (1 : ℝ) ≤ ((boundaryCols M U B).card : ℝ) := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb0
          nlinarith
    · -- Base case: `U = ∅`.
      have hU0 : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hU0
      refine ⟨0, ∅, Finset.empty_subset _, ?_, by
        have h0 : activeIn M ∅ = ∅ := by
          ext q; simp only [activeIn, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_and, Finset.subset_empty]
          exact Finset.nonempty_iff_ne_empty.mp
        simp [h0]⟩
      intro q hqU hqne
      rcases hqne with ⟨w, hw⟩
      exact absurd (hqU hw) (Finset.notMem_empty w)

/-- Sharp graph inequality on an even-column matrix `M`. -/
lemma per_class_systole_cut_sharp_even {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2))
    (hE : IsEvenColMat M) (α : Fin N → ZMod 2) {σ : ℕ} (hσ : 2 ≤ σ)
    (hmin : ∀ z ∈ oddCycles M α, σ ≤ hammingWt z) :
    (cut M α : ℝ) ≤
      (activeQubits M : ℝ) *
        min 1 (((activeQubits M : ℝ) + 1) ^ (1 / ((σ / 2 : ℕ) : ℝ)) - 1) := by
  let R := σ / 2
  have hR : 1 ≤ R := by omega
  have hsys : ∀ z : Fin N → ZMod 2, M.mulVec z = 0 → dotProduct α z = 1 → 2 * R ≤ hammingWt z := by
    intro z hz hd
    have hmem : z ∈ oddCycles M α := by simp [oddCycles, hz, hd]
    exact (by omega : 2 * R ≤ σ).trans (hmin z hmem)
  rcases region_grow_potential M hE α hR hsys Finset.univ (le_of_eq (activeIn_univ M)) with
    ⟨u, bad, hbad_sub, hbad_zero, hbad_card⟩
  rw [activeIn_univ] at hbad_card
  have hzero_col : ∀ q : Fin N, ¬ (colSupport M q).Nonempty → (α + Mᵀ.mulVec u) q = 0 := by
    intro q hq
    have hz : ∀ w : Fin V, M w q = 0 := by
      intro w
      by_contra hne
      exact hq ⟨w, by simp [colSupport, hne]⟩
    have hMz : M.mulVec (Pi.single q 1) = 0 := mulVec_single_of_zero_col hz
    have hwt : hammingWt (Pi.single q (1 : ZMod 2)) < 2 * R := by
      rw [hammingWt_single]; omega
    have hαq : α q = 0 := by
      rw [zmod2_eq_zero_iff_ne_one]
      intro h1
      have hdot1 : dotProduct α (Pi.single q 1) = 1 := by simpa [dotProduct_single] using h1
      exact absurd (hsys _ hMz hdot1) (not_le_of_gt hwt)
    simp [Pi.add_apply, hαq, transpose_mulVec_of_zero_col u hz]
  have hcut_le_bad : cut M α ≤ bad.card := by
    refine (cut_le M α u).trans (hammingWt_le_card_of_subset _ bad fun q hq => ?_)
    by_contra hnot
    by_cases hne : (colSupport M q).Nonempty
    · exact hq (hbad_zero q (Finset.subset_univ _) hne hnot)
    · exact hq (hzero_col q hne)
  have hcut_le_m : cut M α ≤ activeQubits M := by
    refine (cut_le M α u).trans (hammingWt_le_card_of_subset _ _ fun q hq => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hne
    exact hq (hzero_col q hne)
  have hm_nonneg : (0 : ℝ) ≤ (activeQubits M : ℝ) := Nat.cast_nonneg _
  rw [mul_min_of_nonneg _ _ hm_nonneg, mul_one]
  refine le_min ?_ ?_
  · exact_mod_cast hcut_le_m
  · exact ((by exact_mod_cast hcut_le_bad : (cut M α : ℝ) ≤ (bad.card : ℝ)).trans hbad_card).trans_eq
      (mul_comm _ _)

end RegionGrowing

end CSSSystoleCut
end
