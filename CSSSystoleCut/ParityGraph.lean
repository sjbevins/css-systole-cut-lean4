module

public import CSSSystoleCut.LinearAlgebra
public import Mathlib.Combinatorics.SimpleGraph.Metric

set_option autoImplicit false

/-!
# Parity-Row Matrix and Induced SimpleGraph

Appends the parity row `1ᵀ H` to a graph-like matrix `H` to obtain `parityMat H`,
in which every column has weight `0` or `2`, preserving `ker`, `rowsp`, `cut`,
`sys`, and `activeQubits` without invoking a multigraph type or dimension counting.
Defines the induced `SimpleGraph` on a vertex subset `U`, metric balls via `edist`,
and the mod-2 walk vector telescoping lemma.
-/

@[expose] public section
namespace CSSSystoleCut
open Matrix

section ParityRow

/-- Append the mod-2 sum of all rows of `H` as the auxiliary vertex `∞ = Fin.last r`. -/
def parityMat {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2)) :
    Matrix (Fin (r + 1)) (Fin N) (ZMod 2) :=
  fun i q => Fin.lastCases (∑ j : Fin r, H j q) (fun j => H j q) i

@[simp]
lemma parityMat_castSucc {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2)) (j : Fin r) (q : Fin N) :
    parityMat H (Fin.castSucc j) q = H j q := by
  simp [parityMat]

@[simp]
lemma parityMat_last {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2)) (q : Fin N) :
    parityMat H (Fin.last r) q = ∑ j : Fin r, H j q := by
  simp [parityMat]

/-- Every column of `M` is either zero or supported on exactly two distinct rows. -/
def IsEvenColMat {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2)) : Prop :=
  ∀ q : Fin N,
    (∀ w : Fin V, M w q = 0) ∨
    (∃ a b : Fin V, a ≠ b ∧ ∀ w : Fin V, M w q ≠ 0 ↔ w = a ∨ w = b)

/-- Appending the parity row to a graph-like matrix makes every column have weight `0` or `2`. -/
lemma isEvenColMat_parityMat {r N : ℕ} {H : Matrix (Fin r) (Fin N) (ZMod 2)}
    (hG : IsGraphLike H) : IsEvenColMat (parityMat H) := by
  intro q
  have hcard : (colSupport H q).card ≤ 2 := hG q
  by_cases h0 : (colSupport H q).card = 0
  · left
    have hempty : colSupport H q = ∅ := Finset.card_eq_zero.mp h0
    have hHz : ∀ j : Fin r, H j q = 0 := by
      intro j
      by_contra hne
      have : j ∈ colSupport H q := by simp [colSupport, hne]
      rw [hempty] at this
      exact Finset.notMem_empty j this
    intro w
    refine Fin.lastCases ?_ ?_ w
    · simp [hHz]
    · intro j; simp [hHz j]
  · by_cases h1 : (colSupport H q).card = 1
    · right
      rcases Finset.card_eq_one.mp h1 with ⟨a, ha⟩
      have hHa : H a q = 1 := by
        have hmem : a ∈ colSupport H q := by simp [ha]
        simp only [colSupport, Finset.mem_filter, Finset.mem_univ, true_and, zmod2_ne_zero_iff] at hmem
        exact hmem
      have hother : ∀ j : Fin r, j ≠ a → H j q = 0 := by
        intro j hja
        by_contra hne
        have : j ∈ colSupport H q := by simp [colSupport, hne]
        rw [ha, Finset.mem_singleton] at this
        exact hja this
      refine ⟨Fin.castSucc a, Fin.last r, Fin.castSucc_ne_last a, fun w => ?_⟩
      refine Fin.lastCases ?_ ?_ w
      · have hsum : ∑ j : Fin r, H j q = 1 := by
          rw [Finset.sum_eq_single a (fun j _ hj => hother j hj) (by simp), hHa]
        simp [hsum]
      · intro j
        by_cases hja : j = a
        · simp [hja, hHa]
        · simp [hja, hother j hja, Fin.castSucc_ne_last]
    · right
      have h2 : (colSupport H q).card = 2 := by omega
      rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, habs⟩
      have hHa : H a q = 1 := by
        have hmem : a ∈ colSupport H q := by simp [habs]
        simp only [colSupport, Finset.mem_filter, Finset.mem_univ, true_and, zmod2_ne_zero_iff] at hmem
        exact hmem
      have hHb : H b q = 1 := by
        have hmem : b ∈ colSupport H q := by simp [habs]
        simp only [colSupport, Finset.mem_filter, Finset.mem_univ, true_and, zmod2_ne_zero_iff] at hmem
        exact hmem
      have hother : ∀ j : Fin r, j ≠ a → j ≠ b → H j q = 0 := by
        intro j hja hjb
        by_contra hne
        have : j ∈ colSupport H q := by simp [colSupport, hne]
        rw [habs] at this
        simp [hja, hjb] at this
      have hsum : ∑ j : Fin r, H j q = 0 := by
        have hsplit : ∑ j : Fin r, H j q = ∑ j ∈ colSupport H q, H j q := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj
          simp only [colSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
          exact hj
        rw [hsplit, habs, Finset.sum_pair hab, hHa, hHb]
        decide
      refine ⟨Fin.castSucc a, Fin.castSucc b, by simp [hab], fun w => ?_⟩
      refine Fin.lastCases ?_ ?_ w
      · simp [hsum, (Fin.castSucc_ne_last a).symm, (Fin.castSucc_ne_last b).symm]
      · intro j
        by_cases hja : j = a
        · simp [hja, hHa]
        · by_cases hjb : j = b
          · simp [hjb, hHb]
          · simp [hja, hjb, hother j hja hjb]

/-- Active qubits are unchanged by appending the parity row. -/
lemma activeQubits_parityMat {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2)) :
    activeQubits (parityMat H) = activeQubits H := by
  unfold activeQubits
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty, colSupport]
  constructor
  · rintro ⟨w, hw⟩
    refine Fin.lastCases ?_ ?_ w hw
    · intro hsum
      simp only [parityMat_last] at hsum
      by_contra hnone
      push Not at hnone
      exact hsum (Finset.sum_eq_zero fun j _ => hnone j)
    · intro j hj
      exact ⟨j, by simpa using hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨Fin.castSucc j, by simpa using hj⟩

/-- `ker (parityMat H) = ker H`. -/
lemma mulVec_parityMat_eq_zero_iff {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2))
    (z : Fin N → ZMod 2) :
    (parityMat H).mulVec z = 0 ↔ H.mulVec z = 0 := by
  constructor
  · intro hz
    ext j
    have hj := congr_fun hz (Fin.castSucc j)
    simpa [Matrix.mulVec, dotProduct] using hj
  · intro hz
    ext w
    refine Fin.lastCases ?_ ?_ w
    · have h0 : ∑ j : Fin r, (H.mulVec z) j = 0 := by simp [hz]
      calc ((parityMat H).mulVec z) (Fin.last r)
          = ∑ q : Fin N, (∑ j : Fin r, H j q) * z q := by simp [Matrix.mulVec, dotProduct]
        _ = ∑ q : Fin N, ∑ j : Fin r, H j q * z q := by
            refine Finset.sum_congr rfl fun q _ => Finset.sum_mul _ _ _
        _ = ∑ j : Fin r, ∑ q : Fin N, H j q * z q := Finset.sum_comm
        _ = ∑ j : Fin r, (H.mulVec z) j := rfl
        _ = 0 := h0
    · intro j
      simpa [Matrix.mulVec, dotProduct] using congr_fun hz j

/-- `rowsp (parityMat H) = rowsp H`. -/
lemma rowsp_parityMat_iff {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2))
    (y : Fin N → ZMod 2) :
    (∃ v : Fin (r + 1) → ZMod 2, y = (parityMat H)ᵀ.mulVec v) ↔
      (∃ u : Fin r → ZMod 2, y = Hᵀ.mulVec u) := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun j => v (Fin.castSucc j) + v (Fin.last r), ?_⟩
    ext q
    simp only [Matrix.mulVec, dotProduct, transpose_apply, Fin.sum_univ_castSucc,
      parityMat_castSucc, parityMat_last, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  · rintro ⟨u, rfl⟩
    refine ⟨Fin.snoc u 0, ?_⟩
    ext q
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- `cut (parityMat H) x = cut H x`. -/
lemma cut_parityMat {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2)) (x : Fin N → ZMod 2) :
    cut (parityMat H) x = cut H x := by
  apply le_antisymm
  · rcases exists_cut_eq H x with ⟨u, hu⟩
    rcases (rowsp_parityMat_iff H (Hᵀ.mulVec u)).mpr ⟨u, rfl⟩ with ⟨v, hv⟩
    rw [← hu, hv]
    exact cut_le (parityMat H) x v
  · rcases exists_cut_eq (parityMat H) x with ⟨v, hv⟩
    rcases (rowsp_parityMat_iff H ((parityMat H)ᵀ.mulVec v)).mp ⟨v, rfl⟩ with ⟨u, hu⟩
    rw [← hv, hu]
    exact cut_le H x u

/-- `oddCycles (parityMat H) x = oddCycles H x`. -/
lemma oddCycles_parityMat {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2)) (x : Fin N → ZMod 2) :
    oddCycles (parityMat H) x = oddCycles H x := by
  ext z
  simp [oddCycles, mulVec_parityMat_eq_zero_iff]

/-- `sys (parityMat H) x = sys H x`. -/
lemma sys_parityMat {r N : ℕ} (H : Matrix (Fin r) (Fin N) (ZMod 2)) (x : Fin N → ZMod 2) :
    sys (parityMat H) x = sys H x := by
  simp [sys, oddCycles_parityMat]

/-- Column multiplication formula for an even-column matrix. -/
lemma mulVec_single_of_ends {V N : ℕ} {M : Matrix (Fin V) (Fin N) (ZMod 2)}
    {q : Fin N} {a b : Fin V} (hab : a ≠ b)
    (hends : ∀ w : Fin V, M w q ≠ 0 ↔ w = a ∨ w = b) :
    M.mulVec (Pi.single q 1) = Pi.single a 1 + Pi.single b 1 := by
  ext w
  simp only [Matrix.mulVec_single, Pi.add_apply, Pi.single_apply]
  by_cases hwa : w = a
  · subst hwa
    have h1 : M w q = 1 := (zmod2_ne_zero_iff _).mp ((hends w).mpr (Or.inl rfl))
    simp [h1, hab]
  · by_cases hwb : w = b
    · subst hwb
      have h1 : M w q = 1 := (zmod2_ne_zero_iff _).mp ((hends w).mpr (Or.inr rfl))
      simp [h1, hab.symm]
    · have h0 : M w q = 0 := by
        by_contra hne
        have := (hends w).mp hne
        exact this.elim hwa hwb
      simp [h0, hwa, hwb]

/-- Transpose multiplication formula at a column with ends `{a, b}`. -/
lemma transpose_mulVec_of_ends {V N : ℕ} {M : Matrix (Fin V) (Fin N) (ZMod 2)}
    (u : Fin V → ZMod 2) {q : Fin N} {a b : Fin V} (hab : a ≠ b)
    (hends : ∀ w : Fin V, M w q ≠ 0 ↔ w = a ∨ w = b) :
    (Mᵀ.mulVec u) q = u a + u b := by
  have hsub : ∑ w : Fin V, M w q * u w = ∑ w ∈ ({a, b} : Finset (Fin V)), M w q * u w := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hw
    have h0 : M w q = 0 := by
      by_contra hne
      have := (hends w).mp hne
      simp [this] at hw
    simp [h0]
  have hMa : M a q = 1 := (zmod2_ne_zero_iff _).mp ((hends a).mpr (Or.inl rfl))
  have hMb : M b q = 1 := (zmod2_ne_zero_iff _).mp ((hends b).mpr (Or.inr rfl))
  change ∑ w : Fin V, M w q * u w = u a + u b
  rw [hsub, Finset.sum_pair hab, hMa, hMb, one_mul, one_mul]

/-- Transpose multiplication vanishes on any zero column. -/
lemma transpose_mulVec_of_zero_col {V N : ℕ} {M : Matrix (Fin V) (Fin N) (ZMod 2)}
    (u : Fin V → ZMod 2) {q : Fin N} (hz : ∀ w : Fin V, M w q = 0) :
    (Mᵀ.mulVec u) q = 0 := by
  change ∑ w : Fin V, M w q * u w = 0
  simp [hz]

/-- `mulVec (Pi.single q 1) = 0` for any zero column `q`. -/
lemma mulVec_single_of_zero_col {V N : ℕ} {M : Matrix (Fin V) (Fin N) (ZMod 2)}
    {q : Fin N} (hz : ∀ w : Fin V, M w q = 0) :
    M.mulVec (Pi.single q 1) = 0 := by
  ext w
  simp [Matrix.mulVec_single, hz w]

end ParityRow

section InducedSimpleGraph

/-- Simple graph on `Fin V` induced by `U`: distinct vertices `x, y ∈ U` are adjacent iff
    some column `q` is nonzero in both rows `x` and `y`. -/
def inducedGraph {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2)) (U : Finset (Fin V)) :
    SimpleGraph (Fin V) where
  Adj x y := x ≠ y ∧ x ∈ U ∧ y ∈ U ∧ ∃ q : Fin N, M x q ≠ 0 ∧ M y q ≠ 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, let ⟨q, hx, hy⟩ := h.2.2.2; ⟨q, hy, hx⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Closed ball of radius `r` around `v` in `inducedGraph M U` (using `edist`, so unreachable
    vertices have distance `⊤` and are excluded). -/
noncomputable def ball {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2))
    (U : Finset (Fin V)) (v : Fin V) (r : ℕ) : Finset (Fin V) :=
  U.filter fun w => (inducedGraph M U).edist v w ≤ (r : ℕ∞)

lemma mem_ball_self {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2))
    {U : Finset (Fin V)} {v : Fin V} (hv : v ∈ U) (r : ℕ) : v ∈ ball M U v r := by
  simp [ball, hv]

lemma ball_subset {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2))
    (U : Finset (Fin V)) (v : Fin V) (r : ℕ) : ball M U v r ⊆ U :=
  Finset.filter_subset _ _

lemma ball_mono {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2))
    (U : Finset (Fin V)) (v : Fin V) {r1 r2 : ℕ} (hr : r1 ≤ r2) :
    ball M U v r1 ⊆ ball M U v r2 := by
  intro w hw
  simp only [ball, Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, hw.2.trans (by exact_mod_cast hr)⟩

lemma mem_ball_succ_of_adj {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2))
    {U : Finset (Fin V)} {v x y : Fin V} {r : ℕ}
    (hx : x ∈ ball M U v r) (hadj : (inducedGraph M U).Adj x y) :
    y ∈ ball M U v (r + 1) := by
  simp only [ball, Finset.mem_filter] at hx ⊢
  refine ⟨hadj.2.2.1, ?_⟩
  have hxy : (inducedGraph M U).edist x y ≤ 1 := by
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
  calc (inducedGraph M U).edist v y
      ≤ (inducedGraph M U).edist v x + (inducedGraph M U).edist x y :=
        SimpleGraph.edist_triangle
    _ ≤ (r : ℕ∞) + 1 := add_le_add hx.2 hxy
    _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- For any two adjacent vertices `x, y`, choose a column `q` with `M x q ≠ 0 ∧ M y q ≠ 0`. -/
noncomputable def adjCol {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2))
    {x y : Fin V} (h : ∃ q : Fin N, M x q ≠ 0 ∧ M y q ≠ 0) : Fin N :=
  Classical.choose h

lemma adjCol_spec {V N : ℕ} (M : Matrix (Fin V) (Fin N) (ZMod 2))
    {x y : Fin V} (h : ∃ q : Fin N, M x q ≠ 0 ∧ M y q ≠ 0) :
    M x (adjCol M h) ≠ 0 ∧ M y (adjCol M h) ≠ 0 :=
  Classical.choose_spec h

/-- Mod-2 chain indicator of a walk in `inducedGraph M U`. -/
noncomputable def walkVec {V N : ℕ} {M : Matrix (Fin V) (Fin N) (ZMod 2)}
    {U : Finset (Fin V)} : ∀ {a b : Fin V}, (inducedGraph M U).Walk a b → (Fin N → ZMod 2)
  | _, _, .nil => 0
  | _, _, .cons h p => Pi.single (adjCol M h.2.2.2) 1 + walkVec p

/-- Telescoping boundary of a walk in an even-column matrix:
    `M *ᵥ walkVec p = 1_a + 1_b`. -/
lemma mulVec_walkVec {V N : ℕ} {M : Matrix (Fin V) (Fin N) (ZMod 2)}
    (hE : IsEvenColMat M) {U : Finset (Fin V)} {a b : Fin V}
    (p : (inducedGraph M U).Walk a b) :
    M.mulVec (walkVec p) = Pi.single a 1 + Pi.single b 1 := by
  induction p with
  | nil =>
    ext w
    simp [walkVec, zmod2_add_self]
  | @cons a c b h p ih =>
    let q := adjCol M h.2.2.2
    have hq := adjCol_spec M h.2.2.2
    have hends : ∀ w : Fin V, M w q ≠ 0 ↔ w = a ∨ w = c := by
      rcases hE q with hz | ⟨u, v, _, huv⟩
      · exact absurd (hz a) hq.1
      · have ha := (huv a).mp hq.1
        have hc := (huv c).mp hq.2
        have hac : a ≠ c := h.1
        intro w
        rw [huv w]
        rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
        · exact absurd rfl hac
        · rfl
        · exact or_comm
        · exact absurd rfl hac
    rw [walkVec, Matrix.mulVec_add, mulVec_single_of_ends h.1 hends, ih]
    ext w
    simp only [Pi.add_apply]
    let ea : ZMod 2 := (Pi.single a (1 : ZMod 2) : Fin V → ZMod 2) w
    let ec : ZMod 2 := (Pi.single c (1 : ZMod 2) : Fin V → ZMod 2) w
    let eb : ZMod 2 := (Pi.single b (1 : ZMod 2) : Fin V → ZMod 2) w
    change (ea + ec) + (ec + eb) = ea + eb
    calc (ea + ec) + (ec + eb)
        = ea + ((ec + ec) + eb) := by ring
      _ = ea + eb := by rw [zmod2_add_self ec, zero_add]

/-- The Hamming weight of `walkVec p` is at most `p.length`. -/
lemma hammingWt_walkVec_le {V N : ℕ} {M : Matrix (Fin V) (Fin N) (ZMod 2)}
    {U : Finset (Fin V)} {a b : Fin V} (p : (inducedGraph M U).Walk a b) :
    hammingWt (walkVec p) ≤ p.length := by
  induction p with
  | nil => simp [walkVec, hammingWt_zero]
  | cons h p ih =>
    let e : Fin N → ZMod 2 := Pi.single (adjCol M h.2.2.2) 1
    change hammingWt (e + walkVec p) ≤ p.length + 1
    have h1 : hammingWt e = 1 := hammingWt_single (adjCol M h.2.2.2)
    have h2 : hammingWt (e + walkVec p) ≤ hammingWt e + hammingWt (walkVec p) :=
      hammingWt_add_le e (walkVec p)
    omega

/-- Every vertex in `ball M U v r` is joined to `v` by a walk of length at most `r`. -/
lemma exists_walk_of_mem_ball {V N : ℕ} {M : Matrix (Fin V) (Fin N) (ZMod 2)}
    {U : Finset (Fin V)} {v a : Fin V} {r : ℕ} (ha : a ∈ ball M U v r) :
    ∃ p : (inducedGraph M U).Walk v a, p.length ≤ r := by
  simp only [ball, Finset.mem_filter] at ha
  have hne : (inducedGraph M U).edist v a ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top r) ha.2
  rcases ENat.ne_top_iff_exists.mp hne with ⟨k, hk⟩
  rcases SimpleGraph.exists_walk_of_edist_eq_coe hk.symm with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  have hkr : (k : ℕ∞) ≤ (r : ℕ∞) := hk ▸ ha.2
  have hk_le : k ≤ r := by exact_mod_cast hkr
  omega

end InducedSimpleGraph

end CSSSystoleCut
end
