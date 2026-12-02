import Mathlib

/-!
# Two resolvent-centrality crossings in the ten-vertex graph

This file proves the upper bound in Deniskin and Benzi's Figure 2 minimality
question. `ResolventCrossings.ten_vertex_witness` uses the actual inverse
matrix and Mathlib's spectral radius. `reversal_samples` checks strict score
comparisons in the three intervening intervals. The PDF and accompanying
census give the separate lower bound.
-/

namespace ResolventSpectral

open scoped BigOperators

/-- A positive test vector bounds the norm of every eigenvalue by its
largest weighted row sum. This also applies to nonsymmetric matrices. -/
theorem norm_le_of_weighted_rows {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (w : n → ℝ) (c : ℝ)
    (hw : ∀ i, 0 < w i) (hrows : ∀ i, ∑ j, ‖A i j‖ * w j ≤ c * w i)
    {z : ℂ} (hz : Module.End.HasEigenvalue A.toLin' z) : ‖z‖ ≤ c := by
  classical
  cases isEmpty_or_nonempty n
  · exact (hz Submodule.eq_bot_of_subsingleton).elim
  · obtain ⟨v, hv, hnz⟩ := hz.exists_hasEigenvector
    let ratio (j : n) := ‖v j‖ / w j
    obtain ⟨i, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ratio
    have hle (j : n) : ratio j ≤ ratio i := hmax ▸ Finset.le_sup' ratio (Finset.mem_univ j)
    have hcomp (j : n) : ‖v j‖ ≤ ratio i * w j := (div_le_iff₀ (hw j)).mp (hle j)
    have hri : 0 ≤ ratio i := div_nonneg (norm_nonneg _) (hw i).le
    have hi : 0 < ‖v i‖ := by
      by_contra! h
      have hr : ratio i = 0 := by simp [ratio, le_antisymm h (norm_nonneg _)]
      apply hnz
      ext j
      have hj := hcomp j
      rw [hr, zero_mul] at hj
      exact norm_le_zero_iff.mp hj
    have heq : z * v i = ∑ j, A i j * v j := by
      rw [← dotProduct, ← Matrix.mulVec]
      exact congr($(Module.End.mem_eigenspace_iff.mp hv) i).symm
    have h :
        ‖z‖ * ‖v i‖ ≤ c * ‖v i‖ := calc
      ‖z‖ * ‖v i‖ = ‖∑ j, A i j * v j‖ := by rw [← norm_mul, heq]
      _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j, ratio i * (‖A i j‖ * w j) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul, mul_left_comm (ratio i)]
        exact mul_le_mul_of_nonneg_left (hcomp j) (norm_nonneg _)
      _ = ratio i * ∑ j, ‖A i j‖ * w j := (Finset.mul_sum ..).symm
      _ ≤ ratio i * (c * w i) := mul_le_mul_of_nonneg_left (hrows i) hri
      _ = c * ‖v i‖ := by rw [mul_left_comm, show ratio i * w i = ‖v i‖ from div_mul_cancel₀ _ (hw i).ne']
    exact (mul_le_mul_iff_left₀ hi).mp h

/-- Every complex shift outside the weighted bound is invertible. -/
theorem isUnit_shift_of_weighted_rows {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (w : n → ℝ) (c : ℝ)
    (hw : ∀ i, 0 < w i) (hrows : ∀ i, ∑ j, ‖A i j‖ * w j ≤ c * w i)
    {z : ℂ} (hz : c < ‖z‖) : IsUnit (z • (1 : Matrix n n ℂ) - A) := by
  rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.notMem_iff]
  intro h
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at h
  exact hz.not_ge (norm_le_of_weighted_rows A w c hw hrows h)

def figureAdj : Matrix (Fin 10) (Fin 10) ℂ :=
  !![0, 0, 0, 0, 0, 0, 1, 1, 1, 1;
     0, 0, 0, 0, 0, 0, 1, 1, 1, 1;
     0, 0, 0, 0, 0, 0, 1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 1;
     1, 1, 1, 0, 0, 0, 0, 0, 0, 1;
     1, 1, 1, 1, 0, 0, 0, 0, 0, 0;
     1, 1, 0, 1, 1, 1, 0, 0, 0, 0;
     1, 1, 0, 0, 1, 1, 1, 0, 0, 0]

def weight : Fin 10 → ℝ := ![10, 10, 5, 5, 5, 5, 9, 8, 9, 10]

theorem weight_pos (i : Fin 10) : 0 < weight i := by
  fin_cases i <;> norm_num [weight]

theorem row_bound (i : Fin 10) :
    ∑ j, ‖figureAdj i j‖ * weight j ≤ (39/10 : ℝ) * weight i := by
  fin_cases i <;> norm_num [figureAdj, weight, Fin.sum_univ_succ]

/-- Every complex eigenvalue of the matrix in Figure 2 lies strictly inside
the circle of radius four. -/
theorem figure_eigenvalue_bound {z : ℂ} (hz : Module.End.HasEigenvalue figureAdj.toLin' z) :
    ‖z‖ ≤ (39/10 : ℝ) :=
  norm_le_of_weighted_rows figureAdj weight (39/10) weight_pos row_bound hz

/-- The actual algebra spectral radius, defined by Mathlib as an extended
nonnegative real, has the same rational upper bound. -/
theorem figure_spectralRadius_bound :
    spectralRadius ℂ figureAdj ≤ ENNReal.ofReal (39/10) := by
  rw [spectralRadius_eq_of_unital]
  apply iSup₂_le
  intro z hz
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (figure_eigenvalue_bound hz)

/-- Any positive parameter below the weighted cutoff is in the analytic
resolvent interval, expressed without dividing by the spectral radius. -/
theorem figure_admissible_of_lt (α : ℝ) (hα : 0 < α) (hbound : α * (39/10) < 1) :
    ENNReal.ofReal α * spectralRadius ℂ figureAdj < 1 := calc
  _ ≤ ENNReal.ofReal α * ENNReal.ofReal (39/10) :=
    mul_le_mul_right figure_spectralRadius_bound _
  _ = ENNReal.ofReal (α * (39/10)) := (ENNReal.ofReal_mul hα.le).symm
  _ < 1 := ENNReal.ofReal_lt_one.mpr hbound

theorem figure_admissible (α : ℝ) (hα : 0 < α) (hbound : α ≤ 1/4) :
    ENNReal.ofReal α * spectralRadius ℂ figureAdj < 1 :=
  figure_admissible_of_lt α hα (by linarith)

theorem isUnit_resolvent_of_lt (α : ℝ) (hα : 0 < α) (hbound : α * (39 / 10) < 1) :
    IsUnit (1 - (α : ℂ) • figureAdj) := by
  have hrows (i : Fin 10) :
      ∑ j, ‖((α : ℂ) • figureAdj) i j‖ * weight j ≤ (α * (39/10)) * weight i := calc
    _ = ∑ j, α * (‖figureAdj i j‖ * weight j) := by
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hα, mul_assoc]
    _ = α * (∑ j, ‖figureAdj i j‖ * weight j) := (Finset.mul_sum ..).symm
    _ ≤ α * ((39/10) * weight i) := mul_le_mul_of_nonneg_left (row_bound i) hα.le
    _ = _ := by rw [mul_assoc]
  simpa using isUnit_shift_of_weighted_rows ((α : ℂ) • figureAdj) weight (α * (39/10))
    weight_pos hrows (z := 1) (by simpa using hbound)

theorem isUnit_resolvent (α : ℝ) (hα : 0 < α) (hbound : α ≤ 1/4) :
    IsUnit (1 - (α : ℂ) • figureAdj) :=
  isUnit_resolvent_of_lt α hα (by linarith)

end ResolventSpectral

/-! The scores here are diagonal entries of the matrix inverse itself. The two
polynomial columns below are certificates: Lean checks them by multiplying by
`1 - x • figureAdj` row by row. -/
namespace ResolventCrossings
open Matrix ResolventSpectral
abbrev Ten := Fin 10

def pencil (x : ℂ) : Matrix Ten Ten ℂ := 1 - x • figureAdj

noncomputable def centrality (x : ℝ) (v : Ten) : ℂ := (pencil x)⁻¹ v v

/-- Common scalar used in the two polynomial column certificates. -/
def denominator (x : ℂ) : ℂ := 16 * x^7 + 43 * x^6 - 8 * x^5 - 58 * x^4 + 4 * x^3 + 17 * x^2 - 1

private def three (x : ℂ) : Ten → ℂ :=
  ![-4 * x^7 - 10 * x^6 + 2 * x^5 + 11 * x^4 - x^3 - 2 * x^2,
    -4 * x^7 - 10 * x^6 + 2 * x^5 + 11 * x^4 - x^3 - 2 * x^2,
    8 * x^7 + 22 * x^6 - 8 * x^5 - 38 * x^4 + 4 * x^3 + 15 * x^2 - 1,
    -2 * x^6 - 2 * x^5 + 5 * x^4 - x^2,
    4 * x^7 + 11 * x^6 + 2 * x^5 - 9 * x^4 - x^3,
    4 * x^7 + 11 * x^6 + 2 * x^5 - 9 * x^4 - x^3,
    -2 * x^6 - 10 * x^5 - 2 * x^4 + 10 * x^3 - x,
    -6 * x^6 - 11 * x^5 + 2 * x^4 + 10 * x^3 - x,
    6 * x^6 + 9 * x^5 - 4 * x^4 - 5 * x^3,
    -2 * x^6 + 2 * x^5 + 6 * x^4 - 4 * x^3 - x^2]

private theorem three_column (x : ℂ) :
    (pencil x) *ᵥ three x = Pi.single 2 (denominator x) := by
  rw [pencil, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  ext i
  fin_cases i <;>
    norm_num [pencil, figureAdj, three, denominator, Matrix.sub_mulVec,
      Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_apply] <;> ring

private def four (x : ℂ) : Ten → ℂ :=
  ![-3 * x^6 - 3 * x^5 + 8 * x^4 - 2 * x^2,
    -3 * x^6 - 3 * x^5 + 8 * x^4 - 2 * x^2,
    -2 * x^6 - 2 * x^5 + 5 * x^4 - x^2,
    8 * x^6 - 39 * x^4 + 4 * x^3 + 15 * x^2 - 1,
    -x^6 - x^5 + 3 * x^4 - x^2,
    -x^6 - x^5 + 3 * x^4 - x^2,
    8 * x^6 + 16 * x^5 - 6 * x^4 - 5 * x^3,
    -8 * x^6 - 18 * x^5 + 4 * x^4 + 10 * x^3 - x,
    -8 * x^6 - 17 * x^5 + 4 * x^4 + 9 * x^3 - x,
    8 * x^6 + 16 * x^5 - 5 * x^4 - 6 * x^3]

private theorem four_column (x : ℂ) :
    (pencil x) *ᵥ four x = Pi.single 3 (denominator x) := by
  rw [pencil, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  ext i
  fin_cases i <;>
    norm_num [pencil, figureAdj, four, denominator, Matrix.sub_mulVec,
      Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_apply] <;> ring

private theorem recover {x : ℂ} {v : Ten → ℂ} {i : Ten}
    (hu : IsUnit (pencil x))
    (hc : pencil x *ᵥ v = Pi.single i (denominator x)) :
    v i = (pencil x)⁻¹ i i * denominator x := by
  have h := congrArg (fun w => ((pencil x)⁻¹ *ᵥ w) i) hc
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    Matrix.mulVec_single, Matrix.col, MulOpposite.smul_eq_mul_unop] using h

/-- Exact polynomial identity for the difference of the two diagonal entries. -/
theorem difference_identity (a : ℝ) (hu : IsUnit (pencil a)) :
    (centrality a 3 - centrality a 2) * denominator a =
      -(a : ℂ)^4 * (4*a - 1) * (2*(a:ℂ)^2 + 4*a - 1) := by
  have h₃ := recover hu (three_column a)
  have h₄ := recover hu (four_column a)
  unfold centrality
  rw [sub_mul, ← h₃, ← h₄]
  norm_num [three, four]
  ring

/-- Bézout identity: the quadratic factor of the numerator shares no zero
with the common denominator. -/
private theorem denominator_ne_of_quadratic (x : ℂ) (hx : 2*x^2 + 4*x - 1 = 0) :
    denominator x ≠ 0 := by
  intro hd
  have hid : (-1248*x-2792) * denominator x +
      (9984*x^6 + 29200*x^5 + 1628*x^4 - 36016*x^3 - 5626*x^2 + 9436*x + 2047) *
      (2*x^2 + 4*x - 1) = 745 := by unfold denominator; ring
  rw [hx, hd] at hid
  norm_num at hid

/-- Two distinct admissible parameters give equal resolvent scores to vertices
3 and 4 (zero-based indices 2 and 3). At 1/5 their scores are unequal. -/
theorem ten_vertex_witness :
    let a := (Real.sqrt 6 - 2) / 2
    let b := (1 / 4 : ℝ)
    0 < a ∧ a < b ∧
    ENNReal.ofReal a * spectralRadius ℂ figureAdj < 1 ∧
    ENNReal.ofReal b * spectralRadius ℂ figureAdj < 1 ∧
    centrality a 3 = centrality a 2 ∧ centrality b 3 = centrality b 2 ∧
    centrality (1/5) 3 ≠ centrality (1/5) 2 := by
  let a : ℝ := (Real.sqrt 6 - 2) / 2
  change 0 < a ∧ a < 1/4 ∧ _
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have hs₀ := Real.sqrt_nonneg 6
  have ha : 0 < a := by dsimp [a]; nlinarith
  have hab : a < 1/4 := by dsimp [a]; nlinarith
  have hq : 2*a^2 + 4*a - 1 = 0 := by dsimp [a]; nlinarith
  have hqC : 2*(a:ℂ)^2 + 4*(a:ℂ) - 1 = 0 := by exact_mod_cast hq
  refine ⟨ha, hab, figure_admissible a ha hab.le,
    figure_admissible (1/4) (by norm_num) le_rfl, ?_, ?_, ?_⟩
  · have h := difference_identity a (isUnit_resolvent a ha hab.le)
    rw [hqC, mul_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (denominator_ne_of_quadratic _ hqC))
  · have h := difference_identity (1/4) (isUnit_resolvent _ (by norm_num) le_rfl)
    norm_num [denominator] at h
    exact sub_eq_zero.mp h
  · intro he
    have h := difference_identity (1/5) (isUnit_resolvent _ (by norm_num) (by norm_num))
    rw [he, sub_self, zero_mul] at h
    norm_num at h

/-- The displayed matrix is the zero-diagonal symmetric 0–1 adjacency matrix of
an undirected simple graph. -/
theorem simple_adjacency : figureAdj.IsAdjMatrix where
  zero_or_one i j := by fin_cases i <;> fin_cases j <;> simp [figureAdj]
  symm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  apply_diag i := by fin_cases i <;> rfl

/-- Opposite strict real score differences on either side of each root. -/
theorem reversal_samples :
    0 < (centrality (1/5) 3 - centrality (1/5) 2).re ∧
    (centrality (6/25) 3 - centrality (6/25) 2).re < 0 ∧
    0 < (centrality (19/75) 3 - centrality (19/75) 2).re := by
  have recoverValue (a : ℝ) (q : ℚ) (ha : 0 < a) (hb : a*(39/10) < 1)
      (hd : denominator a ≠ 0)
      (hc : (q : ℂ) * denominator a =
        -(a : ℂ)^4 * (4*a-1) * (2*(a:ℂ)^2+4*a-1)) :
      (centrality a 3 - centrality a 2).re = (q : ℝ) := by
    have eq := mul_right_cancel₀ hd ((difference_identity a (isUnit_resolvent_of_lt a ha hb)).trans hc.symm)
    simpa only [Complex.ratCast_re] using congrArg Complex.re eq
  have h₁ := recoverValue (1/5) (3/29719) (by norm_num) (by norm_num)
    (by norm_num [denominator]) (by norm_num [denominator])
  have h₂ := recoverValue (6/25) (-60912/948198949) (by norm_num) (by norm_num)
    (by norm_num [denominator]) (by norm_num [denominator])
  have h₃ := recoverValue (19/75) (103865837/1051099322201) (by norm_num) (by norm_num)
    (by norm_num [denominator]) (by norm_num [denominator])
  rw [h₁, h₂, h₃]
  norm_num

end ResolventCrossings
