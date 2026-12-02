import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Resolvent centrality in simple graphs through five vertices

`Resolvent.Census.order_at_most_five` applies to every simple undirected graph
of order at most five and all positive parameters where the inverse exists.
It proves that each pair has identical scores throughout that domain or ties
at most once. The proof uses exact characteristic polynomials of the two
vertex deletions and a finite check of the nine edges that enter their
difference in order five. Isolated-vertex padding handles smaller graphs.
-/

/-! Exact sign tests for excluding two distinct admissible roots of a
vertex-deletion polynomial difference. -/

namespace Resolvent

/-- Two distinct positive roots of a nonzero quadratic force the signs of
its leading, linear and constant coefficients to alternate strictly. This
also covers linear and constant polynomials. -/
theorem noTwoPositiveRootsQuadratic {a b c x y : ℝ}
    (hnonzero : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hsign : ¬ (a * b < 0 ∧ a * c > 0))
    (hx : 0 < x) (hxy : x < y) :
    ¬ (a * x ^ 2 + b * x + c = 0 ∧ a * y ^ 2 + b * y + c = 0) := by
  rintro ⟨h₁, h₂⟩
  have hfac : (y - x) * (a * (x + y) + b) = 0 := by nlinarith only [h₁, h₂]
  have hsum := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hxy.ne')
  have hb : b = -(a * (x + y)) := by linarith only [hsum]
  rw [hb] at h₁
  have hc : c = a * x * y := by nlinarith only [h₁]
  have ha : a ≠ 0 := by
    intro h
    simp_all
  have hy : 0 < y := hx.trans hxy
  apply hsign
  rw [hb, hc]
  constructor
  · nlinarith only [mul_pos (sq_pos_of_ne_zero ha) (add_pos hx hy)]
  · nlinarith only [mul_pos (mul_pos (sq_pos_of_ne_zero ha) hx) hy]

open Polynomial

/-- For a nonzero polynomial, at most one sign variation excludes any
two distinct positive roots. The zero polynomial must be excluded because
it vanishes identically. -/
theorem noTwoPositiveRootsOfSignVariations {P : Polynomial ℝ} {x y : ℝ}
    (hP : P ≠ 0) (hsigns : P.signVariations ≤ 1) (hx : 0 < x) (hxy : x < y) :
    ¬ (P.eval x = 0 ∧ P.eval y = 0) := by
  rintro ⟨hx₀, hy₀⟩
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hx₀
  have hQnz : Q ≠ 0 := fun h => hP (by simp [hQ, h])
  rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at hy₀
  have hyQ : Q.eval y = 0 :=
    (mul_eq_zero.mp hy₀).resolve_left (sub_ne_zero.mpr hxy.ne')
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hyQ
  have hRnz : R ≠ 0 := fun h => hQnz (by simp [hR, h])
  have hfirst := succ_signVariations_le_X_sub_C_mul hx hQnz
  have hsecond := succ_signVariations_le_X_sub_C_mul (hx.trans hxy) hRnz
  rw [← hQ] at hfirst
  rw [← hR] at hsecond
  omega

/-- A shift bounded above by the spectral cutoff gives a sound sign screen
for roots strictly above that cutoff. -/
theorem noTwoRootsAboveCutoff {P : Polynomial ℝ} {shift cutoff x y : ℝ}
    (hP : P ≠ 0) (hsigns : (P.comp (X + C shift)).signVariations ≤ 1)
    (hshift : shift ≤ cutoff) (hx : cutoff < x) (hxy : x < y) :
    ¬ (P.eval x = 0 ∧ P.eval y = 0) := by
  intro hroots
  have hnz : P.comp (X + C shift) ≠ 0 := comp_X_add_C_ne_zero_iff.mpr hP
  apply noTwoPositiveRootsOfSignVariations hnz hsigns (sub_pos.mpr (hshift.trans_lt hx))
    (sub_lt_sub_right hxy shift)
  simpa [eval_comp] using hroots

/-- A common factor of the characteristic polynomial and the deletion
difference cannot vanish above the greatest eigenvalue. Thus one may
apply a sign certificate to the reduced difference. -/
theorem noTwoRootsAfterCommonFactor {P D F G H : Polynomial ℝ} {cutoff : ℝ}
    (hP : P = F * G) (hD : D = F * H)
    (hcutoff : ∀ z, cutoff < z → P.eval z ≠ 0)
    (hreduced : ∀ x y, cutoff < x → x < y → ¬ (H.eval x = 0 ∧ H.eval y = 0))
    {x y : ℝ} (hx : cutoff < x) (hxy : x < y) :
    ¬ (D.eval x = 0 ∧ D.eval y = 0) := by
  intro hd
  have cancel (z : ℝ) (hz : cutoff < z) (hdz : D.eval z = 0) : H.eval z = 0 := by
    rw [hD, eval_mul] at hdz
    apply (mul_eq_zero.mp hdz).resolve_left
    intro hf
    exact hcutoff z hz (by simp [hP, eval_mul, hf])
  exact hreduced x y hx hxy ⟨cancel x hx hd.1, cancel y (hx.trans hxy) hd.2⟩

/-- Positivity of the exceptional reduced quintic from graph6 HCOebJo.
The certificate follows by completing a square after the shift x = 3 + t. -/
theorem exceptionalQuinticPositive {x : ℝ} (hx : 3 ≤ x) :
    0 < x ^ 5 - 5 * x ^ 4 + x ^ 3 + 15 * x ^ 2 + 3 * x - 1 := by
  have ht : 0 ≤ x - 3 := sub_nonneg.mpr hx
  nlinarith only [pow_nonneg ht 5, pow_nonneg ht 4, pow_nonneg ht 3,
    sq_nonneg (16 * (x - 3) - 5)]



/-- Test the variations in a descending integer coefficient list. -/
def atMostOneVariation (cs : List ℤ) : Bool := decide (cs.signVariations ≤ 1)

/-- The polynomial encoded by a descending list, with arbitrary leading zeros. -/
noncomputable def descPoly (cs : List ℤ) : Polynomial ℝ :=
  ofCoeffList ((cs.map (fun c : ℤ => (c : ℝ))).reverse)

private theorem ofCoeffList_append_zero (cs : List ℝ) :
    ofCoeffList (cs ++ [0]) = ofCoeffList cs := by
  induction cs with
  | nil => simp [ofCoeffList]
  | cons c cs ih => simp [ofCoeffList_cons, ih]

private theorem coeffList_ofCoeffList_append_nonzero (cs : List ℝ) {c : ℝ} (hc : c ≠ 0) :
    (ofCoeffList (cs ++ [c])).coeffList = (cs ++ [c]).reverse := by
  let P := ofCoeffList (cs ++ [c])
  have head : P.coeff cs.length = c := by
    simp [P, List.getD_eq_getElem?_getD]
  have hPn : P ≠ 0 := by
    intro he
    exact hc (by simpa [he] using head.symm)
  have highest : P.natDegree = cs.length := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (head ▸ hc)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [P, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show (cs ++ [c]).length ≤ i by simpa using hi)]
  change P.coeffList = _
  rw [coeffList_of_ne_zero hPn, highest, List.map_reverse]
  congr 1
  apply List.ext_get (by simp)
  intro i hi hj
  have hi' : i < (cs ++ [c]).length := hj
  simp [P, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

/-- The executable sign test agrees with the real polynomial after all
leading zeros in its integer encoding are discarded. -/
theorem signVariations_descPoly (cs : List ℤ) :
    (descPoly cs).signVariations = cs.signVariations := by
  induction cs with
  | nil => simp [descPoly]
  | cons a cs ih =>
    by_cases ha : a = 0
    · subst a
      simpa [descPoly, ofCoeffList_append_zero] using ih
    · have hac : (a : ℝ) ≠ 0 := by exact_mod_cast ha
      change (descPoly (a :: cs)).coeffList.signVariations = _
      simp only [descPoly, List.map_cons, List.reverse_cons]
      rw [coeffList_ofCoeffList_append_nonzero _ hac]
      rw [List.reverse_append, List.reverse_reverse]
      exact List.signVariations_map (f := fun c : ℤ => (c : ℝ)) (fun c => sign_intCast c) (a :: cs)



private def ascValue : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * ascValue cs x

private theorem evalAsc {cs : List ℤ} {x : ℝ} :
    (ofCoeffList (cs.map (fun c : ℤ => (c : ℝ)))).eval x = ascValue cs x := by
  induction cs with
  | nil => simp [ascValue]
  | cons a cs ih => simp [ofCoeffList_cons, ascValue, ih]

/-- Starting with the constant carry, return the ascending coefficients of
carry + (X + k) times the input polynomial. -/
private def affineCarry (k : ℤ) (carry : ℤ) : List ℤ → List ℤ
  | [] => [carry]
  | a :: as => (carry + k * a) :: affineCarry k a as

private theorem valueAffineCarry (k carry : ℤ) (cs : List ℤ) (t : ℝ) :
    ascValue (affineCarry k carry cs) t = (carry : ℝ) + (t + k) * ascValue cs t := by
  induction cs generalizing carry with
  | nil => simp [affineCarry, ascValue]
  | cons a cs ih => simp [affineCarry, ascValue, ih]; ring

private def scaledAsc (s k : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: cs => affineCarry k (s ^ (cs.length + 1) * c) (scaledAsc s k cs)

private theorem valueScaledAsc (s k : ℤ) (hs : s ≠ 0) (cs : List ℤ) (t : ℝ) :
    ascValue (scaledAsc s k cs) t = (s : ℝ) ^ cs.length * ascValue cs ((t + k) / s) := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  induction cs with
  | nil => simp [scaledAsc, ascValue]
  | cons c cs ih =>
    rw [scaledAsc, valueAffineCarry, ih]
    simp only [Int.cast_mul, Int.cast_pow, List.length_cons, ascValue, pow_succ]
    field_simp

/-- Integral coefficients of the rescaled shift, in descending degree order.
For a list of length n this represents s^n p((t + k) / s). -/
def shiftedCoefficients (s k : ℤ) (cs : List ℤ) : List ℤ := (scaledAsc s k cs.reverse).reverse


/-- A nonzero entry in the finite list witnesses a nonzero polynomial. -/
theorem descPoly_ne_zero_of_any {cs : List ℤ} (hn : cs.any (· != 0) = true) :
    descPoly cs ≠ 0 := by
  obtain ⟨c, hc, hne⟩ := List.any_eq_true.mp hn
  have hc' : (c : ℝ) ∈ (cs.map (fun z : ℤ => (z : ℝ))).reverse :=
    List.mem_reverse.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc'
  intro hz
  have hci := congrArg (fun p : Polynomial ℝ => p.coeff i) hz
  simp [descPoly, List.getD_eq_getElem?_getD, hi] at hci
  simp [hci] at hne

/-- The integer sign test on the coefficient list is a sound certificate
that its nonzero polynomial has at most one distinct positive real root. -/
theorem noTwoPositiveRootsOfCoefficients {cs : List ℤ} {x y : ℝ}
    (hn : cs.any (· != 0) = true) (hsigns : atMostOneVariation cs = true)
    (hx : 0 < x) (hxy : x < y) :
    ¬ ((descPoly cs).eval x = 0 ∧ (descPoly cs).eval y = 0) := by
  apply noTwoPositiveRootsOfSignVariations (descPoly_ne_zero_of_any hn) _ hx hxy
  rw [signVariations_descPoly]
  exact of_decide_eq_true hsigns

/-- Semantics of the integer list translation, including leading zeros. -/
theorem evalShiftedCoefficients (s k : ℤ) (hs : s ≠ 0) (cs : List ℤ) (t : ℝ) :
    (descPoly (shiftedCoefficients s k cs)).eval t =
      (s : ℝ) ^ cs.length * (descPoly cs).eval ((t + k) / s) := by
  simpa only [descPoly, shiftedCoefficients, List.map_reverse,
    List.reverse_reverse, ← List.map_reverse, evalAsc, List.length_reverse] using
    valueScaledAsc s k hs cs.reverse t

/-- The positive integral scale and integer shift are interpreted exactly
over the reals. Every root above k/s maps to a positive transformed root. -/
theorem noTwoRootsOfShiftedCoefficients {cs : List ℤ} {s k : ℤ} {x y : ℝ}
    (hs : 0 < s) (hn : cs.any (· != 0) = true)
    (hv : atMostOneVariation (shiftedCoefficients s k cs) = true)
    (hx : (k : ℝ) / s < x) (hxy : x < y) :
    ¬ ((descPoly cs).eval x = 0 ∧ (descPoly cs).eval y = 0) := by
  let Q := descPoly (shiftedCoefficients s k cs)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have values (z : ℝ) :
      Q.eval ((s : ℝ) * z - k) = (s : ℝ) ^ cs.length * (descPoly cs).eval z := by
    dsimp only [Q]
    rw [evalShiftedCoefficients s k hs.ne']
    rw [sub_add_cancel, mul_div_cancel_left₀ _ hs'.ne']
  have nz : Q ≠ 0 := by
    intro hz
    apply descPoly_ne_zero_of_any hn
    apply Polynomial.funext
    intro z
    have h := values z
    rw [hz, eval_zero] at h
    simpa using (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hs'.ne')
  have hvar : Q.signVariations ≤ 1 := by
    dsimp only [Q]
    rw [signVariations_descPoly]
    exact of_decide_eq_true hv
  have xpos : 0 < (s : ℝ) * x - k := by
    have h := (div_lt_iff₀ hs').mp hx
    linarith only [show (k : ℝ) < s * x by simpa [mul_comm] using h]
  have ordered := sub_lt_sub_right (mul_lt_mul_of_pos_left hxy hs') (k : ℝ)
  intro hroots
  apply noTwoPositiveRootsOfSignVariations nz hvar xpos ordered
  simp [values, hroots.1, hroots.2]

/-- If the difference divides the characteristic polynomial, there are no
ties above a cutoff past which the latter has no roots. -/
theorem noRootAboveOfDvd {P D : Polynomial ℝ} {cutoff x : ℝ}
    (hd : D ∣ P) (hout : ∀ t, cutoff < t → P.eval t ≠ 0) (hx : cutoff < x) :
    D.eval x ≠ 0 := by
  obtain ⟨q, hq⟩ := hd
  intro h
  exact hout x hx (by simp [hq, eval_mul, h])

/-- Exact audit of the monic quadratic used by the refined graph screen. -/
theorem noTwoRootsSharedQuadratic {P F : Polynomial ℝ} {cutoff x y : ℝ}
    (hF : F ∣ P) (hout : ∀ t, cutoff < t → P.eval t ≠ 0)
    (hcutoff : 0 ≤ cutoff) (hx : cutoff < x) (hxy : x < y) :
    ¬ ((F * descPoly [1,-2,-4]).eval x = 0 ∧
       (F * descPoly [1,-2,-4]).eval y = 0) := by
  obtain ⟨G, hG⟩ := hF
  apply noTwoRootsAfterCommonFactor hG rfl hout _ hx hxy
  intro z w hz hzw
  exact noTwoPositiveRootsOfCoefficients (by decide) (by decide) (hcutoff.trans_lt hz) hzw

/-- Exact audit of the other residual factorization. Beyond 3 both the
linear factor and the exceptional quintic are strictly positive. -/
theorem exceptionalLinearQuinticPositive {x : ℝ} (hx : 3 ≤ x) :
    0 < (descPoly [1,1] * descPoly [1,-5,1,15,3,-1]).eval x := by
  rw [eval_mul]
  have h₁ : (descPoly [1,1]).eval x = x + 1 := by
    simp [descPoly, ofCoeffList, eval_add]
    ring
  have h₂ : (descPoly [1,-5,1,15,3,-1]).eval x =
      x ^ 5 - 5 * x ^ 4 + x ^ 3 + 15 * x ^ 2 + 3 * x - 1 := by
    simp [descPoly, ofCoeffList, eval_add, eval_mul]
    ring
  rw [h₁,h₂]
  exact mul_pos (by linarith) (exceptionalQuinticPositive hx)

end Resolvent

namespace Resolvent.Lower

/-- Three undirected edge indicators, in a specified vertex order. -/
structure Edges3 where
  x : Bool
  y : Bool
  z : Bool
  deriving DecidableEq

def bit (b : Bool) : Int := if b then 1 else 0

/-- Coefficients of degrees two, one and zero. -/
structure Coeff where
  quadratic : Int
  linear : Int
  constant : Int
  deriving DecidableEq

/-- The four vertices are an apex and three remaining vertices 0,1,2.
The entries of spokes index 0,1,2; the entries of core index 01,02,12. -/
def coeff (spokes core : Edges3) : Coeff :=
  let p := bit spokes.x
  let q := bit spokes.y
  let r := bit spokes.z
  let a := bit core.x
  let b := bit core.y
  let c := bit core.z
  let edges := p + q + r + a + b + c
  let triangles := p*q*a + p*r*b + q*r*c + a*b*c
  let u := p*c
  let v := q*b
  let w := r*a
  ⟨-edges, -2 * triangles, u + v + w - 2*(u*v + u*w + v*w)⟩

/-- Difference of the coefficients of the two vertex-deletion minors.
The edge joining the two marked vertices disappears from both deletions. -/
def gap (u v core : Edges3) : Coeff :=
  let f := coeff u core
  let g := coeff v core
  ⟨f.quadratic + -g.quadratic, f.linear + -g.linear, f.constant + -g.constant⟩

/-- Dense polynomial coefficients in increasing order of degree. We retain
trailing zeroes. The minor and the root certificate use integer coefficients. -/
abbrev Poly := List Int

def polyAdd : Poly → Poly → Poly
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyNeg (xs : Poly) : Poly := xs.map (fun x => -x)

def polyMul : Poly → Poly → Poly
  | [], _ => []
  | x :: xs, ys => polyAdd (ys.map (fun y => x*y)) (0 :: polyMul xs ys)

/-- Cofactor expansion along the first row. The second argument is a square
matrix of order given by the first argument at each use below. -/
def polyDet : Nat → List (List Poly) → Poly
  | 0, _ => [1]
  | k + 1, rows =>
      let first := rows.headD []
      let rest := rows.drop 1
      (List.range (k+1)).foldl (fun acc j =>
        let submatrix := rest.map (fun row => row.eraseIdx j)
        let term := polyMul (first.getD j []) (polyDet k submatrix)
        polyAdd acc (if j % 2 = 0 then term else polyNeg term)) []

/-- The polynomial matrix X I - A for the four vertices remaining after
deleting one marked vertex. The other marked vertex is listed first. -/
def minorMatrix (spokes core : Edges3) : List (List Poly) :=
  let x : Poly := [0,1]
  let p : Poly := [-(bit spokes.x)]
  let q : Poly := [-(bit spokes.y)]
  let r : Poly := [-(bit spokes.z)]
  let a : Poly := [-(bit core.x)]
  let b : Poly := [-(bit core.y)]
  let c : Poly := [-(bit core.z)]
  [[x,p,q,r], [p,x,a,b], [q,a,x,c], [r,b,c,x]]

set_option maxHeartbeats 3000000 in
theorem minor_coefficients (spokes core : Edges3) :
    polyDet 4 (minorMatrix spokes core) =
      [(coeff spokes core).constant, (coeff spokes core).linear,
       (coeff spokes core).quadratic, 0, 1] := by
  rcases spokes with ⟨p,q,r⟩
  rcases core with ⟨a,b,c⟩
  revert p q r a b c
  decide

theorem deletion_difference (u v core : Edges3) :
    polyAdd (polyDet 4 (minorMatrix u core)) (polyNeg (polyDet 4 (minorMatrix v core))) =
      [(gap u v core).constant, (gap u v core).linear, (gap u v core).quadratic, 0, 0] := by
  rw [minor_coefficients, minor_coefficients]
  rfl

set_option maxHeartbeats 3000000 in
/-- The nonzero coefficients of the deletion difference cannot exhibit two
sign changes in either direction. This is checked over all nine independent
edge indicators by the Lean kernel. -/
theorem no_alternating_gap (u v core : Edges3) :
    ¬ ((gap u v core).quadratic * (gap u v core).linear < 0 ∧
       0 < (gap u v core).quadratic * (gap u v core).constant) := by
  rcases u with ⟨p,q,r⟩
  rcases v with ⟨s,t,w⟩
  rcases core with ⟨a,b,c⟩
  revert p q r s t w a b c
  decide

/-- Evaluate an integer-coefficient polynomial at a real point by Horner's rule. -/
def polyEval (coefficients : Poly) (x : ℝ) : ℝ :=
  coefficients.foldr (fun c result => (c : ℝ) + x * result) 0

theorem evalGapForm (t : Coeff) (x : ℝ) :
    polyEval [t.constant,t.linear,t.quadratic,0,0] x =
      (t.quadratic : ℝ) * x ^ 2 + (t.linear : ℝ) * x + (t.constant : ℝ) := by
  simp [polyEval]
  ring

/-- A certified deletion gap over a four-vertex pencil cannot vanish at
two distinct positive parameters unless its evaluation is identically zero. -/
theorem noTwoOnCertifiedGap {P : Poly} {t : Coeff}
    (hP : P = [t.constant,t.linear,t.quadratic,0,0])
    (hsign : ¬ (t.quadratic * t.linear < 0 ∧ 0 < t.quadratic * t.constant))
    (hnonzero : ¬ ∀ z : ℝ, polyEval P z = 0)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ¬ (polyEval P x = 0 ∧ polyEval P y = 0) := by
  subst P
  have nz : (t.quadratic : ℝ) ≠ 0 ∨ (t.linear : ℝ) ≠ 0 ∨ (t.constant : ℝ) ≠ 0 := by
    by_contra! h
    apply hnonzero
    intro z
    rw [evalGapForm]
    simp [h.1, h.2.1, h.2.2]
  have hs : ¬ ((t.quadratic : ℝ) * (t.linear : ℝ) < 0 ∧
        0 < (t.quadratic : ℝ) * (t.constant : ℝ)) := by exact_mod_cast hsign
  simpa only [evalGapForm] using (Resolvent.noTwoPositiveRootsQuadratic nz hs hx hxy)

end Resolvent.Lower

/-!
Coverage for complete censuses of finite simple undirected graphs. An extension
adds vertex zero; old vertex i is now i.succ. This convention does not restrict
the inputs because every graph can be decomposed at zero.
-/
namespace Resolvent.Census

structure Graph (n : Nat) where
  edge : Fin n → Fin n → Bool
  symmetric : ∀ i j, edge i j = edge j i
  loopless : ∀ i, edge i i = false

structure Relabel {n : Nat} (G H : Graph n) where
  forward : Fin n → Fin n
  backward : Fin n → Fin n
  leftInverse : ∀ i, backward (forward i) = i
  rightInverse : ∀ i, forward (backward i) = i
  preserves : ∀ i j, G.edge i j = H.edge (forward i) (forward j)

def Relabel.trans {n} {F G H : Graph n} (e : Relabel F G) (d : Relabel G H) :
    Relabel F H where
  forward i := d.forward (e.forward i)
  backward i := e.backward (d.backward i)
  leftInverse i := by simp [d.leftInverse, e.leftInverse]
  rightInverse i := by simp [e.rightInverse, d.rightInverse]
  preserves i j := (e.preserves i j).trans (d.preserves _ _)

def eraseZero {n} (G : Graph (n+1)) : Graph n where
  edge i j := G.edge i.succ j.succ
  symmetric i j := G.symmetric i.succ j.succ
  loopless i := G.loopless i.succ

def extend {n} (G : Graph n) (newEdges : Fin n → Bool) : Graph (n+1) where
  edge := Fin.cases (Fin.cases false newEdges) (fun i => Fin.cases (newEdges i) (G.edge i))
  symmetric i j := by
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Fin.cases_zero, Fin.cases_succ, G.symmetric]
  loopless i := by cases i using Fin.cases <;> simp [G.loopless]

def liftVertex {n} (f : Fin n → Fin n) : Fin (n+1) → Fin (n+1) :=
  Fin.cases 0 (fun i => (f i).succ)

/-- Relabel an arbitrary graph after identifying its zero-deleted subgraph
with a representative.  The new row is pulled back along the inverse label. -/
def liftAfterDeletion {n} {G : Graph (n+1)} {H : Graph n}
    (e : Relabel (eraseZero G) H) :
    Relabel G (extend H (fun j => G.edge 0 (e.backward j).succ)) where
  forward := liftVertex e.forward
  backward := liftVertex e.backward
  leftInverse i := by
    cases i using Fin.cases <;> simp [liftVertex, e.leftInverse]
  rightInverse i := by
    cases i using Fin.cases <;> simp [liftVertex, e.rightInverse]
  preserves i j := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases <;> simp [liftVertex, extend, e.leftInverse, G.loopless]
    | succ i =>
      cases j using Fin.cases with
      | zero => simpa [liftVertex, extend, e.leftInverse] using G.symmetric i.succ 0
      | succ j => simpa [liftVertex, extend, eraseZero] using e.preserves i j

def emptyGraph : Graph 0 where
  edge i := Fin.elim0 i
  symmetric i := Fin.elim0 i
  loopless i := Fin.elim0 i

def relabelEmpty (G : Graph 0) : Relabel G emptyGraph where
  forward := id
  backward := id
  leftInverse _ := rfl
  rightInverse _ := rfl
  preserves i := Fin.elim0 i

/-- A locally verifiable sufficient condition for census completeness. It
requires an isomorphism certificate for each old representative and each possible
new row. The proof constructs a representative for any labelled input graph. -/
theorem coverageByExtension (limit : Nat) (catalog : (n : Nat) → List (Graph n))
    (base : emptyGraph ∈ catalog 0)
    (extendRow : ∀ n, n < limit → ∀ H ∈ catalog n, ∀ row : Fin n → Bool,
      ∃ K ∈ catalog (n+1), Nonempty (Relabel (extend H row) K)) :
    ∀ n, n ≤ limit → ∀ G : Graph n, ∃ H ∈ catalog n, Nonempty (Relabel G H) := by
  intro n
  induction n with
  | zero =>
    intro _ G
    exact ⟨emptyGraph, base, ⟨relabelEmpty G⟩⟩
  | succ n ih =>
    intro hn G
    obtain ⟨H, hH, ⟨e⟩⟩ := ih (Nat.le_of_succ_le hn) (eraseZero G)
    obtain ⟨K, hK, ⟨d⟩⟩ := extendRow n hn H hH (fun j => G.edge 0 (e.backward j).succ)
    exact ⟨K, hK, ⟨(liftAfterDeletion e).trans d⟩⟩

open Resolvent.Lower

/-- Polynomial matrix X I - A on the specified list of vertices. -/
def principalPencil {n : Nat} (G : Graph n) (vertices : List (Fin n)) :
    List (List Poly) :=
  vertices.map (fun i => vertices.map (fun j =>
    if i = j then [0,1] else [-(bit (G.edge i j))]))

def spokes {n : Nat} (G : Graph n) (v a b c : Fin n) : Edges3 :=
  ⟨G.edge v a, G.edge v b, G.edge v c⟩

def triangle {n : Nat} (G : Graph n) (a b c : Fin n) : Edges3 :=
  ⟨G.edge a b, G.edge a c, G.edge b c⟩

theorem fourVertexPencil {n : Nat} (G : Graph n) {v a b c : Fin n}
    (distinct : [v,a,b,c].Nodup) :
    principalPencil G [v,a,b,c] = minorMatrix (spokes G v a b c) (triangle G a b c) := by
  simp at distinct
  rcases distinct with ⟨⟨hva,hvb,hvc⟩,⟨hab,hac⟩,hbc⟩
  simp [principalPencil, minorMatrix, spokes, triangle, hva, hvb, hvc, hab, hac, hbc,
    Ne.symm hva, Ne.symm hvb, Ne.symm hvc, Ne.symm hab, Ne.symm hac, Ne.symm hbc,
    G.symmetric]

/-- A common order of the three unmarked vertices in an arbitrary marked pair. -/
def otherVertex (u v : Fin 5) (k : Nat) : Fin 5 :=
  (((List.finRange 5).erase u).erase v).getD k 0

/-- List-level certificate that each ordered pencil contains every vertex of
the indicated deletion exactly once. All 20 ordered pairs of distinct marks are covered. -/
theorem fiveLists : ∀ u v : Fin 5, u ≠ v →
    let a := otherVertex u v 0
    let b := otherVertex u v 1
    let c := otherVertex u v 2
    [u,a,b,c].Nodup ∧ [v,a,b,c].Nodup ∧
    [u,a,b,c].Perm ((List.finRange 5).erase v) ∧
    [v,a,b,c].Perm ((List.finRange 5).erase u) := by
  decide

/-- Every marked pair in any labelled order-five simple graph admits actual
vertex-deletion pencils whose determinant gap has the certified sign pattern. -/
theorem fiveGraphCertificate (G : Graph 5) (u v : Fin 5) (hne : u ≠ v) :
    ∃ (left right : List (Fin 5)) (t : Coeff),
      left.Perm ((List.finRange 5).erase v) ∧
      right.Perm ((List.finRange 5).erase u) ∧
      polyAdd (polyDet 4 (principalPencil G left))
        (polyNeg (polyDet 4 (principalPencil G right))) =
          [t.constant, t.linear, t.quadratic, 0, 0] ∧
      ¬ (t.quadratic * t.linear < 0 ∧ 0 < t.quadratic * t.constant) := by
  let a := otherVertex u v 0
  let b := otherVertex u v 1
  let c := otherVertex u v 2
  obtain ⟨hleft, hright, pleft, pright⟩ := fiveLists u v hne
  refine ⟨[u,a,b,c], [v,a,b,c],
    gap (spokes G u a b c) (spokes G v a b c) (triangle G a b c), pleft, pright, ?_, ?_⟩
  · rw [fourVertexPencil G hleft, fourVertexPencil G hright]
    apply deletion_difference
  · apply no_alternating_gap


def pencilDet4 {n} (G : Graph n) (vertices : List (Fin n)) : Poly :=
  polyDet 4 (principalPencil G vertices)

/-- The coefficient triple for a four-vertex graph is invariant under
moving any of its vertices to the front while keeping the others in order. -/
private theorem apexMoves : ∀ p q r a b c : Bool,
    let initial := coeff ⟨p,q,r⟩ ⟨a,b,c⟩
    initial = coeff ⟨p,a,b⟩ ⟨q,r,c⟩ ∧
    initial = coeff ⟨q,a,c⟩ ⟨p,r,b⟩ ∧
    initial = coeff ⟨r,b,c⟩ ⟨p,q,a⟩ := by decide

theorem det4_moveToFront {n} (G : Graph n) (vertices : List (Fin n)) (u : Fin n)
    (hlen : vertices.length = 4) (hd : vertices.Nodup) (hu : u ∈ vertices) :
    pencilDet4 G vertices = pencilDet4 G (u :: vertices.erase u) := by
  match vertices with
  | [a,b,c,d] =>
    have distinct := hd
    simp at distinct
    rcases distinct with ⟨⟨hab,hac,had⟩,⟨hbc,hbd⟩,hcd⟩
    have ⟨s1,s2,s3⟩ := apexMoves (G.edge a b) (G.edge a c) (G.edge a d)
      (G.edge b c) (G.edge b d) (G.edge c d)
    simp at hu
    rcases hu with rfl | rfl | rfl | rfl
    · simp
    all_goals simp [*]
    all_goals unfold pencilDet4
    all_goals
      rw [fourVertexPencil G hd, fourVertexPencil G (by simp; omega), minor_coefficients,
        minor_coefficients]
      simp only [spokes, triangle]
    · simpa [G.symmetric] using congrArg (fun t : Coeff =>
        [t.constant, t.linear, t.quadratic, 0, 1]) s1
    · simpa [G.symmetric] using congrArg (fun t : Coeff =>
        [t.constant, t.linear, t.quadratic, 0, 1]) s2
    · simpa [G.symmetric] using congrArg (fun t : Coeff =>
        [t.constant, t.linear, t.quadratic, 0, 1]) s3
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp [List.length_cons] at hlen

/-- The ascending deletion order and the apex-first order are explicitly
related by a single move-to-front operation. -/
private theorem erasedLists : ∀ u v : Fin 5, u ≠ v →
    let a := otherVertex u v 0
    let b := otherVertex u v 1
    let c := otherVertex u v 2
    let left := (List.finRange 5).erase v
    let right := (List.finRange 5).erase u
    left.length = 4 ∧ left.Nodup ∧ u ∈ left ∧ u :: left.erase u = [u,a,b,c] ∧
    right.length = 4 ∧ right.Nodup ∧ v ∈ right ∧ v :: right.erase v = [v,a,b,c] := by
  decide

def deletionGap5 (G : Graph 5) (u v : Fin 5) : Poly :=
  polyAdd (pencilDet4 G ((List.finRange 5).erase v))
    (polyNeg (pencilDet4 G ((List.finRange 5).erase u)))

/-- The actual deletion gap in the original vertex order, for any five-vertex
graph and any two distinct marks, has a nonalternating quadratic certificate. -/
theorem canonicalFiveCertificate (G : Graph 5) (u v : Fin 5) (hne : u ≠ v) :
    ∃ t : Coeff, deletionGap5 G u v = [t.constant, t.linear, t.quadratic, 0, 0] ∧
      ¬ (t.quadratic * t.linear < 0 ∧ 0 < t.quadratic * t.constant) := by
  obtain ⟨lLen, lDistinct, lMem, lEq, rLen, rDistinct, rMem, rEq⟩ := erasedLists u v hne
  obtain ⟨hleft, hright, _, _⟩ := fiveLists u v hne
  let a := otherVertex u v 0
  let b := otherVertex u v 1
  let c := otherVertex u v 2
  refine ⟨gap (spokes G u a b c) (spokes G v a b c) (triangle G a b c), ?_, no_alternating_gap _ _ _⟩
  unfold deletionGap5
  rw [det4_moveToFront G _ u lLen lDistinct lMem, lEq,
      det4_moveToFront G _ v rLen rDistinct rMem, rEq]
  unfold pencilDet4
  rw [fourVertexPencil G hleft, fourVertexPencil G hright]
  apply deletion_difference

/-- For every labelled five-vertex graph and every distinct pair, the
deletion-minor difference either vanishes identically or has no two distinct
positive real roots. Both determinants use the original ascending vertex order. -/
theorem fiveGraph_noTwoPositiveRoots (G : Graph 5) (u v : Fin 5) (hne : u ≠ v) :
    (∀ z : ℝ, polyEval (deletionGap5 G u v) z = 0) ∨
      ∀ x y : ℝ, 0 < x → x < y →
        ¬ (polyEval (deletionGap5 G u v) x = 0 ∧ polyEval (deletionGap5 G u v) y = 0) := by
  classical
  by_cases hz : ∀ z : ℝ, polyEval (deletionGap5 G u v) z = 0
  · exact Or.inl hz
  · obtain ⟨t, hP, hsign⟩ := canonicalFiveCertificate G u v hne
    exact Or.inr (fun _ _ hx hxy => noTwoOnCertifiedGap hP hsign hz hx hxy)

end Resolvent.Census

namespace ResolventCofactor

variable {K : Type*} [Field K]

/-- Removing vertex i deletes exactly row i and column i. -/
def deleteVertex {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (i : Fin (n+1)) :
    Matrix (Fin n) (Fin n) K := A.submatrix i.succAbove i.succAbove

/-- Factoring α out of each row converts the resolvent determinant into the
ordinary adjacency characteristic polynomial evaluated at α⁻¹. -/
theorem det_resolvent {n : ℕ} (A : Matrix (Fin n) (Fin n) K) {α : K} (hα : α ≠ 0) :
    (1 - α • A).det = α ^ n * A.charpoly.eval α⁻¹ := by
  rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  have heq : (1 - α • A) = α • (α⁻¹ • (1 : Matrix (Fin n) (Fin n) K) - A) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hα, one_smul]
  rw [heq, Matrix.det_smul, Fintype.card_fin]

/-- The diagonal cofactor has positive sign. -/
theorem diagonal_adjugate {n : ℕ} (B : Matrix (Fin (n+1)) (Fin (n+1)) K) (i : Fin (n+1)) :
    B.adjugate i i = (deleteVertex B i).det := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul]
  norm_num [deleteVertex]

theorem delete_resolvent {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (i : Fin (n+1)) (α : K) :
    deleteVertex (1 - α • A) i = 1 - α • deleteVertex A i := by
  unfold deleteVertex
  change ((1 : Matrix (Fin (n+1)) (Fin (n+1)) K).submatrix i.succAbove i.succAbove -
    α • A.submatrix i.succAbove i.succAbove) = _
  rw [Matrix.submatrix_one _ Fin.succAbove_right_injective]

/-- A deleted characteristic polynomial gives the inverse diagonal, with
a prefactor shared by every vertex. -/
theorem diagonal_eq_scaled_deleted {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (i : Fin (n+1)) {α : K} (hα : α ≠ 0) :
    (1 - α • A)⁻¹ i i = ((1 - α • A).det⁻¹ * α ^ n) * (deleteVertex A i).charpoly.eval α⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, diagonal_adjugate,
    delete_resolvent, det_resolvent (deleteVertex A i) hα, mul_assoc]

/-- A nonsingular resolvent has nonvanishing characteristic denominator at
the reciprocal parameter. -/
theorem eval_charpoly_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) K) {α : K}
    (hα : α ≠ 0) (hu : IsUnit (1 - α • A)) : A.charpoly.eval α⁻¹ ≠ 0 := by
  have h := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  rw [det_resolvent A hα] at h
  exact right_ne_zero_of_mul h

/-- The standard quotient formula: RCᵢ(α) = x pᵢ(x)/p(x) for x = 1/α. -/
theorem diagonal_eq_charpoly_quotient {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (i : Fin (n+1)) {α : K}
    (hα : α ≠ 0) (hu : IsUnit (1 - α • A)) :
    (1 - α • A)⁻¹ i i =
      α⁻¹ * (deleteVertex A i).charpoly.eval α⁻¹ / A.charpoly.eval α⁻¹ := by
  rw [diagonal_eq_scaled_deleted A i hα, det_resolvent A hα, pow_succ]
  field_simp [hα, eval_charpoly_ne_zero A hα hu]

/-- The centralities of two vertices tie if and only if their deleted
characteristic polynomials agree at the reciprocal parameter. -/
theorem centrality_tie_iff {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (i j : Fin (n+1)) {α : K} (hα : α ≠ 0) (hunit : IsUnit (1 - α • A)) :
    (1 - α • A)⁻¹ i i = (1 - α • A)⁻¹ j j ↔
      (deleteVertex A i).charpoly.eval α⁻¹ = (deleteVertex A j).charpoly.eval α⁻¹ := by
  rw [diagonal_eq_scaled_deleted A i hα, diagonal_eq_scaled_deleted A j hα]
  apply mul_right_inj'
  exact mul_ne_zero (inv_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero) (pow_ne_zero _ hα)

end ResolventCofactor

namespace Resolvent.Census
open Resolvent.Lower
open ResolventCofactor

/-- The usual 0–1 real adjacency matrix. -/
def realAdj {n : ℕ} (G : Graph n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (bit (G.edge i j) : ℝ)

def fourAdj (s t : Edges3) : Matrix (Fin 4) (Fin 4) ℝ :=
  let p : ℝ := bit s.x
  let q : ℝ := bit s.y
  let r : ℝ := bit s.z
  let a : ℝ := bit t.x
  let b : ℝ := bit t.y
  let c : ℝ := bit t.z
  !![0,p,q,r; p,0,a,b; q,a,0,c; r,b,c,0]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
/-- Leibniz expansion of a four-by-four adjacency characteristic polynomial
matches the coefficient computation used by the finite certificate. -/
theorem eval_fourAdj (s t : Edges3) (x : ℝ) :
    (fourAdj s t).charpoly.eval x =
      polyEval [(coeff s t).constant, (coeff s t).linear, (coeff s t).quadratic, 0, 1] x := by
  rw [Matrix.eval_charpoly, Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_succ, Matrix.submatrix_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, Matrix.sub_apply, fourAdj, Fin.succAbove, Fin.castSucc, polyEval, coeff]
  rcases s with ⟨p,q,r⟩
  rcases t with ⟨a,b,c⟩
  cases p <;> cases q <;> cases r <;> cases a <;> cases b <;> cases c <;>
    norm_num [bit] <;> ring_nf <;> simp

private theorem erase_labels (i : Fin 5) :
    (List.finRange 5).erase i = [i.succAbove 0, i.succAbove 1, i.succAbove 2, i.succAbove 3] := by
  revert i
  decide

private theorem distinct_labels (i : Fin 5) :
    [i.succAbove 0, i.succAbove 1, i.succAbove 2, i.succAbove 3].Nodup := by
  revert i
  decide

theorem delete_realAdj (G : Graph 5) (i : Fin 5) :
    deleteVertex (realAdj G) i =
      fourAdj (spokes G (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) (i.succAbove 3))
        (triangle G (i.succAbove 1) (i.succAbove 2) (i.succAbove 3)) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [realAdj, deleteVertex, fourAdj, spokes, triangle, G.loopless] <;> first | rfl | (simp [bit]; rw [G.symmetric])

theorem eval_deleted_five (G : Graph 5) (i : Fin 5) (x : ℝ) :
    (deleteVertex (realAdj G) i).charpoly.eval x =
      polyEval (pencilDet4 G ((List.finRange 5).erase i)) x := by
  rw [delete_realAdj, eval_fourAdj, erase_labels]
  unfold pencilDet4
  rw [fourVertexPencil G (distinct_labels i), minor_coefficients]

theorem eval_add (p q : Poly) (x : ℝ) : polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyEval]
    | cons b q =>
      simp only [polyAdd]
      change (↑(a+b : Int) : ℝ) + x * polyEval (polyAdd p q) x =
        (↑a + x * polyEval p x) + (↑b + x * polyEval q x)
      rw [ih, Int.cast_add]
      ring

theorem eval_neg (p : Poly) (x : ℝ) : polyEval (polyNeg p) x = -polyEval p x := by
  induction p with
  | nil => simp [polyEval, polyNeg]
  | cons a p ih =>
    change (↑(-a) : ℝ) + x * polyEval (polyNeg p) x = -(↑a + x * polyEval p x)
    rw [ih, Int.cast_neg]
    ring

theorem centrality_tie_iff_five_gap (G : Graph 5) (u v : Fin 5) {α : ℝ} (hα : α ≠ 0)
    (hunit : IsUnit (1 - α • realAdj G)) :
    (1 - α • realAdj G)⁻¹ u u = (1 - α • realAdj G)⁻¹ v v ↔
      polyEval (deletionGap5 G u v) α⁻¹ = 0 := by
  rw [centrality_tie_iff _ _ _ hα hunit, deletionGap5, eval_add, eval_neg,
    ← eval_deleted_five, ← eval_deleted_five, ← sub_eq_add_neg, sub_eq_zero, eq_comm]

/-- For a fixed pair of vertices in any five-vertex simple graph, the
resolvent diagonal entries either tie for every positive nonsingular parameter,
or tie for at most one such parameter. This includes the admissible interval. -/
theorem fiveGraph_centrality_alternative (G : Graph 5) (u v : Fin 5) (hne : u ≠ v) :
    (∀ α : ℝ, 0 < α → IsUnit (1 - α • realAdj G) →
      (1 - α • realAdj G)⁻¹ u u = (1 - α • realAdj G)⁻¹ v v) ∨
    (∀ α β : ℝ, 0 < α → α < β → IsUnit (1 - α • realAdj G) → IsUnit (1 - β • realAdj G) →
      ¬ ((1 - α • realAdj G)⁻¹ u u = (1 - α • realAdj G)⁻¹ v v ∧
         (1 - β • realAdj G)⁻¹ u u = (1 - β • realAdj G)⁻¹ v v)) := by
  rcases fiveGraph_noTwoPositiveRoots G u v hne with h | h
  · exact Or.inl fun α hα hu => (centrality_tie_iff_five_gap G u v hα.ne' hu).mpr (h _)
  · right
    intro α β hα hab haunit hbunit ht
    have hβ := hα.trans hab
    exact h β⁻¹ α⁻¹ (inv_pos.mpr hβ) ((inv_lt_inv₀ hβ hα).mpr hab)
      ⟨(centrality_tie_iff_five_gap G u v hβ.ne' hbunit).mp ht.2,
       (centrality_tie_iff_five_gap G u v hα.ne' haunit).mp ht.1⟩

end Resolvent.Census

namespace Resolvent.Census

/-- Put a scalar one at the new isolated vertex, keeping the original matrix
as the other diagonal block. -/
def pad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (A i))

theorem pad_one {n : ℕ} : pad (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [pad, Matrix.one_apply, eq_comm]

theorem pad_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : pad A * pad B = pad (A * B) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, pad]

theorem pad_unit_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hu : IsUnit A) :
    IsUnit (pad A) ∧ (pad A)⁻¹ = pad A⁻¹ := by
  have hx : pad A * pad A⁻¹ = 1 := by
    rw [pad_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), pad_one]
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hx),
    Matrix.inv_eq_right_inv hx⟩

theorem isolated_shift {n : ℕ} (G : Graph n) (α : ℝ) :
    1 - α • realAdj (extend G fun _ => false) = pad (1 - α • realAdj G) := by
  have hzero (k : Fin n) : (0 : Fin (n+1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, realAdj,
      extend, pad, Resolvent.Lower.bit, hzero]
  split_ifs <;> simp_all

/-- On every positive parameter for which the matrix is nonsingular, two
diagonal centralities are either identical, or have at most one tie. -/
def atMostOneOrIdentical (n : ℕ) : Prop := ∀ (G : Graph n) (u v : Fin n), u ≠ v →
    (∀ α : ℝ, 0 < α → IsUnit (1 - α • realAdj G) →
      (1 - α • realAdj G)⁻¹ u u = (1 - α • realAdj G)⁻¹ v v) ∨
    (∀ α β : ℝ, 0 < α → α < β → IsUnit (1 - α • realAdj G) → IsUnit (1 - β • realAdj G) →
      ¬ ((1 - α • realAdj G)⁻¹ u u = (1 - α • realAdj G)⁻¹ v v ∧
         (1 - β • realAdj G)⁻¹ u u = (1 - β • realAdj G)⁻¹ v v))

theorem lower_one_order {n : ℕ} (h : atMostOneOrIdentical (n+1)) : atMostOneOrIdentical n := by
  intro G u v huv
  let H := extend G (fun _ => false)
  have facts (α : ℝ) (ha : IsUnit (1 - α • realAdj G)) :
      IsUnit (1 - α • realAdj H) ∧ ((1 - α • realAdj H)⁻¹ u.succ u.succ =
      (1 - α • realAdj H)⁻¹ v.succ v.succ ↔ (1 - α • realAdj G)⁻¹ u u =
      (1 - α • realAdj G)⁻¹ v v) := by
    change IsUnit (1 - α • realAdj (extend G _)) ∧ _
    rw [show (1 - α • realAdj H) = pad (1 - α • realAdj G) from isolated_shift G α]
    obtain ⟨hu, hi⟩ := pad_unit_inv _ ha
    exact ⟨hu, by rw [hi]; rfl⟩
  rcases h H u.succ v.succ (Fin.succ_injective n |>.ne huv) with hl | hr
  · left
    intro α hα ha
    exact (facts α ha).2.mp (hl α hα (facts α ha).1)
  · right
    intro α β hα hab ha hb hc
    exact hr α β hα hab (facts α ha).1 (facts β hb).1
      ⟨(facts α ha).2.mpr hc.1, (facts β hb).2.mpr hc.2⟩

theorem order_at_most_five (n : ℕ) (hn : n ≤ 5) : atMostOneOrIdentical n := by
  have h5 : atMostOneOrIdentical 5 := fiveGraph_centrality_alternative
  interval_cases n
  all_goals repeat first | exact h5 | apply lower_one_order

end Resolvent.Census
