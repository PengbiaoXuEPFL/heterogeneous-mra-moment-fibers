import Tier1.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Localization.FractionRing

/-! # From differentiated relations to global polynomial minor identities -/

namespace Tier1

open Matrix

variable {d : ParameterPolynomial}
  {D : Matrix (Fin 16) (Fin 17) ParameterPolynomial}
  {E : Matrix (Fin 3) (Fin 17) ParameterPolynomial}
  {Q : Matrix (Fin 3) (Fin 16) ParameterPolynomial}
  {J : Matrix (Fin 19) (Fin 17) ParameterPolynomial}
  {L : Matrix (Fin 19) (Fin 16) ParameterPolynomial}
  {U : Matrix (Fin 19) (Fin 3) ParameterPolynomial}

private theorem regular_factorization {F : Type*} [Field F] (φ : ParameterPolynomial →+* F)
    (hE : d • E = Q * D) (hJ : J = L * D + U * E) (hd : φ d ≠ 0) :
    ∃ W : Matrix (Fin 19) (Fin 16) F, J.map φ = W * D.map φ := by
  have hEφ : φ d • E.map φ = Q.map φ * D.map φ := by
    rw [← Matrix.map_mul]
    ext i j
    simpa [Matrix.smul_apply, smul_eq_mul] using congrArg φ (congrFun (congrFun hE i) j)
  have hsolve : E.map φ = (φ d)⁻¹ • (Q.map φ * D.map φ) := by
    rw [← hEφ, inv_smul_smul₀ hd]
  refine ⟨L.map φ + (φ d)⁻¹ • (U.map φ * Q.map φ), ?_⟩
  rw [hJ, Matrix.map_add φ (map_add φ), Matrix.map_mul, Matrix.map_mul, hsolve,
    Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]

/-- The evaluated Jacobian factors through the sixteen complementary rows
where the common denominator is nonzero. -/
theorem rank16_on_regular {F : Type*} [Field F] (φ : ParameterPolynomial →+* F)
    (hE : d • E = Q * D) (hJ : J = L * D + U * E) (hd : φ d ≠ 0) :
    (J.map φ).rank ≤ 16 := by
  obtain ⟨W, hW⟩ := regular_factorization φ hE hJ hd
  rw [hW]
  exact (Matrix.rank_mul_le_left _ _).trans W.rank_le_width

/-- Injectivity of the fraction-field embedding turns the rank bound at the
generic point into identities of polynomials, before any specialization. -/
theorem det17_polynomial_zero (hE : d • E = Q * D) (hJ : J = L * D + U * E)
    (hd : d ≠ 0) (r : Fin 17 → Fin 19) (c : Fin 17 → Fin 17) :
    (J.submatrix r c).det = 0 := by
  let K := FractionRing ParameterPolynomial
  let φ := algebraMap ParameterPolynomial K
  have hinj := IsFractionRing.injective ParameterPolynomial K
  have hφd : φ d ≠ 0 := by simpa only [map_zero] using hinj.ne hd
  obtain ⟨W, hW⟩ := regular_factorization φ hE hJ hφd
  apply hinj
  change φ (J.submatrix r c).det = φ 0
  rw [map_zero, φ.map_det]
  change ((J.map φ).submatrix r c).det = 0
  rw [hW, Matrix.submatrix_mul W (D.map φ) r id c Function.bijective_id]
  by_contra hdet
  have hfull := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hsmall := (Matrix.rank_mul_le_left (W.submatrix r id) ((D.map φ).submatrix id c)).trans
    (W.submatrix r id).rank_le_width
  simp only [Fintype.card_fin] at hfull
  omega

/-- Over a field, full column rank would supply a basis drawn from the
actual rows, hence a nonzero maximal minor. This applies also on det H = 0. -/
theorem rank16_of_minor_vanishing {F : Type*} [Field F] (φ : ParameterPolynomial →+* F)
    (h : ∀ (r : Fin 17 → Fin 19) (c : Fin 17 → Fin 17), (J.submatrix r c).det = 0) :
    (J.map φ).rank ≤ 16 := by
  classical
  let M := J.map φ
  change M.rank ≤ 16
  by_contra hn
  have hu := M.rank_le_width
  have hr : Module.finrank F (Submodule.span F (Set.range M.row)) = 17 := by
    rw [← M.rank_eq_finrank_span_row]
    omega
  have hex := Submodule.exists_fun_fin_finrank_span_eq F (Set.range M.row)
  rw [hr] at hex
  obtain ⟨f, hfmem, _, hf⟩ := hex
  choose r hr using hfmem
  have hli : LinearIndependent F (M.submatrix r id).row := by
    convert hf using 1
    exact funext fun i => hr i
  have hzero : (M.submatrix r id).det = 0 := by
    change (φ.mapMatrix (J.submatrix r id)).det = 0
    rw [← φ.map_det, h, map_zero]
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hzero
  exact hv (Matrix.vecMul_injective_iff.mpr hli (hv'.trans (Matrix.zero_vecMul _).symm))

end Tier1
