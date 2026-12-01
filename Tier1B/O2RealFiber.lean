import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Tier1B.BandlimitTransfer
import Mathlib.Tactic

/-! # An explicit real two-parameter fiber of fourth-order harmonic moments -/

namespace Tier1B.Fiber
open scoped BigOperators ComplexConjugate

noncomputable def q₂ (t : ℝ) := t^2 - t/5 - 3/5
noncomputable def F (u t : ℝ) := t^3 - t + u*q₂ t
noncomputable def P (t : ℝ) := -143*t^2 + 102*t + 441
noncomputable def Q (t : ℝ) := -(971/2)*t^2 - (343/2)*t + 802
noncomputable def B (v t : ℝ) := -8865*t^2 + 4*t + 9261 + v*q₂ t

structure Roots (u : ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : a ∈ Set.Ioo (-101/100) (-99/100)
  hb : b ∈ Set.Ioo (-1/100) (1/100)
  hc : c ∈ Set.Ioo (99/100) (101/100)
  fa : F u a = 0
  fb : F u b = 0
  fc : F u c = 0

noncomputable def node {u : ℝ} (r : Roots u) : Fin 3 → ℝ := ![r.a,r.b,r.c]

/-- Expectation of the quadratic Lagrange basis at x, for centered moments 1, 1/3, 2/3. -/
noncomputable def lagWeight (x y z : ℝ) := (2/3 - (y+z)/3 + y*z) / ((x-y)*(x-z))

noncomputable def weights {u : ℝ} (r : Roots u) : Fin 3 → ℝ :=
  ![lagWeight r.a r.b r.c, lagWeight r.b r.a r.c, lagWeight r.c r.a r.b]

/-- Real parts of all weight-zero Fourier monomials through degree four, modulo conjugation. -/
noncomputable def coords (s p q b : ℝ) : Fin 15 → ℝ :=
  ![s,s^2,p,q,s^3,s*p,s*q,b,s^4,s^2*p,s^2*q,p^2,p*q,q^2,s*b]

end Tier1B.Fiber

namespace Tier1B.Fiber

private theorem open_root_of_ivt {l h : ℝ} {f : ℝ → ℝ} (hlh : l ≤ h) (hf : Continuous f)
    (hl : f l < 0) (hh : 0 < f h) : ∃ t ∈ Set.Ioo l h, f t = 0 := by
  obtain ⟨t, ht, he⟩ := (intermediate_value_Icc hlh hf.continuousOn)
    (show (0 : ℝ) ∈ Set.Icc (f l) (f h) from ⟨hl.le, hh.le⟩)
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 (fun e => hl.ne (e ▸ he)),
    lt_of_le_of_ne ht.2 (fun e => hh.ne' (e ▸ he))⟩, he⟩

/-- Three separated real roots throughout the closed parameter interval. -/
theorem isolated_roots {u : ℝ} (hu : |u| ≤ 1/1000) : Nonempty (Roots u) := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have continuousF : Continuous (F u) := by unfold F q₂; fun_prop
  have hl₁ : F u (-101/100) < 0 := by unfold F q₂; nlinarith
  have hh₁ : 0 < F u (-99/100) := by unfold F q₂; nlinarith
  have hl₂ : 0 < F u (-1/100) := by unfold F q₂; nlinarith
  have hh₂ : F u (1/100) < 0 := by unfold F q₂; nlinarith
  have hl₃ : F u (99/100) < 0 := by unfold F q₂; nlinarith
  have hh₃ : 0 < F u (101/100) := by unfold F q₂; nlinarith
  obtain ⟨a,ha,fa⟩ := open_root_of_ivt (by norm_num) continuousF hl₁ hh₁
  obtain ⟨b,hb,fb⟩ := open_root_of_ivt (l := -1/100) (h := 1/100) (f := fun t => -F u t) (by norm_num)
    continuousF.neg (neg_neg_of_pos hl₂) (neg_pos.mpr hh₂)
  obtain ⟨c,hc,fc⟩ := open_root_of_ivt (by norm_num) continuousF hl₃ hh₃
  exact ⟨⟨a,b,c,ha,hb,hc,fa,neg_eq_zero.mp fb,fc⟩⟩

theorem roots_lt {u : ℝ} (r : Roots u) : r.a < r.b ∧ r.b < r.c := by
  exact ⟨by linarith [r.ha.2, r.hb.1], by linarith [r.hb.2, r.hc.1]⟩

/-- A quadratic vanishing at three distinct ordered points has all coefficients zero. -/
private theorem quadratic_unique {a b c A B C : ℝ} (hab : a < b) (hbc : b < c)
    (ha : A*a^2+B*a+C = 0) (hb : A*b^2+B*b+C = 0) (hc : A*c^2+B*c+C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h₁ : (a-b)*(A*(a+b)+B) = 0 := by linear_combination ha - hb
  have h₂ : (b-c)*(A*(b+c)+B) = 0 := by linear_combination hb - hc
  have h₃ := (mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr hab.ne)
  have h₄ := (mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr hbc.ne)
  have h₅ : (a-c)*A = 0 := by linear_combination h₃ - h₄
  have hA := (mul_eq_zero.mp h₅).resolve_left (sub_ne_zero.mpr (hab.trans hbc).ne)
  subst A
  simp_all

private theorem support_coefficients {u : ℝ} (r : Roots u) :
    u+r.a+r.b+r.c = 0 ∧ -1-u/5-(r.a*r.b+r.b*r.c+r.c*r.a) = 0 ∧
    -3*u/5+r.a*r.b*r.c = 0 := by
  obtain ⟨hab,hbc⟩ := roots_lt r
  apply quadratic_unique hab hbc
  · convert r.fa using 1
    unfold F q₂
    ring
  · convert r.fb using 1
    unfold F q₂
    ring
  · convert r.fc using 1
    unfold F q₂
    ring

theorem support_factorization {u : ℝ} (r : Roots u) (t : ℝ) :
    F u t = (t-r.a)*(t-r.b)*(t-r.c) := by
  obtain ⟨h₁,h₂,h₃⟩ := support_coefficients r
  unfold F q₂
  linear_combination t^2*h₁ + t*h₂ + h₃

end Tier1B.Fiber

namespace Tier1B.Fiber

private theorem product_abs_bound {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

/-- Compare the signed Lagrange numerators and denominators on the three disjoint windows. -/
private theorem all_weight_bounds {u : ℝ} (r : Roots u) (k : Fin 3) :
    3/20 < weights r k := by
  obtain ⟨ha, ha'⟩ := r.ha
  obtain ⟨hb, hb'⟩ := r.hb
  obtain ⟨hc, hc'⟩ := r.hc
  have hab : |r.a| ≤ 101/100 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbb : |r.b| ≤ 1/100 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hcb : |r.c| ≤ 101/100 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hac : 99/100 * (99/100) ≤ (-r.a) * r.c := by
    apply mul_le_mul <;> linarith
  have habs : r.b - r.a ≤ 102/100 := by linarith
  have hbc : r.c - r.b ≤ 102/100 := by linarith
  have hacs : r.c - r.a ≤ 202/100 := by linarith
  fin_cases k
  · change 3/20 < lagWeight r.a r.b r.c
    apply (lt_div_iff₀ (mul_pos_of_neg_of_neg (by linarith) (by linarith))).mpr
    have hm := mul_le_mul habs hacs (by linarith : 0 ≤ r.c - r.a) (by norm_num)
    have hp := (abs_le.mp (product_abs_bound hbb hcb)).1
    nlinarith only [hm, hp, hb', hc']
  · change 3/20 < lagWeight r.b r.a r.c
    apply (lt_div_iff_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith))).mpr
    have hm := mul_le_mul habs hbc (by linarith : 0 ≤ r.c - r.b) (by norm_num)
    nlinarith only [hm, hac, ha, hc]
  · change 3/20 < lagWeight r.c r.a r.b
    apply (lt_div_iff₀ (mul_pos (by linarith) (by linarith))).mpr
    have hm := mul_le_mul hacs hbc (by linarith : 0 ≤ r.c - r.b) (by norm_num)
    have hp := (abs_le.mp (product_abs_bound hab hbb)).1
    nlinarith only [hm, hp, ha', hb']

private theorem phase_term_bounds {t v : ℝ} (lo : -(101/100) ≤ t) (hi : t ≤ 101/100)
    (hv : |v| ≤ 1) : -1 ≤ v*q₂ t ∧ v*q₂ t ≤ 1 := by
  have hq : |q₂ t| ≤ 1 := by
    rw [abs_le, q₂]
    constructor
    · nlinarith only [sq_nonneg t, hi]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo), lo]
  simpa using abs_le.mp (product_abs_bound hv hq)

private theorem slack_from_bounds {p q b p₀ q₀ b₀ : ℝ} (hp : p₀ < p) (hq : q₀ < q)
    (hb : -b₀ ≤ b ∧ b ≤ b₀) (hp₀ : 0 ≤ p₀) (hq₀ : 0 ≤ q₀)
    (h : 17000000 < p₀^2*q₀ - b₀^2) : 17000000 < p^2*q - b^2 := by
  have hsq : p₀^2 ≤ p^2 := by gcongr
  have hm := mul_le_mul hsq hq.le hq₀ (sq_nonneg p)
  nlinarith only [h, hm, mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hb.1)]

/-- Strict physical feasibility, uniformly on all three root windows and the full v interval. -/
theorem feasible_bounds {u v : ℝ} (r : Roots u) (hv : |v| ≤ 1) (k : Fin 3) :
    3/20 < weights r k ∧ 192 < P (node r k) ∧ 133 < Q (node r k) ∧
      17000000 < P (node r k)^2 * Q (node r k) - B v (node r k)^2 := by
  refine ⟨all_weight_bounds r k, ?_⟩
  fin_cases k
  · change 192 < P r.a ∧ 133 < Q r.a ∧ 17000000 < P r.a^2*Q r.a - B v r.a^2
    obtain ⟨hl, hu⟩ := r.ha
    have hs := mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hu.le)
    have hz := sq_nonneg (r.a - (-1 : ℝ))
    have hp : 192 < P r.a := by unfold P; nlinarith only [hl, hu, hs]
    have hq : 479 < Q r.a := by unfold Q; nlinarith only [hl, hu, hs]
    obtain ⟨hf, hf'⟩ := phase_term_bounds (t := r.a) (by linarith) (by linarith) hv
    have hb : -575 ≤ B v r.a ∧ B v r.a ≤ 575 := by
      unfold B
      constructor <;> nlinarith only [hl, hu, hs, hz, hf, hf']
    exact ⟨by linarith only [hp], by linarith only [hq],
      slack_from_bounds hp hq hb (by norm_num) (by norm_num) (by norm_num)⟩
  · change 192 < P r.b ∧ 133 < Q r.b ∧ 17000000 < P r.b^2*Q r.b - B v r.b^2
    obtain ⟨hl, hu⟩ := r.hb
    have hs := mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hu.le)
    have hz := sq_nonneg (r.b - (0 : ℝ))
    have hp : 439 < P r.b := by unfold P; nlinarith only [hl, hu, hs]
    have hq : 800 < Q r.b := by unfold Q; nlinarith only [hl, hu, hs]
    obtain ⟨hf, hf'⟩ := phase_term_bounds (t := r.b) (by linarith) (by linarith) hv
    have hb : -9265 ≤ B v r.b ∧ B v r.b ≤ 9265 := by
      unfold B
      constructor <;> nlinarith only [hl, hu, hs, hz, hf, hf']
    exact ⟨by linarith only [hp], by linarith only [hq],
      slack_from_bounds hp hq hb (by norm_num) (by norm_num) (by norm_num)⟩
  · change 192 < P r.c ∧ 133 < Q r.c ∧ 17000000 < P r.c^2*Q r.c - B v r.c^2
    obtain ⟨hl, hu⟩ := r.hc
    have hs := mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hu.le)
    have hz := sq_nonneg (r.c - (1 : ℝ))
    have hp : 398 < P r.c := by unfold P; nlinarith only [hl, hu, hs]
    have hq : 133 < Q r.c := by unfold Q; nlinarith only [hl, hu, hs]
    obtain ⟨hf, hf'⟩ := phase_term_bounds (t := r.c) (by linarith) (by linarith) hv
    have hb : -582 ≤ B v r.c ∧ B v r.c ≤ 582 := by
      unfold B
      constructor <;> nlinarith only [hl, hu, hs, hz, hf, hf']
    exact ⟨by linarith only [hp], by linarith only [hq],
      slack_from_bounds hp hq hb (by norm_num) (by norm_num) (by norm_num)⟩

end Tier1B.Fiber

namespace Tier1B.Fiber
/-- Quadratic interpolation with the centered moments 1, 1/3 and 2/3. -/
private theorem lagrange_exact (x y z h₀ h₁ h₂ : ℝ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    lagWeight x y z * (h₀ + h₁*x + h₂*x^2) +
    lagWeight y x z * (h₀ + h₁*y + h₂*y^2) +
    lagWeight z x y * (h₀ + h₁*z + h₂*z^2) = h₀ + h₁/3 + 2*h₂/3 := by
  unfold lagWeight
  have hyx : y - x = -(x - y) := by ring
  have hzx : z - x = -(x - z) := by ring
  have hzy : z - y = -(y - z) := by ring
  rw [hyx, hzx, hzy]
  field_simp [sub_ne_zero.mpr hxy, sub_ne_zero.mpr hxz, sub_ne_zero.mpr hyz]
  ring

noncomputable def powerMoment {u : ℝ} (r : Roots u) (n : ℕ) : ℝ :=
  ∑ k, weights r k * node r k ^ n

/-- Lagrange interpolation gives degrees 0, 1 and 2. The two cubic recurrences give 3 and 4. -/
theorem centered_power_moments {u : ℝ} (r : Roots u) :
    powerMoment r 0 = 1 ∧ powerMoment r 1 = 1/3 ∧ powerMoment r 2 = 2/3 ∧
      powerMoment r 3 = 1/3 ∧ powerMoment r 4 = 2/3 := by
  have hab : r.a < r.b := lt_trans r.ha.2 (lt_trans (by norm_num) r.hb.1)
  have hbc : r.b < r.c := lt_trans r.hb.2 (lt_trans (by norm_num) r.hc.1)
  have H (a b c : ℝ) := lagrange_exact r.a r.b r.c a b c hab.ne (hab.trans hbc).ne hbc.ne
  have h0 : powerMoment r 0 = 1 := by
    simpa [powerMoment, Fin.sum_univ_succ, weights, node, add_assoc] using H 1 0 0
  have h1 : powerMoment r 1 = 1/3 := by
    simpa [powerMoment, Fin.sum_univ_succ, weights, node, add_assoc] using H 0 1 0
  have h2 : powerMoment r 2 = 2/3 := by
    simpa [powerMoment, Fin.sum_univ_succ, weights, node, add_assoc] using H 0 0 1
  have hF (k : Fin 3) : F u (node r k) = 0 := by
    fin_cases k
    · exact r.fa
    · exact r.fb
    · exact r.fc
  have recurrence (d : ℕ) : powerMoment r (d+3) - powerMoment r (d+1) +
      u*(powerMoment r (d+2) - powerMoment r (d+1)/5 - 3*powerMoment r d/5) = 0 := by
    calc
      _ = ∑ k, weights r k * node r k ^ d * F u (node r k) := by
        simp only [powerMoment, Fin.sum_univ_succ, F, q₂, pow_add]
        ring
      _ = 0 := by simp [hF]
  have h3 : powerMoment r 3 = 1/3 := by
    have h := recurrence 0
    norm_num [h0,h1,h2] at h
    linarith
  have h4 : powerMoment r 4 = 2/3 := by
    have h := recurrence 1
    norm_num [h1,h2,h3] at h
    linarith
  exact ⟨h0,h1,h2,h3,h4⟩

theorem weights_sum {u : ℝ} (r : Roots u) : ∑ k, weights r k = 1 := by
  simpa [powerMoment] using (centered_power_moments r).1

/-- The physical reference has DC coordinates 512, 513, 514 and weights (1,2,3)/6. -/
noncomputable def baseMoment (i : Fin 15) : ℝ :=
  coords 512 (P (-1)) (Q (-1)) (B 0 (-1)) i / 6 +
  coords 513 (P 0) (Q 0) (B 0 0) i / 3 +
  coords 514 (P 1) (Q 1) (B 0 1) i / 2

/-- All fifteen mixed moments equal their reference values, for every choice of roots. -/
theorem coeff_moments_constant {u : ℝ} (r : Roots u) (v : ℝ) (i : Fin 15) :
    (∑ k, weights r k * coords (node r k + 513) (P (node r k)) (Q (node r k))
      (B v (node r k)) i) = baseMoment i := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := centered_power_moments r
  norm_num [powerMoment, Fin.sum_univ_succ] at h0 h1 h2 h3 h4
  fin_cases i <;> norm_num [Fin.sum_univ_succ, baseMoment, coords, P, Q, B, q₂]
  · linear_combination (513) * h0 + (1) * h1
  · linear_combination (263169) * h0 + (1026) * h1 + (1) * h2
  · linear_combination (441) * h0 + (102) * h1 + (-143) * h2
  · linear_combination (802) * h0 + (-343/2) * h1 + (-971/2) * h2
  · linear_combination (135005697) * h0 + (789507) * h1 + (1539) * h2 + (1) * h3
  · linear_combination (226233) * h0 + (52767) * h1 + (-73257) * h2 + (-143) * h3
  · linear_combination (411426) * h0 + (-174355/2) * h1 + (-249233) * h2 + (-971/2) * h3
  · linear_combination (9261 - 3*v/5) * h0 + (4 - v/5) * h1 + (v - 8865) * h2
  · linear_combination (69257922561) * h0 + (540022788) * h1 + (1579014) * h2 + (2052) * h3 + (1) * h4
  · linear_combination (116057529) * h0 + (27295704) * h1 + (-37528074) * h2 + (-146616) * h3 + (-143) * h4
  · linear_combination (211061538) * h0 + (-88621263/2) * h1 + (-255887413/2) * h2 + (-996589/2) * h3 + (-971/2) * h4
  · linear_combination (194481) * h0 + (89964) * h1 + (-115722) * h2 + (-29172) * h3 + (20449) * h4
  · linear_combination (353682) * h0 + (12345/2) * h1 + (-692569/2) * h2 + (-49993/2) * h3 + (138853/2) * h4
  · linear_combination (643204) * h0 + (-275086) * h1 + (-2997319/4) * h2 + (333053/2) * h3 + (942841/4) * h4
  · linear_combination (4750893 - 1539*v/5) * h0 + (11313 - 516*v/5) * h1 + (2564*v/5 - 4547741) * h2 + (v - 8865) * h3

end Tier1B.Fiber

namespace Tier1B.Fiber
open scoped BigOperators ComplexConjugate
noncomputable section

/-- Real Fourier signals have a real DC coefficient and conjugate negative frequencies. -/
structure Signal where
  dc : ℝ
  z₁ : ℂ
  z₂ : ℂ

def signalCoords (x : Signal) : Fin 15 → ℝ :=
  coords x.dc (Complex.normSq x.z₁) (Complex.normSq x.z₂) ((x.z₁^2 * conj x.z₂).re)

def rotate (v : ℂ) (x : Signal) : Signal := ⟨x.dc, v*x.z₁, v^2*x.z₂⟩
def reflect (x : Signal) : Signal := ⟨x.dc, conj x.z₁, conj x.z₂⟩

theorem rotation_invariant (v : ℂ) (hv : Complex.normSq v = 1) (x : Signal) :
    signalCoords (rotate v x) = signalCoords x := by
  have h : v * conj v = 1 := by rw [Complex.mul_conj, hv, Complex.ofReal_one]
  have hphase : (v * x.z₁)^2 * conj (v^2 * x.z₂) = x.z₁^2 * conj x.z₂ := by
    rw [map_mul, map_pow]
    calc
      _ = (v * conj v)^2 * (x.z₁^2 * conj x.z₂) := by ring
      _ = _ := by rw [h]; simp
  dsimp only [signalCoords, rotate]
  rw [hphase]
  simp only [map_mul, map_pow, hv, one_mul, one_pow]

theorem reflection_invariant (x : Signal) : signalCoords (reflect x) = signalCoords x := by
  have h : (conj x.z₁)^2 * conj (conj x.z₂) = conj (x.z₁^2 * conj x.z₂) := by
    rw [map_mul, map_pow]
  dsimp only [signalCoords, reflect]
  rw [h, Complex.conj_re, Complex.normSq_conj, Complex.normSq_conj]

/-- The three physical coefficients reconstructed from powers and the real bispectrum. -/
def liftSignal (s p q b : ℝ) : Signal :=
  ⟨s, (Real.sqrt p : ℝ), ⟨b/p, Real.sqrt (p^2*q-b^2)/p⟩⟩

theorem real_signal_lift {s p q b : ℝ} (hp : 0 < p) (hd : 0 ≤ p^2*q-b^2) :
    ‖(liftSignal s p q b).z₁‖^2 = p ∧ ‖(liftSignal s p q b).z₂‖^2 = q ∧
    (((liftSignal s p q b).z₁)^2 * conj (liftSignal s p q b).z₂).re = b := by
  have h1 := Real.sq_sqrt hp.le
  have h2 := Real.sq_sqrt hd
  constructor
  · simp only [← Complex.normSq_eq_norm_sq, liftSignal, Complex.normSq_ofReal, ← sq]
    exact h1
  constructor
  · simp only [← Complex.normSq_eq_norm_sq, liftSignal, Complex.normSq_mk]
    field_simp
    nlinarith only [h2]
  · simp [liftSignal, ← Complex.ofReal_pow, Complex.mul_re, h1]
    field_simp

def atom {u : ℝ} (r : Roots u) (v : ℝ) (k : Fin 3) : Signal :=
  let t := node r k
  liftSignal (t + 513) (P t) (Q t) (B v t)

def momentVector {u : ℝ} (r : Roots u) (v : ℝ) (i : Fin 15) : ℝ :=
  ∑ k, weights r k * signalCoords (atom r v k) i

end
end Tier1B.Fiber

namespace Tier1B.Fiber
open scoped ComplexConjugate
noncomputable section

/-- Frequency labels 0 through 4 encode the signed frequencies −2 through 2. -/
def mode (x : Signal) : Fin 5 → ℂ := ![conj x.z₂, conj x.z₁, (x.dc : ℂ), x.z₁, x.z₂]

def fourierWords : Fin 15 → List (Fin 5) :=
  ![[2],[2,2],[1,3],[0,4],[2,2,2],[1,2,3],[0,2,4],[0,3,3],
    [2,2,2,2],[1,2,2,3],[0,2,2,4],[1,1,3,3],[0,1,3,4],[0,0,4,4],[0,2,3,3]]

def wordEntry (x : Signal) (w : List (Fin 5)) : ℝ := ((w.map (mode x)).prod).re

theorem fourier_readout (x : Signal) (i : Fin 15) :
    signalCoords x i = wordEntry x (fourierWords i) := by
  fin_cases i <;>
    simp [signalCoords, coords, wordEntry, fourierWords, mode, Complex.normSq_apply, pow_two,
      Complex.mul_re, Complex.mul_im] <;> ring

private def words : ℕ → List (List (Fin 5))
  | 0 => [[]]
  | d+1 => (List.finRange 5).flatMap (fun j => (words d).map (j :: ·))

private theorem in_words (w : List (Fin 5)) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons j w ih => simp [words, ih]

def canonical (w : List (Fin 5)) : List (Fin 5) :=
  min (w.insertionSort (· ≤ ·)) ((w.map Fin.rev).insertionSort (· ≤ ·))

private def weightSum (w : List (Fin 5)) : ℤ := (w.map (fun j => (j.val : ℤ) - 2)).sum

private theorem word_table :
    ([1,2,3,4].flatMap words).all (fun w =>
      weightSum w != 0 || (List.ofFn fourierWords).contains (canonical w)) = true := by
  decide +kernel

/-- Every weight-zero monomial of positive degree at most four occurs up to
permutation of factors and simultaneous conjugation. -/
theorem fourier_complete (w : List (Fin 5)) (hd : 1 ≤ w.length) (hd' : w.length ≤ 4)
    (hz : (w.map (fun j => (j.val : ℤ)-2)).sum = 0) :
    ∃ i, fourierWords i = canonical w := by
  have hm : w.length ∈ ([1,2,3,4] : List ℕ) := by simp; omega
  have hk := List.all_eq_true.mp word_table w (List.mem_flatMap.mpr ⟨_, hm, in_words w⟩)
  apply List.mem_ofFn.mp
  apply List.contains_iff_mem.mp
  simpa only [show weightSum w = 0 from hz, bne_self_eq_false, Bool.false_or] using hk

end
end Tier1B.Fiber

namespace Tier1B.Fiber

open scoped ComplexConjugate

private theorem mode_reversed (x : Signal) (j : Fin 5) :
    mode x j.rev = conj (mode x j) := by
  fin_cases j <;> simp [mode, Fin.rev, Matrix.cons_val]

private theorem wordEntry_conjugate (x : Signal) (w : List (Fin 5)) :
    wordEntry x (w.map Fin.rev) = wordEntry x w := by
  have h : ((w.map Fin.rev).map (mode x)).prod = conj ((w.map (mode x)).prod) := by
    simp only [map_list_prod, List.map_map, Function.comp_def, mode_reversed]
  exact (congrArg Complex.re h).trans (Complex.conj_re _)

private theorem wordEntry_sorted (x : Signal) (w : List (Fin 5)) :
    wordEntry x (w.insertionSort (· ≤ ·)) = wordEntry x w :=
  congrArg Complex.re (List.Perm.map (mode x) (List.perm_insertionSort _ w)).prod_eq

theorem wordEntry_canonical (x : Signal) (w : List (Fin 5)) :
    wordEntry x w = wordEntry x (canonical w) := by
  unfold canonical
  rcases le_total (w.insertionSort (· ≤ ·)) ((w.map Fin.rev).insertionSort (· ≤ ·)) with h | h
  · rw [min_eq_left h, wordEntry_sorted]
  · rw [min_eq_right h, wordEntry_sorted, wordEntry_conjugate]

/-- A single coordinate index works for all signals, for each ordered invariant frequency word. -/
theorem all_ordered_readouts (w : List (Fin 5)) (hd : 1 ≤ w.length) (hd' : w.length ≤ 4)
    (hz : (w.map (fun j => (j.val : ℤ)-2)).sum = 0) :
    ∃ i : Fin 15, ∀ x : Signal, wordEntry x w = signalCoords x i := by
  obtain ⟨i,hi⟩ := fourier_complete w hd hd' hz
  exact ⟨i, fun x => by rw [fourier_readout, hi, ← wordEntry_canonical]⟩

end Tier1B.Fiber

namespace Tier1B.Fiber

/-- The graph of the componentwise invariant phase readout over the unordered centered support. -/
def phaseSupport {u : ℝ} (r : Roots u) (v : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ k : Fin 3, p = (node r k, B v (node r k))}

/-- The negative sum is the quadratic coefficient of the monic support cubic. -/
theorem support_coefficient_readback {u : ℝ} (r : Roots u) :
    -(r.a+r.b+r.c) = u := by
  linarith [(support_coefficients r).1]

/-- A quadratic interpolant is uniquely determined at the three support nodes.
Its quadratic coefficient plus 8865 recovers the phase parameter. -/
theorem phase_coefficient_readback {u v : ℝ} (r : Roots u) {A D E : ℝ}
    (h : ∀ k, A*(node r k)^2 + D*node r k + E = B v (node r k)) :
    A + 8865 = v := by
  obtain ⟨hab,hbc⟩ := roots_lt r
  have h' (k : Fin 3) :
      (A+8865-v)*(node r k)^2 + (D-4+v/5)*node r k + (E-9261+3*v/5) = 0 := by
    have h₁ := h k
    unfold B q₂ at h₁
    linear_combination h₁
  have h₀ := quadratic_unique hab hbc (h' 0) (h' 1) (h' 2)
  linarith [h₀.1]

private theorem root_at_node {u : ℝ} (r : Roots u) (k : Fin 3) : F u (node r k) = 0 := by
  fin_cases k
  · exact r.fa
  · exact r.fb
  · exact r.fc

/-- Equality of the unordered graph of the observed component invariants forces
equality of both parameters, even when the components have been permuted. -/
theorem faithful_parameters {u u' v v' : ℝ} (r : Roots u) (r' : Roots u')
    (he : phaseSupport r v = phaseSupport r' v') : u = u' ∧ v = v' := by
  have hm : (r.b, B v r.b) ∈ phaseSupport r v := ⟨1,rfl⟩
  rw [he] at hm
  obtain ⟨k,hk⟩ := hm
  have ht : r.b = node r' k := congrArg Prod.fst hk
  have hB : B v r.b = B v' r.b := (congrArg Prod.snd hk).trans (congrArg (B v') ht.symm)
  have hF : F u' r.b = 0 := ht ▸ root_at_node r' k
  have hs : q₂ r.b < 0 := by
    unfold q₂
    nlinarith [mul_nonneg (sub_nonneg.mpr r.hb.1.le) (sub_nonneg.mpr r.hb.2.le), r.hb.1]
  have hu : (u-u')*q₂ r.b = 0 := by
    have h₁ := r.fb
    unfold F at hF h₁
    linear_combination h₁ - hF
  have hv : (v-v')*q₂ r.b = 0 := by
    unfold B at hB
    linear_combination hB
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right hs.ne),
    sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right hs.ne)⟩

end Tier1B.Fiber

namespace Tier1B.Fiber
open scoped ComplexConjugate
noncomputable section

def referenceRoots : Roots 0 where
  a := -1
  b := 0
  c := 1
  ha := by constructor <;> norm_num
  hb := by constructor <;> norm_num
  hc := by constructor <;> norm_num
  fa := by norm_num [F]
  fb := by norm_num [F]
  fc := by norm_num [F]

theorem atom_readouts {u v : ℝ} (r : Roots u) (hv : |v| ≤ 1) (k : Fin 3) :
    Complex.normSq (atom r v k).z₁ = P (node r k) ∧
    Complex.normSq (atom r v k).z₂ = Q (node r k) ∧
    (((atom r v k).z₁)^2 * conj (atom r v k).z₂).re = B v (node r k) := by
  obtain ⟨_, hp, _, hd⟩ := feasible_bounds r hv k
  simpa only [Complex.normSq_eq_norm_sq, atom] using
    (real_signal_lift (s := node r k + 513) (p := P (node r k)) (q := Q (node r k))
      (b := B v (node r k)) (by linarith) (by linarith))

theorem physical_moments {u v : ℝ} (r : Roots u) (hv : |v| ≤ 1) (i : Fin 15) :
    momentVector r v i = baseMoment i := by
  rw [← coeff_moments_constant r v]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨h₁,h₂,h₃⟩ := atom_readouts r hv k
  simp only [signalCoords,h₁,h₂,h₃]
  rfl

abbrev Rectangle := {p : ℝ × ℝ // |p.1| ≤ 1/1000 ∧ |p.2| ≤ 1}

def rootSelection (p : Rectangle) : Roots p.val.1 := (isolated_roots p.property.1).some

def mixture (p : Rectangle) : (Fin 3 → ℝ) × (Fin 3 → Signal) :=
  (weights (rootSelection p), atom (rootSelection p) p.val.2)

def invariantSupport (x : Fin 3 → Signal) : Set (ℝ × ℝ) :=
  Set.range (fun k => ((x k).dc - 513, (((x k).z₁)^2 * conj (x k).z₂).re))

theorem invariantSupport_mixture (p : Rectangle) :
    invariantSupport (mixture p).2 = phaseSupport (rootSelection p) p.val.2 := by
  let r := rootSelection p
  have he (k : Fin 3) : ((mixture p).2 k).dc - 513 = node r k := by
    change node r k + 513 - 513 = node r k
    ring
  ext t
  change (∃ k, (_, _) = t) ↔ ∃ k, t = (_, _)
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k, Prod.ext (he k) (atom_readouts r p.property.2 k).2.2⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k, Prod.ext (he k) (atom_readouts r p.property.2 k).2.2⟩

/-- The parameter pair survives even after forgetting component labels and recording
only DC and the reflection-invariant component bispectrum. -/
theorem physical_parameters_faithful : Function.Injective (fun p : Rectangle =>
    invariantSupport (mixture p).2) := by
  intro p q h
  change invariantSupport (mixture p).2 = invariantSupport (mixture q).2 at h
  rw [invariantSupport_mixture, invariantSupport_mixture] at h
  obtain ⟨hu,hv⟩ := faithful_parameters _ _ h
  exact Subtype.ext (Prod.ext hu hv)

/-- The whole closed rectangle maps into the fiber through the physical reference mixture. -/
theorem real_two_parameter_fiber (p : Rectangle) :
    (∀ k, 3/20 < (mixture p).1 k) ∧ (∑ k, (mixture p).1 k) = 1 ∧
    (∀ i, (∑ k, (mixture p).1 k * signalCoords ((mixture p).2 k) i) =
      momentVector referenceRoots 0 i) := by
  refine ⟨fun k => (feasible_bounds (rootSelection p) p.property.2 k).1, weights_sum _, ?_⟩
  intro i
  exact (physical_moments _ p.property.2 i).trans (physical_moments _ (by norm_num) i).symm

theorem ordered_moment_constant (p : Rectangle) (w : List (Fin 5))
    (h₁ : 1 ≤ w.length) (h₄ : w.length ≤ 4) (hz : (w.map (fun j => (j.val : ℤ)-2)).sum = 0) :
    (∑ k, (mixture p).1 k * wordEntry ((mixture p).2 k) w) =
      ∑ k, weights referenceRoots k * wordEntry (atom referenceRoots 0 k) w := by
  obtain ⟨i,hi⟩ := all_ordered_readouts w h₁ h₄ hz
  simp only [hi]
  exact (real_two_parameter_fiber p).2.2 i

open MeasureTheory
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

/-- Signed integer frequency corresponding to `Fin 5` index `0..4`. -/
def signedIdx (j : Fin 5) : ℤ := (j.val : ℤ) - 2

/-- Full Fourier spectrum of a two-harmonic `Signal` on `ℤ`. -/
def signalSpectrum (x : Signal) : ℤ → ℂ
  | -2 => conj x.z₂
  | -1 => conj x.z₁
  | 0 => (x.dc : ℂ)
  | 1 => x.z₁
  | 2 => x.z₂
  | _ => 0

private theorem signalSpectrum_signedIdx (x : Signal) (j : Fin 5) :
    signalSpectrum x (signedIdx j) = mode x j := by
  fin_cases j <;> (unfold signedIdx; norm_num [signalSpectrum, mode])

/-- Continuous `O(2)` Haar expectation of any ordered frequency word on a two-harmonic signal. -/
theorem o2_haar_word_eq (x : Signal) (w : List (Fin 5)) :
    (∫ z : Circle, Tier1B.Band.spectralWord
        (Tier1B.Band.rotatedSpectrum (z : ℂ) (signalSpectrum x))
        (w.map signedIdx) ∂Tier1B.Band.circleHaar).re =
      if (w.map signedIdx).sum = 0 then wordEntry x w else 0 := by
  rw [Tier1B.Band.circle_mean]
  split
  next _ =>
    unfold Tier1B.Band.spectralWord wordEntry
    simp only [List.map_map, Function.comp_def, signalSpectrum_signedIdx]
  next _ =>
    exact Complex.zero_re

/-- On the closed rectangle, continuous `O(2)` Haar mixture moments are constant for every
ordered frequency word of degree one through four, including nonzero-sum words. -/
theorem o2_haar_moment_constant (p : Rectangle) (w : List (Fin 5))
    (h₁ : 1 ≤ w.length) (h₄ : w.length ≤ 4) :
    (∑ k, (mixture p).1 k *
      (∫ z : Circle, Tier1B.Band.spectralWord
        (Tier1B.Band.rotatedSpectrum (z : ℂ) (signalSpectrum ((mixture p).2 k)))
        (w.map signedIdx) ∂Tier1B.Band.circleHaar).re) =
      ∑ k, weights referenceRoots k *
        (∫ z : Circle, Tier1B.Band.spectralWord
          (Tier1B.Band.rotatedSpectrum (z : ℂ) (signalSpectrum (atom referenceRoots 0 k)))
          (w.map signedIdx) ∂Tier1B.Band.circleHaar).re := by
  simp_rw [o2_haar_word_eq]
  by_cases hz : (w.map signedIdx).sum = 0
  · simp only [if_pos hz]
    exact ordered_moment_constant p w h₁ h₄ hz
  · simp only [if_neg hz, mul_zero, Finset.sum_const_zero]

end
end Tier1B.Fiber

namespace Tier1B.Fiber

private theorem factor_displacement {x y z δ : ℝ} (h : |x*y*z| ≤ δ)
    (hy : (1:ℝ)/2 ≤ |y|) (hz : (1:ℝ)/2 ≤ |z|) : |x| ≤ 4*δ := by
  rw [abs_mul, abs_mul] at h
  have h' : |x| * (1/2) * (1/2) ≤ |x| * |y| * |z| := by gcongr
  linarith

/-- A uniform Lipschitz bound for each isolated root, including both parameter endpoints. -/
theorem node_displacement {u u' : ℝ} (r : Roots u) (r' : Roots u') (k : Fin 3) :
    |node r k - node r' k| ≤ 4 * |u-u'| := by
  have estimate (t : ℝ) (ht : F u t = 0) (hl : -(101/100) ≤ t) (hh : t ≤ 101/100) :
      |(t-r'.a)*(t-r'.b)*(t-r'.c)| ≤ |u-u'| := by
    have h := phase_term_bounds hl hh (v := 1) (by norm_num)
    have hq : |q₂ t| ≤ 1 := abs_le.mpr (by simpa using h)
    rw [← support_factorization]
    have H : F u' t = (u'-u)*q₂ t := by unfold F at ht ⊢; linear_combination ht
    rw [H, abs_mul, abs_sub_comm u' u]
    simpa using mul_le_mul_of_nonneg_left hq (abs_nonneg (u-u'))
  fin_cases k
  · change |r.a-r'.a| ≤ _
    apply factor_displacement (estimate r.a r.fa (by linarith [r.ha.1]) (by linarith [r.ha.2]))
    · linarith only [r.ha.2, r'.hb.1, neg_le_abs (r.a-r'.b)]
    · linarith only [r.ha.2, r'.hc.1, neg_le_abs (r.a-r'.c)]
  · change |r.b-r'.b| ≤ _
    have hh := estimate r.b r.fb (by linarith [r.hb.1]) (by linarith [r.hb.2])
    rw [mul_comm (r.b-r'.a) (r.b-r'.b)] at hh
    apply factor_displacement hh
    · linarith only [r.hb.1, r'.ha.2, le_abs_self (r.b-r'.a)]
    · linarith only [r.hb.2, r'.hc.1, neg_le_abs (r.b-r'.c)]
  · change |r.c-r'.c| ≤ _
    have hh := estimate r.c r.fc (by linarith [r.hc.1]) (by linarith [r.hc.2])
    rw [mul_comm _ (r.c-r'.c), ← mul_assoc] at hh
    apply factor_displacement hh
    · linarith only [r.hc.1, r'.ha.2, le_abs_self (r.c-r'.a)]
    · linarith only [r.hc.1, r'.hb.2, le_abs_self (r.c-r'.b)]

abbrev SupportInterval := {u : ℝ // |u| ≤ 1/1000}
abbrev PhaseInterval := {v : ℝ // |v| ≤ 1}

/-- Each selection of ordered roots gives the same Lipschitz coordinate functions. -/
theorem continuous_node (r : (u : SupportInterval) → Roots u.1) (k : Fin 3) :
    Continuous (fun u => node (r u) k) := by
  apply LipschitzWith.continuous (K := 4)
  apply LipschitzWith.of_dist_le_mul
  intro u u'
  simpa only [Real.dist_eq, Subtype.dist_eq, NNReal.coe_ofNat] using
    node_displacement (r u) (r u') k


private theorem continuous_weights (r : (u : SupportInterval) → Roots u.1) (k : Fin 3) :
    Continuous (fun u => weights (r u) k) := by
  have ha : Continuous (fun u => (r u).a) := continuous_node r 0
  have hb : Continuous (fun u => (r u).b) := continuous_node r 1
  have hc : Continuous (fun u => (r u).c) := continuous_node r 2
  fin_cases k <;> dsimp only [weights, Matrix.cons_val, lagWeight] <;>
    apply Continuous.div <;> first | fun_prop | skip
  all_goals
    intro u
    obtain ⟨hab,hbc⟩ := roots_lt (r u)
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> linarith

/-- Weights, DC and both complex Fourier coefficients vary continuously on the closed rectangle. -/
theorem continuous_physical_parameters (r : (u : SupportInterval) → Roots u.1) (k : Fin 3) :
    Continuous (fun p : SupportInterval × PhaseInterval =>
      (weights (r p.1) k, (atom (r p.1) p.2.1 k).dc,
        (atom (r p.1) p.2.1 k).z₁, (atom (r p.1) p.2.1 k).z₂)) := by
  let t (p : SupportInterval × PhaseInterval) := node (r p.1) k
  have ht : Continuous t := (continuous_node r k).comp continuous_fst
  have hv : Continuous (fun p : SupportInterval × PhaseInterval => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hp : Continuous (fun p => P (t p)) := by unfold P; fun_prop
  have hq : Continuous (fun p => Q (t p)) := by unfold Q; fun_prop
  have hb : Continuous (fun p : SupportInterval × PhaseInterval => B p.2.1 (t p)) := by
    unfold B q₂
    fun_prop
  have h₀ (p : SupportInterval × PhaseInterval) : P (t p) ≠ 0 := by
    have hh := (feasible_bounds (r p.1) p.2.2 k).2.1
    change 192 < P (t p) at hh
    linarith
  apply ((continuous_weights r k).comp continuous_fst).prodMk
  dsimp only [atom, liftSignal]
  change Continuous (fun p : SupportInterval × PhaseInterval =>
    (t p + 513, (Real.sqrt (P (t p)) : ℂ), Complex.mk (B p.2.1 (t p)/P (t p))
      (Real.sqrt (P (t p)^2*Q (t p)-B p.2.1 (t p)^2)/P (t p))))
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop (disch := exact h₀)

end Tier1B.Fiber
