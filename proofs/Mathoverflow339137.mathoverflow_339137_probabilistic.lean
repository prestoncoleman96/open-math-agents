import FormalConjectures.Mathoverflow.«339137»

open scoped Polynomial ENNReal
open Polynomial Mathoverflow339137 Green28

namespace MO339

private lemma unif_app {s : Finset ℤ} (hs : s.Nonempty) (a : ℤ) :
    PMF.uniformOfFinset s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by classical convert PMF.uniformOfFinset_apply hs a

private lemma z01_iff (P : ℝ[X]) : IsZeroOne P ↔ ∀ n, P.coeff n ≠ 0 → P.coeff n = 1 :=
  ⟨fun h n hn => by simpa using h (Polynomial.coeff_mem_coeffs hn),
   fun h c hc => by obtain ⟨n, hn, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc; simpa using h n (Polynomial.mem_support_iff.mp hn)⟩

private lemma nn_iff (P : ℝ[X]) : (∀ c ∈ P.coeffs, 0 ≤ c) ↔ ∀ n, 0 ≤ P.coeff n :=
  ⟨fun h n => if hn : P.coeff n = 0 then by simp [hn] else h _ (Polynomial.coeff_mem_coeffs hn),
   fun h c hc => by obtain ⟨n, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc; exact h n⟩

private lemma unif_eq {U : PMF ℤ} (h : IsUniformOnSupport U) {z w : ℤ} (hz : U z ≠ 0) (hw : U w ≠ 0) : U z = U w := by
  classical obtain ⟨s, hs, rfl⟩ := h; rw [unif_app] at hz hw ⊢; rw [unif_app]; split_ifs at hz hw ⊢ <;> simp_all

private lemma unif_of_const {U : PMF ℤ} (hfin : U.support.Finite) (κ : ℝ≥0∞) (h : ∀ z, U z ≠ 0 → U z = κ) : IsUniformOnSupport U := by
  classical
  set S := hfin.toFinset with hS
  have hmem (z : ℤ) : z ∈ S ↔ U z ≠ 0 := by simp [hS]
  have hsum : (S.card : ℝ≥0∞) * κ = 1 := by
    rw [← U.tsum_coe, tsum_eq_sum (s := S) fun z hz => by_contra fun h' => hz ((hmem z).2 h'), Finset.sum_congr rfl fun z hz => h z ((hmem z).1 hz)]; simp
  have hκ : κ = (S.card : ℝ≥0∞)⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hsum)
  refine ⟨S, let ⟨x, hx⟩ := U.support_nonempty; ⟨x, by simpa [hS] using hx⟩, PMF.ext fun z => ?_⟩
  rw [unif_app]; split_ifs with hz
  · rw [h z ((hmem z).1 hz), hκ]
  · exact by_contra fun h' => hz ((hmem z).2 h')

private lemma isum_app (X Y : PMF ℤ) (z : ℤ) : indepSum X Y z = ∑' x, X x * Y (z - x) := by
  simp only [indepSum]; show (X.bind fun x => Y.bind fun y => PMF.pure (x + y)) z = _
  rw [PMF.bind_apply]; refine tsum_congr fun x => ?_
  rw [PMF.bind_apply, tsum_eq_single (z - x)]; · simp
  · intro y hy; rw [PMF.pure_apply, if_neg (by omega), mul_zero]

private lemma isum_nat (X Y : PMF ℤ) (a b : ℤ) (hX : ∀ x < a, X x = 0) (hY : ∀ y < b, Y y = 0) (n : ℕ) :
    indepSum X Y (a + b + n) = ∑ i ∈ Finset.range (n + 1), X (a + i) * Y (b + ((n - i : ℕ) : ℤ)) := by
  rw [isum_app, tsum_eq_sum (s := (Finset.range (n + 1)).image fun i : ℕ => a + (i : ℤ))]
  · rw [Finset.sum_image fun _ _ _ _ h => by simpa using h]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); congr 2; push_cast [this]; ring
  · intro x hx; simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hx
    by_cases hxa : x < a; · simp [hX x hxa]
    · have : a + n < x := by_contra fun h' => hx (x - a).toNat (by omega) (by omega)
      simp [hY (a + b + n - x) (by omega)]

private lemma shift_poly (X : PMF ℤ) (hfin : X.support.Finite) :
    ∃ a : ℤ, ∃ p : ℝ[X], (∀ x < a, X x = 0) ∧ (∀ n : ℕ, p.coeff n = (X (a + n)).toReal) ∧ p ≠ 0 := by
  obtain ⟨a, ha⟩ := hfin.bddBelow; obtain ⟨B, hB⟩ := hfin.bddAbove
  have hlo (x) (hx : x < a) : X x = 0 := by_contra fun h => by have := ha ((PMF.mem_support_iff X x).2 h); omega
  have hhi (x) (hx : B < x) : X x = 0 := by_contra fun h => by have := hB ((PMF.mem_support_iff X x).2 h); omega
  set N := (B - a + 1).toNat
  have hcf (n : ℕ) : (∑ i ∈ Finset.range N, C (X (a + i)).toReal * Polynomial.X ^ i).coeff n = (X (a + n)).toReal := by
    rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h; · rfl
    · rw [hhi _ (by omega)]; rfl
  refine ⟨a, _, hlo, hcf, fun hp => ?_⟩
  obtain ⟨x, hx⟩ := X.support_nonempty; have hxa : a ≤ x := ha hx
  have hc := hcf (x - a).toNat; rw [hp, Polynomial.coeff_zero, show a + ((x - a).toNat : ℤ) = x by omega] at hc
  rcases (ENNReal.toReal_eq_zero_iff _).1 hc.symm with h | h
  · exact (PMF.mem_support_iff X x).1 hx h
  · exact PMF.apply_ne_top X x h

private lemma eval1_pos (P : ℝ[X]) (hm : P.Monic) (hnn : ∀ n, 0 ≤ P.coeff n) : 0 < P.eval 1 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]; simp only [one_pow, mul_one]
  exact (show (0 : ℝ) < P.coeff P.natDegree by rw [hm.coeff_natDegree]; exact one_pos).trans_le
    (Finset.single_le_sum (fun i _ => hnn i) (Polynomial.mem_support_iff.mpr (by rw [hm.coeff_natDegree]; exact one_ne_zero)))

private lemma pmf_poly (P : ℝ[X]) (hm : P.Monic) (hnn : ∀ n, 0 ≤ P.coeff n) :
    ∃ X : PMF ℤ, X.support.Finite ∧ ∀ z, X z = if 0 ≤ z then ENNReal.ofReal (P.coeff z.toNat / P.eval 1) else 0 := by
  classical
  have he := eval1_pos P hm hnn
  set f : ℤ → ℝ≥0∞ := fun z => if 0 ≤ z then ENNReal.ofReal (P.coeff z.toNat / P.eval 1) else 0
  set s : Finset ℤ := P.support.image (fun k : ℕ => (k : ℤ))
  have h0 (z) (hz : z ∉ s) : f z = 0 := by
    simp only [f]; split_ifs with h
    · rw [Polynomial.notMem_support_iff.1 fun hk => hz (Finset.mem_image.2 ⟨_, hk, by omega⟩)]; simp
    · rfl
  have h1 : ∑ z ∈ s, f z = 1 := by
    rw [Finset.sum_image fun _ _ _ _ h => by simpa using h]; simp only [f, Nat.cast_nonneg, if_true, Int.toNat_natCast]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (hnn i) he.le, ← Finset.sum_div,
      show ∑ x ∈ P.support, P.coeff x = P.eval 1 by rw [Polynomial.eval_eq_sum, Polynomial.sum_def]; simp, div_self he.ne', ENNReal.ofReal_one]
  exact ⟨PMF.ofFinset f s h1 h0, s.finite_toSet.subset fun z hz => by_contra fun h => (PMF.mem_support_iff _ z).1 hz (h0 z h), fun _ => rfl⟩

end MO339

open Polynomial Mathoverflow339137 Green28 MO339 in
theorem OMA.solution : type_of% @Mathoverflow339137.mathoverflow_339137_probabilistic := by
  refine ⟨fun hMO X Y ⟨hX, hY, hU⟩ => ?_, fun hG P Q R hPm hQm hPnn hQnn hR hR01 => ?_⟩
  · obtain ⟨a, p, hpa, hpc, hp0⟩ := shift_poly X hX; obtain ⟨b, q, hqb, hqc, hq0⟩ := shift_poly Y hY
    have hpnn (n) : 0 ≤ p.coeff n := by rw [hpc]; exact ENNReal.toReal_nonneg
    have hqnn (n) : 0 ≤ q.coeff n := by rw [hqc]; exact ENNReal.toReal_nonneg
    set α := p.leadingCoeff; set β := q.leadingCoeff
    have hα : 0 < α := lt_of_le_of_ne (hpnn _) (leadingCoeff_ne_zero.2 hp0).symm
    have hβ : 0 < β := lt_of_le_of_ne (hqnn _) (leadingCoeff_ne_zero.2 hq0).symm
    have hPm := Polynomial.monic_mul_leadingCoeff_inv hp0; have hQm := Polynomial.monic_mul_leadingCoeff_inv hq0
    have hpq (n : ℕ) : (p * q).coeff n = (indepSum X Y (a + b + n)).toReal := by
      rw [isum_nat X Y a b hpa hqb n, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
      exact Finset.sum_congr rfl fun _ _ => by rw [hpc, hqc, ENNReal.toReal_mul]
    have hR : (p * C α⁻¹) * (q * C β⁻¹) = (p * q) * C (α⁻¹ * β⁻¹) := by rw [C_mul]; ring
    have hRm := hPm.mul hQm
    have hR01 : IsZeroOne ((p * C α⁻¹) * (q * C β⁻¹)) := (z01_iff _).2 fun n hn => by
      have key (m) (hm : ((p * C α⁻¹) * (q * C β⁻¹)).coeff m ≠ 0) :
          ((p * C α⁻¹) * (q * C β⁻¹)).coeff m = (indepSum X Y (a + b + n)).toReal * (α⁻¹ * β⁻¹) := by
        rw [hR, Polynomial.coeff_mul_C, hpq] at hm ⊢
        have hn' : indepSum X Y (a + b + n) ≠ 0 := by rw [hR, Polynomial.coeff_mul_C, hpq] at hn; exact fun h => left_ne_zero_of_mul hn (by rw [h]; rfl)
        rw [unif_eq hU (fun h => left_ne_zero_of_mul hm (by rw [h]; rfl)) hn']
      have h1 := key _ (by rw [hRm.coeff_natDegree]; exact one_ne_zero); rw [hRm.coeff_natDegree] at h1; rw [key n hn, ← h1]
    obtain ⟨h1, h2⟩ := hMO _ _ _ hPm hQm ((nn_iff _).2 fun n => by rw [Polynomial.coeff_mul_C]; exact mul_nonneg (hpnn n) (inv_nonneg.2 hα.le))
      ((nn_iff _).2 fun n => by rw [Polynomial.coeff_mul_C]; exact mul_nonneg (hqnn n) (inv_nonneg.2 hβ.le)) rfl hR01
    have u01 (Z : PMF ℤ) (hf : Z.support.Finite) (c : ℤ) (r : ℝ[X]) (hlo : ∀ x < c, Z x = 0) (hr : ∀ n : ℕ, r.coeff n = (Z (c + n)).toReal) (γ : ℝ) (hγ : 0 < γ) (h01 : IsZeroOne (r * C γ⁻¹)) : IsUniformOnSupport Z :=
      unif_of_const hf (ENNReal.ofReal γ) fun z hz => by
        have hzc : c ≤ z := by_contra fun h => hz (hlo z (by omega))
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = c + n := ⟨(z - c).toNat, by omega⟩
        have hreal : (Z (c + n)).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hz, PMF.apply_ne_top _ _⟩
        have hc : (r * C γ⁻¹).coeff n = (Z (c + n)).toReal * γ⁻¹ := by rw [Polynomial.coeff_mul_C, hr]
        have h1 := (z01_iff _).1 h01 n (by rw [hc]; exact mul_ne_zero hreal (inv_ne_zero hγ.ne'))
        rw [hc] at h1; have : (Z (c + n)).toReal = γ := by field_simp at h1; linarith
        rw [← this, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    exact ⟨u01 X hX a p hpa hpc α hα h1, u01 Y hY b q hqb hqc β hβ h2⟩
  · rw [nn_iff] at hPnn hQnn; rw [z01_iff] at hR01
    obtain ⟨X, hXf, hX⟩ := pmf_poly P hPm hPnn; obtain ⟨Y, hYf, hY⟩ := pmf_poly Q hQm hQnn
    have heP := eval1_pos P hPm hPnn; have heQ := eval1_pos Q hQm hQnn
    have hXn (x) (hx : x < 0) : X x = 0 := by rw [hX, if_neg (by omega)]
    have hYn (y) (hy : y < 0) : Y y = 0 := by rw [hY, if_neg (by omega)]
    have hneg (z) (hz : z < 0) : indepSum X Y z = 0 := by
      rw [isum_app, ENNReal.tsum_eq_zero]; intro x; by_cases hx : x < 0; simp [hXn x hx]; simp [hYn (z - x) (by omega)]
    have hUn (n : ℕ) : indepSum X Y n = ENNReal.ofReal (R.coeff n / (P.eval 1 * Q.eval 1)) := by
      have := isum_nat X Y 0 0 hXn hYn n; simp only [zero_add] at this
      rw [this, hR, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div,
        ENNReal.ofReal_sum_of_nonneg fun _ _ => div_nonneg (mul_nonneg (hPnn _) (hQnn _)) (mul_pos heP heQ).le]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hX, hY, Nat.cast_nonneg, if_true, Int.toNat_natCast]
      rw [← ENNReal.ofReal_mul (div_nonneg (hPnn _) heP.le)]; congr 1; field_simp
    have hUfin : (indepSum X Y).support.Finite :=
      (R.support.image fun k : ℕ => (k : ℤ)).finite_toSet.subset fun z hz => by
        have hz' := (PMF.mem_support_iff _ z).1 hz
        have hz0 : 0 ≤ z := by_contra fun h => hz' (hneg z (by omega))
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n := ⟨z.toNat, by omega⟩; rw [hUn] at hz'
        exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨n, Polynomial.mem_support_iff.2 fun h => hz' (by simp [h]), rfl⟩)
    have hU : IsUniformOnSupport (indepSum X Y) :=
      unif_of_const hUfin (ENNReal.ofReal (1 / (P.eval 1 * Q.eval 1))) fun z hz => by
        have hz0 : 0 ≤ z := by_contra fun h => hz (hneg z (by omega))
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n := ⟨z.toNat, by omega⟩; rw [hUn] at hz ⊢
        rw [hR01 n fun h => hz (by simp [h])]
    obtain ⟨h1, h2⟩ := hG X Y ⟨hXf, hYf, hU⟩
    have z01_u (T : ℝ[X]) (hm : T.Monic) (hnn : ∀ n, 0 ≤ T.coeff n) (Z : PMF ℤ)
        (hZ : ∀ z, Z z = if 0 ≤ z then ENNReal.ofReal (T.coeff z.toNat / T.eval 1) else 0) (hu : IsUniformOnSupport Z) : IsZeroOne T :=
      (z01_iff T).2 fun n hn => by
        have he := eval1_pos T hm hnn
        have hZn : Z n = ENNReal.ofReal (T.coeff n / T.eval 1) := by simp [hZ]
        have hZd : Z T.natDegree = ENNReal.ofReal (1 / T.eval 1) := by simp [hZ, hm.coeff_natDegree]
        have hpos : 0 < T.coeff n := lt_of_le_of_ne (hnn n) (Ne.symm hn)
        have h := unif_eq hu (hZn ▸ (ENNReal.ofReal_pos.2 (div_pos hpos he)).ne') (hZd ▸ (ENNReal.ofReal_pos.2 (div_pos one_pos he)).ne')
        rw [hZn, hZd, ENNReal.ofReal_eq_ofReal_iff (div_nonneg (hnn n) he.le) (div_nonneg zero_le_one he.le)] at h
        field_simp at h; linarith
    exact ⟨z01_u P hPm hPnn X hX h1, z01_u Q hQm hQnn Y hY h2⟩
