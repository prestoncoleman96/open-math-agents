import FormalConjectures.GreensOpenProblems.«85»

open Filter MeasureTheory MeasureTheory.Measure Set Topology

private lemma int_unit {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)

private lemma int_psi {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {y₁ : ℝ} (hy₁ : y₁ ∈ Icc (0 : ℝ) 1) :
    ∫ y₂ in Icc (0 : ℝ) 1, (δ / max δ |y₁ - y₂|) ≤ 2 * δ * (1 + Real.log (1 / δ)) := by
  let ψ (t : ℝ) := δ / max δ |t|
  have hc : Continuous ψ := by have : ∀ t : ℝ, max δ |t| ≠ 0 := fun _ => (hδ0.trans_le (le_max_left ..)).ne'; fun_prop (disch := assumption)
  have h1 : ∫ y₂ in Icc (0 : ℝ) 1, ψ (y₁ - y₂) = ∫ t in Ioc (y₁ - 1) y₁, ψ t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left ψ y₁, sub_zero, intervalIntegral.integral_of_le (by linarith)]
  have h2 : ∫ t in Ioc (y₁ - 1) y₁, ψ t ≤ ∫ t in Ioc (-1 : ℝ) 1, ψ t :=
    setIntegral_mono_set (hc.integrableOn_Ioc (μ := volume)) (Eventually.of_forall fun _ => div_nonneg hδ0.le (hδ0.le.trans (le_max_left ..)))
      (Eventually.of_forall fun t ht => ⟨by linarith [ht.1, hy₁.1], by linarith [ht.2, hy₁.2]⟩)
  have h3 : ∫ t in Ioc (-1 : ℝ) 1, ψ t = 2 * ∫ t in (0 : ℝ)..1, ψ t := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1)]
    have hn := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (f := ψ)
    simp only [neg_zero, show ∀ t, ψ (-t) = ψ t from fun _ => by simp [ψ]] at hn; linarith
  have h4 : ∫ t in (0 : ℝ)..1, ψ t = δ * (1 + Real.log (1 / δ)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 δ) (hc.intervalIntegrable δ 1)]
    have hl : ∫ t in (0 : ℝ)..δ, ψ t = δ := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => by
        rw [uIcc_of_le hδ0.le] at ht; have habs : |t| ≤ δ := (by rw [abs_of_nonneg ht.1]; exact ht.2); simp [ψ, max_eq_left habs, hδ0.ne']]; simp
    have hr : ∫ t in δ..1, ψ t = δ * Real.log (1 / δ) := by
      rw [intervalIntegral.integral_congr (g := fun t => δ * t⁻¹) fun t ht => by
        rw [uIcc_of_le hδ1.le] at ht; simp [ψ, abs_of_nonneg (hδ0.le.trans ht.1), max_eq_right ht.1, div_eq_mul_inv],
        intervalIntegral.integral_const_mul, integral_inv_of_pos hδ0 zero_lt_one]
    linarith
  linarith

theorem OMA.solution : type_of% @Green85.green_85_loose := by
  refine ⟨1 / 20, by norm_num, eventually_of_mem (Ioo_mem_nhdsGT (Real.exp_pos (-10))) fun α hα A hAo hAs _ hαe => ?_⟩
  by_contra hno; push Not at hno
  have hαp : 0 < α := hα.1
  have hα1 : α < 1 := hα.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  set L := Real.log (1 / α); set M := (1 / 20) * α ^ 2 * L⁻¹; set δ := 2 * M
  have hL : 10 < L := by
    have hinv : Real.exp 10 < 1 / α := (lt_div_iff₀ hαp).mpr <| by
      have := mul_lt_mul_of_pos_left hα.2 (Real.exp_pos 10)
      have he : Real.exp 10 * Real.exp (-10) = 1 := by rw [← Real.exp_add]; norm_num
      linarith
    simpa [L] using Real.log_lt_log (Real.exp_pos 10) hinv
  have hLp : 0 < L := by linarith
  have hMp : 0 < M := by positivity
  have hδp : 0 < δ := by positivity
  have hδe : δ = α ^ 2 / (10 * L) := by dsimp [δ, M]; ring
  have hδ1 : δ < 1 := by rw [hδe, div_lt_one (by positivity)]; nlinarith
  let I : Set ℝ := Icc 0 1; let μ : Measure ℝ := volume.restrict I
  have : IsProbabilityMeasure μ := ⟨by simp [μ, I, Real.volume_Icc]⟩
  let χ : ℝ × ℝ → ℝ := A.indicator 1
  have hχm : Measurable χ := measurable_const.indicator hAo.measurableSet
  have hχ0 (p) : 0 ≤ χ p := indicator_nonneg (fun _ _ => zero_le_one) p
  have hχ1 (p) : χ p ≤ 1 := by by_cases hp : p ∈ A <;> simp [χ, hp]
  have hχi : Integrable χ (μ.prod μ) := int_unit hχm hχ0 hχ1
  have hαi : ∫ p, χ p ∂(μ.prod μ) = α := by
    dsimp [χ]; rw [integral_indicator_one hAo.measurableSet, measureReal_def, Measure.prod_restrict, Measure.restrict_apply hAo.measurableSet, inter_eq_left.mpr hAs]; exact hαe.symm
  let f (x : ℝ) := ∫ y, χ (x, y) ∂μ
  have hfm : Measurable f := hχm.stronglyMeasurable.integral_prod_right'.measurable
  have hf0 (x) : 0 ≤ f x := integral_nonneg fun y => hχ0 (x, y)
  have hf1 (x) : f x ≤ 1 := (integral_mono (int_unit (hχm.comp (measurable_const.prodMk measurable_id)) (fun _ => hχ0 _) (fun _ => hχ1 _)) (integrable_const 1) fun _ => hχ1 _).trans (by simp)
  have hjen : α ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
    rw [← hαi, integral_prod χ hχi]
    exact (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici (Eventually.of_forall hf0)
      (int_unit hfm hf0 hf1) (int_unit (hfm.pow_const 2) (fun x => sq_nonneg _) (fun x => pow_le_one₀ (hf0 x) (hf1 x)))
  let Φ (x : ℝ) (p : ℝ × ℝ) := χ (x, p.1) * χ (x, p.2)
  have hΦi : Integrable (Function.uncurry Φ) (μ.prod (μ.prod μ)) :=
    int_unit ((hχm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul (hχm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
      (fun _ => mul_nonneg (hχ0 _) (hχ0 _)) (fun _ => mul_le_one₀ (hχ1 _) (hχ0 _) (hχ1 _))
  let g (p : ℝ × ℝ) := ∫ x, Φ x p ∂μ
  have hsq : ∫ x, (f x) ^ 2 ∂μ = ∫ p, g p ∂(μ.prod μ) :=
    (integral_congr_ae (Eventually.of_forall fun x => by dsimp [f, Φ]; rw [sq, ← integral_prod_mul])).trans (integral_integral_swap hΦi)
  let ψ2 (p : ℝ × ℝ) := δ / max δ |p.1 - p.2|
  have hψc : Continuous ψ2 := by have : ∀ p : ℝ × ℝ, max δ |p.1 - p.2| ≠ 0 := fun _ => (hδp.trans_le (le_max_left ..)).ne'; fun_prop (disch := assumption)
  have hψi : Integrable ψ2 (μ.prod μ) := int_unit hψc.measurable (fun _ => div_nonneg hδp.le (hδp.le.trans (le_max_left ..))) (fun _ => (div_le_one (hδp.trans_le (le_max_left ..))).mpr (le_max_left ..))
  have hslice (p : ℝ × ℝ) : g p ≤ ψ2 p := by
    let S : Set ℝ := {x | (x, p.1) ∈ A ∧ (x, p.2) ∈ A}
    have hSo : IsOpen S := (hAo.preimage (continuous_id.prodMk continuous_const)).inter (hAo.preimage (continuous_id.prodMk continuous_const))
    have hSs : S ⊆ I := fun x hx => (hAs hx.1).1
    have hge : g p = (volume S).toReal := by
      dsimp [g]; simp_rw [show ∀ x, Φ x p = S.indicator (1 : ℝ → ℝ) x from fun x => by by_cases h1 : (x, p.1) ∈ A <;> by_cases h2 : (x, p.2) ∈ A <;> simp [Φ, χ, S, h1, h2]]
      rw [integral_indicator_one hSo.measurableSet, measureReal_def, Measure.restrict_apply hSo.measurableSet, inter_eq_left.mpr hSs]
    rw [hge]; dsimp only [ψ2]
    by_cases hd : |p.1 - p.2| ≤ δ
    · rw [max_eq_left hd, div_self hδp.ne']
      simpa [I, Real.volume_Icc] using ENNReal.toReal_mono (show volume I ≠ ⊤ by simp [I, Real.volume_Icc]) (measure_mono hSs)
    · have hd' : δ < |p.1 - p.2| := lt_of_not_ge hd; rw [max_eq_right hd'.le]
      have hyp : 0 < |p.1 - p.2| := hδp.trans hd'
      rcases S.eq_empty_or_nonempty with hSe | ⟨x₀, hx₀⟩
      · simp [hSe]; positivity
      · let r := M / |p.1 - p.2|
        have hsub : S ⊆ Icc (x₀ - r) (x₀ + r) := fun x hx => by
          have hr : {(x, p.1), (x₀, p.1), (x₀, p.2), (x, p.2)} ⊆ A := fun q hq => by
            rcases hq with rfl | rfl | rfl | rfl; exacts [hx.1, hx₀.1, hx₀.2, hx.2]
          have hxr : |x - x₀| < r := (lt_div_iff₀ hyp).mpr (hno x x₀ p.1 p.2 hr)
          rw [abs_lt] at hxr; exact ⟨by linarith, by linarith⟩
        have ht := ENNReal.toReal_mono (show volume (Icc (x₀ - r) (x₀ + r)) ≠ ⊤ by simp [Real.volume_Icc]) (measure_mono hsub)
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (by have : 0 < r := (by positivity); linarith)] at ht
        calc (volume S).toReal ≤ (x₀ + r) - (x₀ - r) := ht
          _ = δ / |p.1 - p.2| := by dsimp [δ, r]; ring
  have hup : ∫ p, g p ∂(μ.prod μ) ≤ 2 * δ * (1 + Real.log (1 / δ)) :=
    (integral_mono hΦi.integral_prod_right hψi hslice).trans <| (integral_prod ψ2 hψi).le.trans <|
      (integral_mono_ae hψi.integral_prod_left (integrable_const _) (by filter_upwards [ae_restrict_mem measurableSet_Icc] with y₁ hy₁; exact int_psi hδp hδ1 hy₁)).trans (by simp)
  have hlog : 1 + Real.log (1 / δ) < 5 * L := by
    have h1 : 1 / δ = 10 * L * (1 / α) ^ 2 := by rw [hδe]; field_simp
    have h2 : Real.log (1 / δ) = Real.log 10 + Real.log L + 2 * L := by
      rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hLp.ne', Real.log_pow]; push_cast; ring
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10), Real.log_le_sub_one_of_pos hLp]
  have hst : 2 * δ * (1 + Real.log (1 / δ)) < α ^ 2 := by
    have h1 := mul_lt_mul_of_pos_left hlog (by positivity : 0 < 2 * δ)
    have h2 : 2 * δ * (5 * L) = α ^ 2 := by rw [hδe]; field_simp; ring
    linarith
  linarith
