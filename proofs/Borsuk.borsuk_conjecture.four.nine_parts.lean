import FormalConjectures.Wikipedia.BorsukConjecture

open Metric Bornology
open scoped EuclideanGeometry InnerProductSpace

namespace B4N

private lemma enclosing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (K : Set E) (hc : IsCompact K) (hK : K.Nontrivial) :
    ∃ c a : E, ∃ r : ℝ, a ∈ K ∧ dist a c = r ∧ (∀ x ∈ K, dist x c ≤ r) ∧ 0 < r ∧ 2 * r ^ 2 < (diam K) ^ 2 := by
  classical
  let D := diam K; have hd : 0 < D := diam_pos hK hc.isBounded
  let R (c : E) : ℝ := sSup ((dist · c) '' K)
  have hex (c : E) : ∃ x ∈ K, dist x c = R c := by
    obtain ⟨x, hx, hm⟩ := hc.exists_isMaxOn hK.nonempty (continuous_id.dist continuous_const).continuousOn
    exact ⟨x, hx, le_antisymm (le_csSup ⟨dist x c, by rintro _ ⟨y, hy, rfl⟩; exact hm hy⟩ ⟨x, hx, rfl⟩)
      (csSup_le (hK.nonempty.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hm hy))⟩
  have hab (c x : E) (hx : x ∈ K) : dist x c ≤ R c :=
    le_csSup (hc.image (continuous_id.dist continuous_const)).bddAbove (Set.mem_image_of_mem _ hx)
  have hLip (c d : E) : R c ≤ R d + dist c d := by
    obtain ⟨x, hx, hxr⟩ := hex c; rw [← hxr]
    exact (dist_triangle x d c).trans (by rw [dist_comm d c]; gcongr; exact hab d x hx)
  have hR : Continuous R := (LipschitzWith.of_dist_le_mul (K := 1) fun c d => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]; exact ⟨by linarith [hLip d c, dist_comm d c], by linarith [hLip c d]⟩).continuous
  obtain ⟨a₀, ha₀⟩ := hK.nonempty
  obtain ⟨c, _, hmin⟩ := (isCompact_closedBall a₀ D).exists_isMinOn ⟨a₀, mem_closedBall_self hd.le⟩ hR.continuousOn
  have hmic (d : E) : R c ≤ R d := by
    by_cases H : d ∈ closedBall a₀ D; · exact hmin H
    obtain ⟨x, hx, hr⟩ := hex a₀
    have h0 : R a₀ ≤ D := hr ▸ dist_le_diam_of_mem hc.isBounded hx ha₀
    have h1 : D < dist a₀ d := by rw [dist_comm]; exact lt_of_not_ge H
    exact (hmin (mem_closedBall_self hd.le)).trans (h0.trans (h1.le.trans (hab d a₀ ha₀)))
  let r := R c; obtain ⟨a, ha, har⟩ := hex c
  have hr : 0 < r := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hK
    linarith [dist_pos.mpr hxy, dist_triangle x c y, hab c x hx, hab c y hy, dist_comm c y]
  refine ⟨c, a, r, ha, har, hab c, hr, ?_⟩
  change 2 * r ^ 2 < D ^ 2; by_contra! H
  let A : Set E := K ∩ {x | dist x c = r}
  have hA : IsCompact A := hc.inter_right (isClosed_eq (continuous_id.dist continuous_const) continuous_const)
  have hin (x y : E) (hx : x ∈ A) (hy : y ∈ A) : 0 ≤ ⟪x - c, y - c⟫_ℝ := by
    have hs : dist x y ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hc.isBounded hx.1 hy.1) 2
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right x y c, norm_sub_sq_real] at hs
    have hx' : ‖x - c‖ = r := by simpa [dist_eq_norm] using hx.2
    have hy' : ‖y - c‖ = r := by simpa [dist_eq_norm] using hy.2
    rw [hx', hy'] at hs; linarith only [hs, H]
  let U (y : A) : Set E := {x | 0 < ⟪x - c, y.1 - c⟫_ℝ}
  obtain ⟨T, hT⟩ := hA.elim_finite_subcover U (fun _ => isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const)) fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by change 0 < ⟪x - c, x - c⟫_ℝ; rw [real_inner_self_eq_norm_sq, show ‖x - c‖ = r by simpa [dist_eq_norm] using hx.2]; positivity⟩
  let v : E := ∑ y ∈ T, (y.1 - c); let g (x : E) : ℝ := ⟪x - c, v⟫_ℝ
  have hg : Continuous g := (continuous_id.sub continuous_const).inner continuous_const
  obtain ⟨z, hz, hzn⟩ := hA.exists_isMinOn ⟨a, ha, har⟩ hg.continuousOn
  let μ := g z / 2
  have hμ : 0 < μ := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hT hz); obtain ⟨hiT, hUi⟩ := Set.mem_iUnion.mp hi
    have : 0 < g z := by dsimp [g, v]; rw [inner_sum]; exact Finset.sum_pos' (fun y _ => hin z y.1 hz y.2) ⟨i, hiT, hUi⟩
    dsimp [μ]; linarith
  let L := K ∩ {x | g x ≤ μ}
  have hL : IsCompact L := hc.inter_right (isClosed_le hg continuous_const)
  have hless (x : E) (hx : x ∈ L) : dist x c < r := (hab c x hx.1).lt_of_ne fun he => by
    have hz' : g z ≤ g x := hzn ⟨hx.1, he⟩; have hm : g x ≤ μ := hx.2; dsimp [μ] at hm hμ; linarith only [hm, hμ, hz']
  obtain ⟨r', hr', hlow⟩ : ∃ r' < r, ∀ x ∈ L, dist x c ≤ r' := by
    by_cases hne : L.Nonempty
    · obtain ⟨w, hw, hm⟩ := hL.exists_isMaxOn hne (continuous_id.dist continuous_const).continuousOn; exact ⟨dist w c, hless w hw, fun _ hx => hm hx⟩
    · exact ⟨0, hr, fun x hx => (hne ⟨x, hx⟩).elim⟩
  let ε := min ((r - r') / (‖v‖ + 1)) (μ / (‖v‖ ^ 2 + 1)) / 2
  have hε : 0 < ε := div_pos (lt_min (by positivity) (by positivity)) (by norm_num)
  have hε1 : ε * (‖v‖ + 1) < r - r' := (lt_div_iff₀ (by positivity)).mp <| by have := min_le_left ((r - r') / (‖v‖ + 1)) (μ / (‖v‖ ^ 2 + 1)); dsimp [ε] at *; linarith
  have hε2 : ε * (‖v‖ ^ 2 + 1) < μ := (lt_div_iff₀ (by positivity)).mp <| by have := min_le_right ((r - r') / (‖v‖ + 1)) (μ / (‖v‖ ^ 2 + 1)); dsimp [ε] at *; linarith
  let d : E := c + ε • v
  obtain ⟨w, hw, hw'⟩ := hex d
  refine not_lt_of_ge (hmic d) (hw' ▸ ?_)
  by_cases hlo : g w ≤ μ
  · have hn : dist c d = ε * ‖v‖ := by rw [dist_comm, dist_eq_norm]; dsimp [d]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    linarith only [dist_triangle w c d, hlow w ⟨hw, hlo⟩, hn, hε1, hε]
  · have hx2 : dist w c ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg (hab c w hw) 2
    have hsq : dist w d ^ 2 = dist w c ^ 2 - 2 * ε * g w + ε ^ 2 * ‖v‖ ^ 2 := by
      simp only [dist_eq_norm, d, sub_add_eq_sub_sub, norm_sub_sq_real (w - c), inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      dsimp [g]; ring
    exact lt_of_pow_lt_pow_left₀ 2 hr.le (by nlinarith only [hsq, hx2, mul_lt_mul_of_pos_left (lt_of_not_ge hlo) hε, mul_lt_mul_of_pos_left hε2 hε, mul_pos hε hμ, sq_nonneg ε])

private lemma c_diam_lt {E : Type*} [MetricSpace E] {S K : Set E} (hc : IsCompact S) (hK : IsBounded K)
    (hnt : K.Nontrivial) (hsm : ∀ x ∈ S, ∀ y ∈ S, dist x y < diam K) : ediam S < ediam K := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · simpa using ediam_pos_iff.mpr hnt
  obtain ⟨p, hp, hm⟩ := (hc.prod hc).exists_isMaxOn (hn.prod hn) (continuous_fst.dist continuous_snd).continuousOn
  have hd : ediam S ≤ ENNReal.ofReal (dist p.1 p.2) := ediam_le fun x hx y hy => by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hm (show (x, y) ∈ S ×ˢ S from ⟨hx, hy⟩))
  exact hd.trans_lt <| (ENNReal.ofReal_toReal hK.ediam_ne_top).symm ▸ (ENNReal.ofReal_lt_ofReal_iff (diam_pos hnt hK)).mpr (hsm _ hp.1 _ hp.2)

end B4N

open Metric Bornology B4N
open scoped EuclideanGeometry InnerProductSpace
theorem OMA.solution : type_of% @Borsuk.borsuk_conjecture.four.nine_parts := fun s hs hnt => by
  classical
  let K := closure s
  have hc : IsCompact K := isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hs.closure⟩
  have hK : K.Nontrivial := hnt.mono subset_closure
  obtain ⟨c, a, r, ha, har, hball, hr, hsmall⟩ := enclosing K hc hK
  let D := diam K; let u : ℝ^4 := r⁻¹ • (a - c); let n := Fin.last 3
  have hu : ‖u‖ = 1 := by have ha' : ‖a - c‖ = r := (by simpa [dist_eq_norm] using har); simp [u, norm_smul, Real.norm_eq_abs, abs_of_pos hr, ha', hr.ne']
  have horth : Orthonormal ℝ (({n} : Set (Fin 4)).domRestrict fun _ : Fin 4 => u) :=
    orthonormal_iff_ite.mpr fun i j => by have he : i = j := Subtype.ext (i.2.trans j.2.symm); simp [he, Set.domRestrict, hu]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (show Module.finrank ℝ (ℝ^4) = Fintype.card (Fin 4) by simp)
  have hcon : a - c = r • b n := by rw [hb n (Set.mem_singleton _)]; change a - c = r • (r⁻¹ • (a - c)); simp [smul_smul, hr.ne']
  let f (i : Fin 4) (x : ℝ^4) : ℝ := b.repr (x - c) i; let t := f n
  have hcont (i : Fin 4) : Continuous (f i) := (PiLp.continuous_apply 2 _ i).comp (b.repr.continuous.comp (continuous_id.sub continuous_const))
  have hnorm (x : ℝ^4) (hx : x ∈ K) : ‖x - c‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hball x hx) 2
  have hda (x : ℝ^4) : dist x a ^ 2 = ‖x - c‖ ^ 2 - 2 * r * t x + r ^ 2 := by
    have ha' : ‖a - c‖ = r := by simpa [dist_eq_norm] using har
    have hin : ⟪x - c, a - c⟫_ℝ = r * t x := by rw [hcon, inner_smul_right, real_inner_comm (b n) (x - c), ← b.repr_apply_apply]
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right x a c, norm_sub_sq_real, hin, ha']; ring
  let U : Option (Fin 3 → Bool) → Set (ℝ^4)
    | none => K ∩ {x | 3 * r / 4 ≤ t x}
    | some σ => K ∩ ({x | t x ≤ 3 * r / 4} ∩ ⋂ i : Fin 3, {x | if σ i then 0 ≤ f i.castSucc x else f i.castSucc x ≤ 0})
  let e : Option (Fin 3 → Bool) ≃ Fin 9 := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun i => U (e.symm i), subset_closure.trans fun x hx => ?_, fun i => ?_⟩
  · by_cases ht : 3 * r / 4 ≤ t x
    · exact Set.mem_iUnion.mpr ⟨e none, by simpa only [e.symm_apply_apply] using (show x ∈ U none from ⟨hx, ht⟩)⟩
    · let σ (i : Fin 3) : Bool := decide (0 ≤ f i.castSucc x)
      refine Set.mem_iUnion.mpr ⟨e (some σ), ?_⟩
      rw [e.symm_apply_apply]; refine ⟨hx, le_of_not_ge ht, Set.mem_iInter.mpr fun i => ?_⟩
      change if σ i then 0 ≤ f i.castSucc x else f i.castSucc x ≤ 0
      dsimp [σ]; by_cases hi : 0 ≤ f i.castSucc x <;> simp [hi, le_of_not_ge]
  · rw [← ediam_closure (s := s)]; dsimp only; generalize e.symm i = o
    refine c_diam_lt ?_ hc.isBounded hK ?_
    · rcases o with _ | σ
      · exact hc.inter_right (isClosed_le continuous_const (hcont n))
      · refine hc.inter_right ((isClosed_le (hcont n) continuous_const).inter (isClosed_iInter fun j => ?_))
        cases h : σ j
        · simpa only [h, Bool.false_eq_true, ↓reduceIte] using isClosed_le (hcont j.castSucc) (continuous_const (y := (0 : ℝ)))
        · simpa only [h, ↓reduceIte] using isClosed_le (continuous_const (y := (0 : ℝ))) (hcont j.castSucc)
    · rcases o with _ | σ
      · intro x hx y hy
        have hxa : dist x a ^ 2 ≤ r ^ 2 / 2 := by rw [hda]; nlinarith only [hnorm x hx.1, mul_le_mul_of_nonneg_left hx.2 hr.le]
        have hya : dist y a ^ 2 ≤ r ^ 2 / 2 := by rw [hda]; nlinarith only [hnorm y hy.1, mul_le_mul_of_nonneg_left hy.2 hr.le]
        exact (dist_triangle_right x y a).trans_lt (lt_of_pow_lt_pow_left₀ 2 diam_nonneg (by nlinarith only [hxa, hya, sq_nonneg (dist x a - dist y a), hsmall]))
      · intro x hx y hy
        have hsign (j : Fin 3) : 0 ≤ f j.castSucc x * f j.castSucc y := by
          have hxj : if σ j then 0 ≤ f j.castSucc x else f j.castSucc x ≤ 0 := Set.mem_iInter.mp hx.2.2 j
          have hyj : if σ j then 0 ≤ f j.castSucc y else f j.castSucc y ≤ 0 := Set.mem_iInter.mp hy.2.2 j
          cases h : σ j
          · exact mul_nonneg_of_nonpos_of_nonpos (by simpa [h] using hxj) (by simpa [h] using hyj)
          · exact mul_nonneg (by simpa [h] using hxj) (by simpa [h] using hyj)
        have hinner : t x * t y ≤ ⟪x - c, y - c⟫_ℝ := by
          have hsum : ∑ i : Fin 4, f i x * f i y = ⟪x - c, y - c⟫_ℝ := by
            simpa only [f, b.repr_apply_apply, real_inner_comm _ (x - c)] using b.sum_inner_mul_inner (x - c) (y - c)
          rw [Fin.sum_univ_castSucc] at hsum; rw [← hsum]; exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hsign i)
        have hxy : dist x y ^ 2 ≤ ‖x - c‖ ^ 2 + ‖y - c‖ ^ 2 - 2 * t x * t y := by
          rw [dist_eq_norm, ← sub_sub_sub_cancel_right x y c, norm_sub_sq_real]; nlinarith only [hinner]
        refine lt_of_pow_lt_pow_left₀ 2 (diam_nonneg (s := K)) ?_
        by_cases h : 0 ≤ t x * t y
        · nlinarith only [hxy, hsmall, hnorm x hx.1, hnorm y hy.1, h]
        · by_cases hxn : t x < 0
          · have hbd := pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hc.isBounded hx.1 ha) 2; rw [hda] at hbd
            nlinarith only [hxy, hbd, hnorm y hy.1, mul_neg_of_neg_of_pos hxn (show 0 < r - t y by have : t y ≤ 3 * r / 4 := hy.2.1; linarith)]
          · have hyn : t y < 0 := by by_contra! hn; exact h (mul_nonneg (le_of_not_gt hxn) hn)
            have hbd := pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hc.isBounded hy.1 ha) 2; rw [hda] at hbd
            nlinarith only [hxy, hbd, hnorm x hx.1, mul_neg_of_neg_of_pos hyn (show 0 < r - t x by have : t x ≤ 3 * r / 4 := hx.2.1; linarith)]
