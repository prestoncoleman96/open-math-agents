import FormalConjectures.ErdosProblems.«211»

open EuclideanGeometry Filter Erdos211
open scoped Classical

namespace OMA211

private noncomputable def X (t : ℝ) : ℝ := t / (1 + t ^ 2)
private noncomputable def pt (t : ℝ) : ℝ² := WithLp.toLp 2 ![X t, t - X t]
private lemma pt0 (t : ℝ) : pt t 0 = X t := rfl
private lemma pt1 (t : ℝ) : pt t 1 = t - X t := rfl
private noncomputable def θ (m : ℕ) (k : ℤ) : ℝ := (k : ℝ) * Real.pi / (2 * m + 1)
private noncomputable def P (m : ℕ) (k : ℤ) : ℝ² := pt (Real.tan (θ m k))
private def I (m : ℕ) : Finset ℤ := Finset.Icc (-(m : ℤ)) m
private noncomputable def S (m : ℕ) : Finset ℝ² := (I m).image (P m)
private def w (m : ℕ) (z : ℤ) : ℤ := (z + m) % (2 * (m : ℤ) + 1) - m
private noncomputable def g (m : ℕ) (L : AffineSubspace ℝ ℝ²) : Finset ℤ := (I m).filter (P m · ∈ L)

private lemma key (a b c : ℝ) :
    (X b - X a) * (c - a) - (X c - X a) * (b - a) =
      (b - a) * (c - a) * (c - b) * (a + b + c - a * b * c) /
        ((1 + a ^ 2) * (1 + b ^ 2) * (1 + c ^ 2)) := by
  have : (1 + a ^ 2) ≠ 0 := by positivity
  have : (1 + b ^ 2) ≠ 0 := by positivity
  have : (1 + c ^ 2) ≠ 0 := by positivity
  unfold X; field_simp; ring

private lemma mem_line_iff {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pt c ∈ line[ℝ, pt a, pt b] ↔ a + b + c = a * b * c := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hden : (1 + a ^ 2) * (1 + b ^ 2) * (1 + c ^ 2) ≠ 0 := by positivity
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, hr⟩
    have h0 := congrArg (fun p : ℝ² => p 0) hr
    have h1 := congrArg (fun p : ℝ² => p 1) hr
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt0, pt1] at h0 h1
    have hD : (X b - X a) * (c - a) - (X c - X a) * (b - a) = 0 := by
      rw [show c - a = r * (b - a) by linarith, ← h0]; ring
    rw [key, div_eq_zero_iff] at hD
    linarith [(mul_eq_zero.mp (hD.resolve_right hden)).resolve_left
      (mul_ne_zero (mul_ne_zero hba (sub_ne_zero.mpr hac.symm)) (sub_ne_zero.mpr hbc.symm))]
  · intro h
    refine ⟨(c - a) / (b - a), ?_⟩
    have hD : (X b - X a) * (c - a) - (X c - X a) * (b - a) = 0 := by
      rw [key, show a + b + c - a * b * c = 0 by linarith]; simp
    set r := (c - a) / (b - a)
    have hr : r * (b - a) = c - a := div_mul_cancel₀ _ hba
    have e0 : (1 - r) * X a + r * X b = X c := by
      have := mul_right_cancel₀ hba (show r * (X b - X a) * (b - a) = (X c - X a) * (b - a) by
        rw [mul_right_comm, hr]; linarith)
      linarith
    ext i; fin_cases i <;> simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Fin.zero_eta, Fin.mk_one, pt0, pt1] <;> linarith

private lemma θ_mem {m : ℕ} {k : ℤ} (hk : k ∈ I m) : θ m k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  simp only [I, Finset.mem_Icc] at hk
  have hk1 : (-(m : ℝ)) ≤ k := by exact_mod_cast hk.1
  have hk2 : (k : ℝ) ≤ m := by exact_mod_cast hk.2
  have hpi := Real.pi_pos; have hn : (0 : ℝ) < 2 * m + 1 := by positivity
  exact ⟨(lt_div_iff₀ hn).2 (by nlinarith), (div_lt_iff₀ hn).2 (by nlinarith)⟩

private lemma tan_inj {m : ℕ} {k l : ℤ} (hk : k ∈ I m) (hl : l ∈ I m)
    (h : Real.tan (θ m k) = Real.tan (θ m l)) : k = l := by
  have := Real.injOn_tan (θ_mem hk) (θ_mem hl) h
  rw [θ, θ, div_left_inj' (by positivity : (2 * (m : ℝ) + 1) ≠ 0)] at this
  exact_mod_cast mul_right_cancel₀ Real.pi_pos.ne' this

private lemma P_inj {m : ℕ} {k l : ℤ} (hk : k ∈ I m) (hl : l ∈ I m) (h : P m k = P m l) : k = l := by
  have h0 := congrArg (fun p : ℝ² => p 0) h
  have h1 := congrArg (fun p : ℝ² => p 1) h
  simp only [P, pt0, pt1] at h0 h1
  exact tan_inj hk hl (by linarith)

private lemma uniq {m : ℕ} {a b : ℤ} (ha : a ∈ I m) (hb : b ∈ I m) (h : (2 * (m : ℤ) + 1) ∣ a - b) : a = b := by
  simp only [I, Finset.mem_Icc] at ha hb
  obtain ⟨u, hu⟩ := h
  rcases lt_trichotomy u 0 with h | rfl | h <;> nlinarith

private lemma idx_line {m : ℕ} {i j l : ℤ} (hi : i ∈ I m) (hj : j ∈ I m) (hl : l ∈ I m)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    P m l ∈ line[ℝ, P m i, P m j] ↔ (2 * (m : ℤ) + 1) ∣ i + j + l := by
  unfold P
  rw [mem_line_iff (fun h => hij (tan_inj hi hj h)) (fun h => hil (tan_inj hi hl h))
    (fun h => hjl (tan_inj hj hl h))]
  have ci : Real.cos (θ m i) ≠ 0 := (Real.cos_pos_of_mem_Ioo (θ_mem hi)).ne'
  have cj : Real.cos (θ m j) ≠ 0 := (Real.cos_pos_of_mem_Ioo (θ_mem hj)).ne'
  have cl : Real.cos (θ m l) ≠ 0 := (Real.cos_pos_of_mem_Ioo (θ_mem hl)).ne'
  have etan : Real.tan (θ m i) + Real.tan (θ m j) + Real.tan (θ m l) -
      Real.tan (θ m i) * Real.tan (θ m j) * Real.tan (θ m l) =
      Real.sin (θ m i + θ m j + θ m l) / (Real.cos (θ m i) * Real.cos (θ m j) * Real.cos (θ m l)) := by
    simp only [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add]; field_simp; ring
  have hsin : Real.sin (θ m i + θ m j + θ m l) = 0 ↔ (2 * (m : ℤ) + 1) ∣ i + j + l := by
    have hn : (0 : ℝ) < 2 * m + 1 := by positivity
    rw [show θ m i + θ m j + θ m l = ((i + j + l : ℤ) : ℝ) * Real.pi / (2 * m + 1) by unfold θ; push_cast; ring,
      Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨u, hu⟩; refine ⟨u, ?_⟩
      rw [eq_div_iff hn.ne'] at hu
      have h1 := mul_right_cancel₀ Real.pi_pos.ne' (show (u : ℝ) * (2 * m + 1) * Real.pi = ((i + j + l : ℤ) : ℝ) * Real.pi by linarith)
      exact_mod_cast (show ((i + j + l : ℤ) : ℝ) = ((2 * (m : ℤ) + 1) * u : ℤ) by push_cast at h1 ⊢; linarith)
    · rintro ⟨u, hu⟩; exact ⟨u, by rw [hu, eq_div_iff hn.ne']; push_cast; ring⟩
  rw [← hsin]; have hc : Real.cos (θ m i) * Real.cos (θ m j) * Real.cos (θ m l) ≠ 0 := by positivity
  constructor
  · intro h; exact (div_eq_zero_iff.mp (by rw [← etan]; linarith)).resolve_right hc
  · intro h; have : Real.tan (θ m i) + Real.tan (θ m j) + Real.tan (θ m l) -
      Real.tan (θ m i) * Real.tan (θ m j) * Real.tan (θ m l) = 0 := by rw [etan, h, zero_div]
    linarith

private lemma w_mem (m : ℕ) (z : ℤ) : w m z ∈ I m := by
  have hn : (0 : ℤ) < 2 * m + 1 := by positivity
  have := Int.emod_nonneg (z + m) hn.ne'; have := Int.emod_lt_of_pos (z + m) hn
  simp only [I, Finset.mem_Icc, w]; omega

private lemma w_dvd (m : ℕ) (z : ℤ) : (2 * (m : ℤ) + 1) ∣ z - w m z := by
  rw [w, Int.emod_def]; exact ⟨(z + m) / (2 * (m : ℤ) + 1), by ring⟩

private lemma filter_card (m : ℕ) (L : AffineSubspace ℝ ℝ²) :
    ((S m).filter (· ∈ L)).card = (g m L).card := by
  rw [S, Finset.filter_image]
  exact Finset.card_image_of_injOn fun a ha b hb h => P_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h

private lemma card_S (m : ℕ) : (S m).card = 2 * m + 1 := by
  rw [S, Finset.card_image_of_injOn fun a ha b hb h => P_inj ha hb h]; simp only [I, Int.card_Icc]; omega

private lemma le_three (m : ℕ) (L : AffineSubspace ℝ ℝ²) (hL : IsLine L) : ((S m).filter (· ∈ L)).card ≤ 3 := by
  rw [filter_card]; by_contra hc; push_neg at hc
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (g m L).card)
  have hc2 : 1 < (((g m L).erase i).erase j).card := by
    have := Finset.card_erase_of_mem hi
    have := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩); omega
  obtain ⟨l, hl, q, hq, hlq⟩ := Finset.one_lt_card.mp hc2
  simp only [Finset.mem_erase] at hl hq
  have hiJ := Finset.mem_filter.mp hi; have hjJ := Finset.mem_filter.mp hj
  have hlJ := Finset.mem_filter.mp hl.2.2; have hqJ := Finset.mem_filter.mp hq.2.2
  have hLeq : line[ℝ, P m i, P m j] = L := line_pair_eq hL hiJ.2 hjJ.2 (fun h => hij (P_inj hiJ.1 hjJ.1 h))
  have d1 := (idx_line hiJ.1 hjJ.1 hlJ.1 hij (Ne.symm hl.2.1) (Ne.symm hl.1)).mp (hLeq ▸ hlJ.2)
  have d2 := (idx_line hiJ.1 hjJ.1 hqJ.1 hij (Ne.symm hq.2.1) (Ne.symm hq.1)).mp (hLeq ▸ hqJ.2)
  exact hlq (uniq hlJ.1 hqJ.1 (by simpa [show i + j + l - (i + j + q) = l - q by ring] using dvd_sub d1 d2))

private lemma ge_two (m : ℕ) {L : AffineSubspace ℝ ℝ²} (hL : L ∈ determinedLines (S m)) :
    2 ≤ ((S m).filter (· ∈ L)).card := by
  have h := (determinedLines_eq.mp hL).2
  rwa [show (((S m) : Set ℝ²) ∩ (L : Set ℝ²)).ncard = ((S m).filter (· ∈ L)).card by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp] at h

private lemma g_two {m : ℕ} {L : AffineSubspace ℝ ℝ²} (hL : L ∈ determinedLines (S m))
    (h3 : ((S m).filter (· ∈ L)).card ≠ 3) : ∃ i j, i ≠ j ∧ g m L = {i, j} := by
  have h2 := ge_two m hL; have h3' := le_three m L (isLine_of_mem_determinedLines hL)
  rw [filter_card] at h2 h3 h3'; exact Finset.card_eq_two.mp (by omega)

private lemma D2_le (m : ℕ) :
    ((determinedLines (S m)).filter fun L => ¬((S m).filter (· ∈ L)).card = 3).card ≤ 2 * m + 1 := by
  set T : Finset (Finset ℤ) := (I m).image fun i => ({i, w m (-2 * i)} : Finset ℤ)
  have hTc : T.card ≤ 2 * m + 1 := Finset.card_image_le.trans (by simp only [I, Int.card_Icc]; omega)
  refine (Finset.card_le_card_of_injOn (g m) ?_ ?_).trans hTc
  · intro L hL
    have hL' := Finset.mem_filter.mp hL
    obtain ⟨i, j, hij, hg⟩ := g_two hL'.1 hL'.2
    have hiJ := Finset.mem_filter.mp (show i ∈ g m L by rw [hg]; simp)
    have hjJ := Finset.mem_filter.mp (show j ∈ g m L by rw [hg]; simp)
    have hLeq : line[ℝ, P m i, P m j] = L :=
      line_pair_eq (isLine_of_mem_determinedLines hL'.1) hiJ.2 hjJ.2 (fun h => hij (P_inj hiJ.1 hjJ.1 h))
    set l := w m (-(i + j))
    have hlI : l ∈ I m := w_mem m _
    have hdl : (2 * (m : ℤ) + 1) ∣ i + j + l := by
      rw [show i + j + l = -(-(i + j) - w m (-(i + j))) by ring]; exact dvd_neg.mpr (w_dvd m _)
    have hlij : l = i ∨ l = j := by
      by_contra hne; push_neg at hne
      have hmem : l ∈ g m L := Finset.mem_filter.mpr ⟨hlI, hLeq ▸ (idx_line hiJ.1 hjJ.1 hlI hij (Ne.symm hne.1) (Ne.symm hne.2)).mpr hdl⟩
      rw [hg] at hmem; simp at hmem; tauto
    have key (a b : ℤ) (hb : b ∈ I m) (h : l = a) (hs : a + b = i + j) : b = w m (-2 * a) :=
      uniq hb (w_mem m _) (by
        rw [show b - w m (-2 * a) = (i + j + l) + (-2 * a - w m (-2 * a)) by rw [h, ← hs]; ring]
        exact dvd_add hdl (w_dvd m _))
    rw [Finset.mem_coe, Finset.mem_image]
    rcases hlij with h | h
    · exact ⟨i, hiJ.1, by rw [hg, key i j hjJ.1 h rfl]⟩
    · exact ⟨j, hjJ.1, by rw [hg, key j i hiJ.1 h (add_comm _ _), Finset.pair_comm]⟩
  · intro L hL L' hL' hgg
    have hL1 := Finset.mem_filter.mp hL; have hL1' := Finset.mem_filter.mp hL'
    obtain ⟨i, j, hij, hg⟩ := g_two hL1.1 hL1.2
    have hi : i ∈ g m L := by rw [hg]; simp
    have hj : j ∈ g m L := by rw [hg]; simp
    have hiJ := Finset.mem_filter.mp hi; have hjJ := Finset.mem_filter.mp hj
    have hiJ' := Finset.mem_filter.mp (hgg ▸ hi); have hjJ' := Finset.mem_filter.mp (hgg ▸ hj)
    have hne : P m i ≠ P m j := fun h => hij (P_inj hiJ.1 hjJ.1 h)
    rw [← line_pair_eq (isLine_of_mem_determinedLines hL1.1) hiJ.2 hjJ.2 hne,
      ← line_pair_eq (isLine_of_mem_determinedLines hL1'.1) hiJ'.2 hjJ'.2 hne]

private lemma count (m : ℕ) :
    6 * ((determinedLines (S m)).filter fun L => ((S m).filter (· ∈ L)).card = 3).card +
      2 * ((determinedLines (S m)).filter fun L => ¬((S m).filter (· ∈ L)).card = 3).card =
        (2 * m + 1) * (2 * m) := by
  have h := ordered_pair_count (S m)
  rw [card_S, ← Finset.sum_filter_add_sum_filter_not _ (fun L => ((S m).filter (· ∈ L)).card = 3)] at h
  have e1 : ∑ L ∈ (determinedLines (S m)).filter (fun L => ((S m).filter (· ∈ L)).card = 3),
      ((S m).filter (· ∈ L)).card * (((S m).filter (· ∈ L)).card - 1) =
      ∑ _ ∈ (determinedLines (S m)).filter (fun L => ((S m).filter (· ∈ L)).card = 3), 6 :=
    Finset.sum_congr rfl fun L hL => by rw [(Finset.mem_filter.mp hL).2]
  have e2 : ∑ L ∈ (determinedLines (S m)).filter (fun L => ¬((S m).filter (· ∈ L)).card = 3),
      ((S m).filter (· ∈ L)).card * (((S m).filter (· ∈ L)).card - 1) =
      ∑ _ ∈ (determinedLines (S m)).filter (fun L => ¬((S m).filter (· ∈ L)).card = 3), 2 :=
    Finset.sum_congr rfl fun L hL => by
      have hL' := Finset.mem_filter.mp hL
      have h2 := ge_two m hL'.1; have h3 := le_three m L (isLine_of_mem_determinedLines hL'.1)
      rw [show ((S m).filter (· ∈ L)).card = 2 by omega]
  rw [e1, e2, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, show 2 * m + 1 - 1 = 2 * m by omega] at h
  linarith

end OMA211

theorem OMA.solution : type_of% @Erdos211.erdos_211.variants.sharpness := by
  classical
  refine ⟨OMA211.S, ?_, OMA211.le_three, ?_⟩
  · simp only [OMA211.card_S]
    exact tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  · simp only [OMA211.card_S]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun m : ℕ => 1 / 6 - 1 / ((m : ℝ) + 1))
      (h := fun _ => 1 / 6)
      (by simpa using (tendsto_const_nhds (x := (1 / 6 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      tendsto_const_nhds ?_ ?_
    all_goals
      intro m
      have hcR : 6 * (((determinedLines (OMA211.S m)).filter fun L => ((OMA211.S m).filter (· ∈ L)).card = 3).card : ℝ) +
        2 * (((determinedLines (OMA211.S m)).filter fun L => ¬((OMA211.S m).filter (· ∈ L)).card = 3).card : ℝ) =
        (2 * m + 1) * (2 * m) := by exact_mod_cast OMA211.count m
      have hdR : (((determinedLines (OMA211.S m)).filter fun L => ¬((OMA211.S m).filter (· ∈ L)).card = 3).card : ℝ) ≤
        2 * m + 1 := by exact_mod_cast OMA211.D2_le m
      have hm : (0 : ℝ) ≤ m := by positivity
    · rw [le_div_iff₀ (by positivity)]; push_cast
      have hq : 1 / ((m : ℝ) + 1) * (2 * m + 1) ^ 2 = 4 * m + 1 / ((m : ℝ) + 1) := by field_simp; ring
      have hqm : 1 / ((m : ℝ) + 1) * ((m : ℝ) + 1) = 1 := by field_simp
      have : 1 - (m : ℝ) ≤ 1 / ((m : ℝ) + 1) := by nlinarith
      linarith
    · rw [div_le_iff₀ (by positivity)]; push_cast
      have : (0 : ℝ) ≤ ((determinedLines (OMA211.S m)).filter fun L => ¬((OMA211.S m).filter (· ∈ L)).card = 3).card :=
        Nat.cast_nonneg _
      linarith
