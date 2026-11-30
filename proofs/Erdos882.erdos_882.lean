import FormalConjectures.ErdosProblems.«882»

open Finset Filter
open scoped BigOperators Topology

namespace E882

private lemma cnt_up (n : ℕ) : 2 ^ Erdos882.maxAntichainCard n ≤ Erdos882.maxAntichainCard n * n + 1 := by
  classical
  have hne : {k | ∃ A ⊆ Icc 1 n, Erdos882.IsSubsetSumAntichain A ∧ A.card = k}.Nonempty :=
    ⟨0, ∅, empty_subset _, by simp [Erdos882.IsSubsetSumAntichain], rfl⟩
  have hbd : BddAbove {k | ∃ A ⊆ Icc 1 n, Erdos882.IsSubsetSumAntichain A ∧ A.card = k} :=
    ⟨(Icc 1 n).card, fun _ ⟨_, hA, _, e⟩ => e ▸ card_le_card hA⟩
  obtain ⟨A, hA, hanti, hk⟩ := Nat.sSup_mem hne hbd
  rw [show Erdos882.maxAntichainCard n = A.card from hk.symm]
  let f (S : Finset ℕ) := ∑ a ∈ S, a
  have hf {U : Finset ℕ} (hU : U ⊆ A) (hn : U.Nonempty) : 0 < f U := by
    obtain ⟨i, hi⟩ := hn; exact (mem_Icc.mp (hA (hU hi))).1.trans (single_le_sum (f := fun j => j) (fun j _ => Nat.zero_le j) hi)
  have hi : Set.InjOn f ↑A.powerset := fun S hS T hT heq => by_contra fun hne => by
    have hSA := mem_powerset.mp (mem_coe.mp hS); have hTA := mem_powerset.mp (mem_coe.mp hT)
    rcases eq_empty_or_nonempty S with rfl | hs <;> rcases eq_empty_or_nonempty T with rfl | ht
    · exact hne rfl
    · have := hf hTA ht; have : f ∅ = 0 := (by simp [f]); omega
    · have := hf hSA hs; have : f ∅ = 0 := (by simp [f]); omega
    · exact hanti S hSA T hTA hs ht hne (by change f S ∣ f T; rw [← heq])
  have hR : A.powerset.image f ⊆ range (A.card * n + 1) := fun y hy => by
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hy; have hSA := mem_powerset.mp hS
    have hb : f S ≤ S.card * n := (sum_le_sum fun a ha => (mem_Icc.mp (hA (hSA ha))).2).trans (by simp [Nat.mul_comm])
    exact mem_range.mpr (Nat.lt_succ_of_le (hb.trans (Nat.mul_le_mul_right n (card_le_card hSA))))
  simpa [card_image_of_injOn hi] using card_le_card hR

private def wt (n : ℕ) : ℕ := n.bitIndices.length

private lemma wt_succ (n : ℕ) : wt (n + 1) ≤ wt n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp [wt]
    · have h := ih k (by omega); rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      simp only [wt, Nat.bitIndices_two_mul, Nat.bitIndices_two_mul_add_one, List.length_map, List.length_cons] at *; omega

private lemma wt_add (N : ℕ) : ∀ a b, a + b = N → wt (a + b) ≤ wt a + wt b := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a b hab
    by_cases hz : N = 0; · simp [show a = 0 by omega, show b = 0 by omega, wt]
    rcases Nat.even_or_odd' a with ⟨x, rfl | rfl⟩ <;> rcases Nat.even_or_odd' b with ⟨y, rfl | rfl⟩
    · have h := ih (x + y) (by omega) x y rfl; rw [show 2 * x + 2 * y = 2 * (x + y) by omega]; simpa [wt] using h
    · have h := ih (x + y) (by omega) x y rfl; rw [show 2 * x + (2 * y + 1) = 2 * (x + y) + 1 by omega]; simp [wt] at *; omega
    · have h := ih (x + y) (by omega) x y rfl; rw [show (2 * x + 1) + 2 * y = 2 * (x + y) + 1 by omega]; simp [wt] at *; omega
    · have h := ih (x + y) (by omega) x y rfl; have := wt_succ (x + y)
      rw [show (2 * x + 1) + (2 * y + 1) = 2 * (x + y + 1) by omega]; simp [wt] at *; omega

private lemma wt_mul (k u : ℕ) : wt ((k + 2) * u) ≤ (k + 1) * wt u := by
  induction k with
  | zero => simp [wt]
  | succ k ih =>
    rw [show (k + 1 + 2) * u = (k + 2) * u + u by ring, show (k + 1 + 1) * wt u = (k + 1) * wt u + wt u by ring]
    exact (wt_add _ _ _ rfl).trans (Nat.add_le_add_right ih _)

private def lb (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2 ^ i
private def base (m : ℕ) : ℕ := (m + 1) * 2 ^ m

private lemma lo_wit (m n : ℕ) (hn : (m + 2) * 2 ^ m ≤ n) : m ≤ Erdos882.maxAntichainCard n := by
  classical
  let e : ℕ ↪ ℕ := ⟨fun i => base m + 2 ^ i, fun _ _ h => Nat.pow_right_injective (by decide) (Nat.add_left_cancel h)⟩
  let A := (range m).map e
  have hA : A ⊆ Icc 1 n := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    have hpow : 2 ^ i ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (mem_range.mp hi).le
    have hpos : 0 < 2 ^ i := by positivity
    refine mem_Icc.mpr ⟨by change 1 ≤ base m + 2 ^ i; omega, (Nat.add_le_add_left hpow _).trans ?_⟩
    rw [show base m + 2 ^ m = (m + 2) * 2 ^ m by unfold base; ring]; exact hn
  have hanti : Erdos882.IsSubsetSumAntichain A := fun U hU V hV hu hv hne => by
    have hmap (W : Finset ℕ) (hW : W ⊆ A) : ((range m).filter (e · ∈ W)).map e = W := by
      ext w; simp only [Finset.mem_map, mem_filter]
      exact ⟨fun ⟨_, ⟨_, hw⟩, he⟩ => he ▸ hw, fun hw => by obtain ⟨i, hi, he⟩ := Finset.mem_map.mp (hW hw); exact ⟨i, ⟨hi, he.symm ▸ hw⟩, he⟩⟩
    let S := (range m).filter (e · ∈ U); let T := (range m).filter (e · ∈ V)
    have hSU : S.map e = U := hmap U hU; have hTV : T.map e = V := hmap V hV
    have hS : S ⊆ range m := filter_subset ..; have hT : T ⊆ range m := filter_subset ..
    have hs : S.Nonempty := by rwa [← hSU, map_nonempty] at hu
    have ht : T.Nonempty := by rwa [← hTV, map_nonempty] at hv
    have hst : S ≠ T := fun h => hne (by rw [← hSU, ← hTV, h])
    rw [← hSU, ← hTV, sum_map, sum_map]; rintro ⟨q, hq⟩
    have teq (W : Finset ℕ) : ∑ i ∈ W, e i = W.card * base m + lb W := by change ∑ i ∈ W, (base m + 2 ^ i) = _; rw [sum_add_distrib]; simp [lb]
    have hlbw (W : Finset ℕ) : wt (lb W) = W.card := by
      unfold wt lb; rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup, Finset.toFinset_bitIndices_sum_two_pow]
    have hSlt : lb S < 2 ^ m := Nat.geomSum_lt (m := 2) (by decide) fun i hi => mem_range.mp (hS hi)
    have hTlt : lb T < 2 ^ m := Nat.geomSum_lt (m := 2) (by decide) fun i hi => mem_range.mp (hT hi)
    have hp : 0 < 2 ^ m := by positivity
    have hb : 0 < base m := by unfold base; positivity
    have h2 : 2 ^ m ≤ base m := le_mul_of_one_le_left (Nat.zero_le _) (by omega)
    have hc : T.card ≤ m := by simpa using card_le_card hT
    have hspos : 0 < S.card := card_pos.mpr hs
    have hN : ∑ i ∈ T, e i < (m + 1) * base m := by
      rw [teq, Nat.add_mul, Nat.one_mul]
      exact (Nat.add_lt_add_left (hTlt.trans_le h2) _).trans_le (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _)
    have hJ : base m ≤ ∑ i ∈ S, e i := by rw [teq]; nlinarith
    have hqm : q ≤ m := by
      have hh := (Nat.mul_le_mul_right q hJ).trans_lt (hq ▸ hN)
      rw [Nat.mul_comm (base m) q] at hh; exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_right hb).mp hh)
    have hqr : lb S * q < base m := by
      unfold base; have h := Nat.mul_le_mul hSlt.le hqm; rw [Nat.mul_comm (2 ^ m) m] at h
      exact h.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hp)
    have he : T.card * base m + lb T = (S.card * q) * base m + lb S * q := by rw [teq, teq] at hq; rw [hq]; ring
    have hbits : lb T = lb S * q := by
      simpa [Nat.mul_add_mod, Nat.add_mod, Nat.mod_eq_of_lt (hTlt.trans_le h2), Nat.mod_eq_of_lt hqr] using congrArg (· % base m) he
    have hcards : T.card = S.card * q := Nat.eq_of_mul_eq_mul_right hb (Nat.add_right_cancel (hbits ▸ he))
    have hqpos : 0 < q := by
      by_contra hn'; have h0 : q = 0 := by omega
      have hh : ∑ i ∈ T, e i = 0 := by simpa [h0] using hq
      obtain ⟨i, hi⟩ := ht; have : 0 < lb T := (Nat.pow_pos (by decide)).trans_le (single_le_sum (fun _ _ => Nat.zero_le _) hi)
      rw [teq] at hh; omega
    rcases eq_or_lt_of_le (show 1 ≤ q by omega) with h1 | hbig
    · have hlt : lb T = lb S := by simpa [h1.symm] using hbits
      have := congrArg (fun x : ℕ => x.bitIndices.toFinset) hlt
      simp only [lb, Finset.toFinset_bitIndices_sum_two_pow] at this; exact hst this.symm
    · obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
      have hh := wt_mul k (lb S)
      rw [show wt ((k + 2) * lb S) = T.card by rw [Nat.mul_comm, ← hbits, hlbw], hlbw] at hh
      rw [Nat.mul_comm S.card (k + 2), show (k + 2) * S.card = (k + 1) * S.card + S.card by ring] at hcards; omega
  exact (show m = A.card by simp [A]).le.trans (le_csSup ⟨(Icc 1 n).card, fun _ ⟨_, hB, _, he⟩ => he ▸ card_le_card hB⟩ ⟨A, hA, hanti, rfl⟩)

end E882

open Filter E882 in
open scoped Topology in
theorem OMA.solution : type_of% @Erdos882.erdos_882 := by
  let K := Erdos882.maxAntichainCard
  have hK : Tendsto K atTop atTop := tendsto_atTop.2 fun m => (eventually_ge_atTop ((m + 2) * 2 ^ m)).mono fun n hn => lo_wit m n hn
  have hc : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have herr : Tendsto (fun n => (Real.log 4 + Real.log (K n : ℝ)) / (K n : ℝ)) atTop (𝓝 0) := by
    convert ((tendsto_const_div_atTop_nhds_zero_nat (Real.log 4)).comp hK).add
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp hK)) using 1
    · ext n; exact add_div ..
    · simp
  have hone : Tendsto (fun n => Real.log 2 / (K n : ℝ)) atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).comp hK
  have hbd : ∀ᶠ n : ℕ in atTop, Real.log 2 - (Real.log 4 + Real.log (K n : ℝ)) / (K n : ℝ) ≤ Real.log (n : ℝ) / (K n : ℝ) ∧
      Real.log (n : ℝ) / (K n : ℝ) ≤ Real.log 2 + (Real.log 4 + Real.log (K n : ℝ)) / (K n : ℝ) + Real.log 2 / (K n : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), tendsto_atTop.1 hK 1] with n hn hk
    let k := K n; have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkp : (0 : ℝ) < k := (by linarith); have hnp : (0 : ℝ) < n := by positivity
    have hcu : 2 ^ k ≤ k * n + 1 := cnt_up n
    have h1 : (2 : ℝ) ^ k ≤ ((k : ℝ) + 1) * n := by exact_mod_cast (hcu.trans (by rw [Nat.add_mul, Nat.one_mul]; omega) : 2 ^ k ≤ (k + 1) * n)
    have h2 : (n : ℝ) ≤ ((k : ℝ) + 3) * 2 ^ (k + 1) := by
      exact_mod_cast (by by_contra! hh; have hb := lo_wit (k + 1) n (by simpa [Nat.add_assoc] using hh.le); change k + 1 ≤ k at hb; omega : n ≤ (k + 3) * 2 ^ (k + 1))
    have hl1 := Real.log_le_log (by positivity) h1; have hl2 := Real.log_le_log hnp h2
    rw [Real.log_pow, Real.log_mul (by positivity) hnp.ne'] at hl1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_add, Nat.cast_one] at hl2
    have hcr : Real.log ((k : ℝ) + 3) ≤ Real.log 4 + Real.log k := by
      rw [← Real.log_mul (by norm_num) hkp.ne']; exact Real.log_le_log (by positivity) (by linarith)
    have hcr' : Real.log ((k : ℝ) + 1) ≤ Real.log 4 + Real.log k := (Real.log_le_log (by positivity) (by linarith : (k : ℝ) + 1 ≤ k + 3)).trans hcr
    refine ⟨(le_div_iff₀ hkp).2 (by rw [sub_mul, div_mul_cancel₀ _ hkp.ne']; linarith),
      (div_le_iff₀ hkp).2 (by rw [add_mul, add_mul, div_mul_cancel₀ _ hkp.ne', div_mul_cancel₀ _ hkp.ne']; linarith)⟩
  have hlim : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (K n : ℝ)) atTop (𝓝 (Real.log 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using tendsto_const_nhds.sub herr)
      (by simpa only [add_zero] using (tendsto_const_nhds.add herr).add hone) (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)
  have ht : Tendsto (fun n : ℕ => Real.log 2 / (Real.log (n : ℝ) / (K n : ℝ))) atTop (𝓝 1) := by
    simpa only [Pi.div_def, div_self hc.ne'] using (tendsto_const_nhds (x := Real.log 2)).div hlim hc.ne'
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ), tendsto_atTop.1 hK 1] with n hn hk
  change Real.log 2 / (Real.log (n : ℝ) / (K n : ℝ)) = (K n : ℝ) / Real.logb 2 (n : ℝ)
  rw [Real.logb]; have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have : (K n : ℝ) ≠ 0 := by exact_mod_cast (show K n ≠ 0 by omega)
  field_simp
