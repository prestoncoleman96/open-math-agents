import FormalConjectures.ErdosProblems.«1221»

open Filter Erdos1221

namespace OMA1221

private lemma unrolled_add_mul (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (j m : ℕ) :
    unrolled a n (j + m * n) = unrolled a n j + m := by
  simp only [unrolled, dif_pos hn, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hn,
    Nat.cast_add]
  ring

private lemma sum_rSpan (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (r : ℕ) :
    ∑ i ∈ Finset.range n, rSpan a n r i = r := by
  induction r with
  | zero => simp [rSpan]
  | succ k ih =>
    have h1 : ∑ i ∈ Finset.range n, (unrolled a n (i + 1 + k) - unrolled a n (i + k)) = 1 := by
      rw [Finset.sum_range_sub (fun i => unrolled a n (i + k)), zero_add,
        show n + k = k + 1 * n by omega, unrolled_add_mul a hn]; ring
    have h2 : ∑ i ∈ Finset.range n, rSpan a n (k + 1) i =
        ∑ i ∈ Finset.range n, rSpan a n k i +
          ∑ i ∈ Finset.range n, (unrolled a n (i + 1 + k) - unrolled a n (i + k)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp [rSpan, show i + (k + 1) = i + 1 + k by omega]
    rw [h2, ih, h1]; push_cast; ring

private lemma unrolled_strictMono (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k))
    {n : ℕ} (hn : 0 < n) : StrictMono (unrolled a n) := by
  have hs : StrictMono (sortedPoint a n) :=
    (Tuple.monotone_sort (pts a n)).strictMono_of_injective fun x y hxy =>
      (Tuple.sort (pts a n)).injective (Fin.ext (ha hxy))
  intro j j' hjj
  simp only [unrolled, dif_pos hn]
  rcases (Nat.div_le_div_right hjj.le).lt_or_eq with hlt | heq
  · have h1 : sortedPoint a n ⟨j % n, Nat.mod_lt _ hn⟩ < 1 := Int.fract_lt_one _
    have h2 : 0 ≤ sortedPoint a n ⟨j' % n, Nat.mod_lt _ hn⟩ := Int.fract_nonneg _
    have h3 : ((j / n : ℕ) : ℝ) + 1 ≤ (j' / n : ℕ) := by exact_mod_cast hlt
    linarith
  · have hm : j % n < j' % n := by
      have h1 := Nat.div_add_mod j n; have h2 := Nat.div_add_mod j' n; rw [heq] at h1; omega
    have := hs (show (⟨j % n, Nat.mod_lt _ hn⟩ : Fin n) < ⟨j' % n, Nat.mod_lt _ hn⟩ from hm)
    rw [heq]; linarith

private lemma unrolled_mem (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    ∃ t < n, ∃ m : ℕ, unrolled a n j = Int.fract (a t) + m := by
  simp only [unrolled, dif_pos hn]
  exact ⟨(Tuple.sort (pts a n) ⟨j % n, Nat.mod_lt _ hn⟩ : ℕ), Fin.is_lt _, j / n, rfl⟩

private lemma mem_unrolled (a : ℕ → ℝ) {n t : ℕ} (ht : t < n) (m : ℕ) :
    ∃ j, unrolled a n j = Int.fract (a t) + m := by
  let k := (Tuple.sort (pts a n)).symm ⟨t, ht⟩
  refine ⟨k + m * n, ?_⟩
  rw [unrolled_add_mul a (by omega)]
  simp only [unrolled, dif_pos (show 0 < n by omega), Nat.mod_eq_of_lt k.is_lt,
    Nat.div_eq_of_lt k.is_lt, Nat.cast_zero, add_zero]
  congr 1; exact congrArg (pts a n) (Equiv.apply_symm_apply _ ⟨t, ht⟩)

private lemma next_eq {u v : ℕ → ℝ} (hu : StrictMono u) (hv : StrictMono v)
    (hsub : ∀ j, ∃ k, v k = u j) {a b j j' : ℕ} (hab : a < b) (ha : v a = u j) (hb : v b = u j')
    (hgap : ∀ k, a < k → k < b → ∀ i, u i ≠ v k) : j' = j + 1 := by
  have h1 : j < j' := hu.lt_iff_lt.1 (ha ▸ hb ▸ hv hab)
  obtain ⟨k', hk'⟩ := hsub (j + 1)
  have h2 : a < k' := hv.lt_iff_lt.1 (ha ▸ hk'.symm ▸ hu (Nat.lt_succ_self j))
  have h3 : b ≤ k' := by by_contra h; exact hgap k' h2 (by omega) (j + 1) hk'.symm
  have h4 : j' ≤ j + 1 := hu.le_iff_le.1 (hb ▸ hk' ▸ hv.monotone h3)
  omega

private lemma lift {u v : ℕ → ℝ} (hu : StrictMono u) (hv : StrictMono v)
    (hsub : ∀ j, ∃ k, v k = u j) {A j0 : ℕ} (h0 : v A = u j0) (w : ℕ)
    (hw : ∀ k, A < k → k ≤ A + w → ∃ j, u j = v k) : v (A + w) = u (j0 + w) := by
  induction w with
  | zero => simpa using h0
  | succ w ih =>
    obtain ⟨j, hj⟩ := hw (A + w + 1) (by omega) le_rfl
    have heq := next_eq hu hv hsub (Nat.lt_succ_self (A + w))
      (ih fun k h1 h2 => hw k h1 (by omega)) hj.symm (by omega)
    rw [← add_assoc, ← hj, heq, add_assoc]

private lemma rSpan_mod (a : ℕ → ℝ) {N : ℕ} (hN : 0 < N) (r i : ℕ) :
    rSpan a N r i = rSpan a N r (i % N) := by
  unfold rSpan
  have hi : i = i % N + i / N * N := by have := Nat.mod_add_div i N; rw [mul_comm] at this; omega
  conv_lhs => rw [hi, show i % N + i / N * N + r = i % N + r + i / N * N by ring]
  rw [unrolled_add_mul a hN, unrolled_add_mul a hN]; ring

private lemma minSpan_le_rSpan (a : ℕ → ℝ) {N : ℕ} (hN : 0 < N) (r i : ℕ) :
    minSpan a N r ≤ rSpan a N r i := by
  rw [rSpan_mod a hN]
  exact ciInf_le (Set.finite_range _).bddBelow (⟨i % N, Nat.mod_lt _ hN⟩ : Fin N)

private lemma rSpan_le_maxSpan (a : ℕ → ℝ) {N : ℕ} (hN : 0 < N) (r i : ℕ) :
    rSpan a N r i ≤ maxSpan a N r := by
  rw [rSpan_mod a hN]
  exact le_ciSup (Set.finite_range (fun j : Fin N => rSpan a N r j)).bddAbove (⟨i % N, Nat.mod_lt _ hN⟩ : Fin N)

private lemma minSpan_pos (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k))
    {N r : ℕ} (hN : 0 < N) (hr : 1 ≤ r) : 0 < minSpan a N r := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun j : Fin N => rSpan a N r j)
  rw [minSpan, ← hi, rSpan]
  linarith [unrolled_strictMono a ha hN (show (i : ℕ) < i + r by omega)]

private lemma le_N_maxSpan (a : ℕ → ℝ) {N : ℕ} (hN : 0 < N) (r : ℕ) :
    (r : ℝ) ≤ N * maxSpan a N r := by
  rw [← sum_rSpan a hN r]
  exact (Finset.sum_le_sum fun i _ => rSpan_le_maxSpan a hN r i).trans (by simp)

private lemma step (a : ℕ → ℝ) (ha : Function.Injective fun k => Int.fract (a k)) {n r : ℕ}
    (hr : 1 ≤ r) (hn : 2 * r ≤ n) :
    ((r : ℝ) + 1) * minSpan a (n + 1) r ≤ r * maxSpan a n r := by
  have hn0 : 0 < n := by omega
  have hn1 : 0 < n + 1 := by omega
  have hu := unrolled_strictMono a ha hn0
  have hv := unrolled_strictMono a ha hn1
  have hsub (j : ℕ) : ∃ k, unrolled a (n + 1) k = unrolled a n j := by
    obtain ⟨t, ht, m, hm⟩ := unrolled_mem a hn0 j
    obtain ⟨k, hk⟩ := mem_unrolled a (show t < n + 1 by omega) m
    exact ⟨k, hk.trans hm.symm⟩
  obtain ⟨K, hK⟩ := mem_unrolled a (Nat.lt_succ_self n) r
  have hKr : r ≤ K := by
    by_contra h
    have h1 : unrolled a (n + 1) K < K + 1 := by
      simp only [unrolled, dif_pos hn1]
      have : ((K / (n + 1) : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.div_le_self K (n + 1)
      have hlt1 : sortedPoint a (n + 1) ⟨K % (n + 1), Nat.mod_lt _ hn1⟩ < 1 := Int.fract_lt_one _
      linarith
    have h2 : (K : ℝ) + 1 ≤ r := by exact_mod_cast (show K + 1 ≤ r by omega)
    linarith [Int.fract_nonneg (a n)]
  set A := K - r
  have hAK : K = A + r := by omega
  have hnew (j : ℕ) (hj : unrolled a n j = unrolled a (n + 1) K) : False := by
    obtain ⟨t, ht, m, hm⟩ := unrolled_mem a hn0 j
    rw [hm, hK] at hj
    have hf := congrArg Int.fract hj
    simp only [Int.fract_add_natCast, Int.fract_fract] at hf
    have := ha hf; omega
  have hold (k : ℕ) (hk1 : A ≤ k) (hk2 : k ≤ A + 2 * r) (hkK : k ≠ K) :
      ∃ j, unrolled a n j = unrolled a (n + 1) k := by
    obtain ⟨t, ht, m, hm⟩ := unrolled_mem a hn1 k
    by_cases htn : t < n
    · obtain ⟨j, hj⟩ := mem_unrolled a htn m; exact ⟨j, hj.trans hm.symm⟩
    · exfalso; have htn' : t = n := by omega
      rw [htn'] at hm
      rcases le_or_gt r m with hmr | hmr
      · have e := unrolled_add_mul a hn1 K (m - r)
        rw [hK, Nat.cast_sub hmr] at e
        have heq := hv.injective (show unrolled a (n + 1) (K + (m - r) * (n + 1)) = unrolled a (n + 1) k by rw [e, hm]; ring)
        rcases Nat.eq_zero_or_pos (m - r) with h0 | h0
        · rw [h0] at heq; omega
        · have := Nat.le_mul_of_pos_left (n + 1) h0; omega
      · have e := unrolled_add_mul a hn1 k (r - m)
        rw [hm, Nat.cast_sub hmr.le] at e
        have heq := hv.injective (show unrolled a (n + 1) (k + (r - m) * (n + 1)) = unrolled a (n + 1) K by rw [e, hK]; ring)
        have := Nat.le_mul_of_pos_left (n + 1) (show 0 < r - m by omega); omega
  obtain ⟨j0, hj0⟩ := hold A le_rfl (by omega) (by omega)
  have h1 (w : ℕ) (hw : w ≤ r - 1) : unrolled a (n + 1) (A + w) = unrolled a n (j0 + w) :=
    lift hu hv hsub hj0.symm w fun k hk1 hk2 => hold k (by omega) (by omega) (by omega)
  have h2 : unrolled a (n + 1) (A + r + 1) = unrolled a n (j0 + r) := by
    obtain ⟨j', hj'⟩ := hold (A + r + 1) (by omega) (by omega) (by omega)
    have heq := next_eq hu hv hsub (show A + (r - 1) < A + r + 1 by omega)
      (h1 (r - 1) le_rfl) hj'.symm (fun k hk1 hk2 i hi => hnew i (by rwa [show K = k by omega]))
    rw [← hj', heq, show j0 + (r - 1) + 1 = j0 + r by omega]
  have h3 (w : ℕ) (hw : w ≤ r - 1) : unrolled a (n + 1) (A + r + 1 + w) = unrolled a n (j0 + r + w) :=
    lift hu hv hsub h2 w fun k hk1 hk2 => hold k (by omega) (by omega) (by omega)
  have hS : ∑ w ∈ Finset.range (r + 1), rSpan a (n + 1) r (A + w) =
      ∑ w ∈ Finset.range r, rSpan a n r (j0 + w) := by
    simp only [rSpan, Finset.sum_sub_distrib]
    have e1 : ∑ w ∈ Finset.range (r + 1), unrolled a (n + 1) (A + w + r) =
        ∑ w ∈ Finset.range r, unrolled a n (j0 + w + r) + unrolled a (n + 1) K := by
      rw [Finset.sum_range_succ']; congr 1
      · refine Finset.sum_congr rfl fun w hw => ?_
        rw [Finset.mem_range] at hw
        rw [show A + (w + 1) + r = A + r + 1 + w by ring, h3 w (by omega), show j0 + r + w = j0 + w + r by ring]
      · rw [hAK]; ring_nf
    have e2 : ∑ w ∈ Finset.range (r + 1), unrolled a (n + 1) (A + w) =
        ∑ w ∈ Finset.range r, unrolled a n (j0 + w) + unrolled a (n + 1) K := by
      rw [Finset.sum_range_succ]; congr 1
      · exact Finset.sum_congr rfl fun w hw => h1 w (by rw [Finset.mem_range] at hw; omega)
      · rw [hAK]
    rw [e1, e2]; ring
  have hlow : ((r : ℝ) + 1) * minSpan a (n + 1) r ≤ ∑ w ∈ Finset.range (r + 1), rSpan a (n + 1) r (A + w) := by
    simpa using Finset.sum_le_sum fun w (_ : w ∈ Finset.range (r + 1)) => minSpan_le_rSpan a hn1 r (A + w)
  have hup : ∑ w ∈ Finset.range r, rSpan a n r (j0 + w) ≤ r * maxSpan a n r := by
    simpa using Finset.sum_le_sum fun w (_ : w ∈ Finset.range r) => rSpan_le_maxSpan a hn0 r (j0 + w)
  linarith

end OMA1221

theorem OMA.solution : type_of% @Erdos1221.erdos_1221.variants.mu_ge := by
  intro r hr
  refine le_iInf₂ fun a ha => ?_
  by_contra hcon; push Not at hcon
  obtain ⟨x, hx1, hx2⟩ := exists_between hcon
  set c := x.toReal
  have hxc : x = ENNReal.ofReal c := (ENNReal.ofReal_toReal (ne_top_of_lt hx2)).symm
  rw [hxc] at hx1 hx2
  have hc1 : c < 1 + 1 / (r : ℝ) := (ENNReal.ofReal_lt_ofReal_iff'.mp hx2).1
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hx1)
  have hratio (n : ℕ) (hn : max n0 1 ≤ n) : maxSpan a n r < c * minSpan a n r := by
    have hnpos : 0 < n := by omega
    have hmpos := OMA1221.minSpan_pos a ha hnpos hr
    have h := hn0 n (by omega)
    rw [← ENNReal.ofReal_div_of_pos hmpos] at h
    exact (div_lt_iff₀ hmpos).1 (ENNReal.ofReal_lt_ofReal_iff'.mp h).1
  let n1 := max (max n0 1) (2 * r)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  let ρ : ℝ := c * r / (r + 1)
  have hρ0 : 0 ≤ ρ := div_nonneg (mul_nonneg ENNReal.toReal_nonneg hr0.le) (by positivity)
  have hρ1 : ρ < 1 := by
    rw [div_lt_one (by positivity)]
    have := mul_lt_mul_of_pos_right hc1 hr0
    have : (1 + 1 / (r : ℝ)) * r = r + 1 := by field_simp
    linarith
  have hiter (k : ℕ) : maxSpan a (n1 + k) r ≤ ρ ^ k * maxSpan a n1 r := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hratio (n1 + k + 1) (by omega)
      have h2 := OMA1221.step a ha hr (show 2 * r ≤ n1 + k by omega)
      have h3 : c * minSpan a (n1 + k + 1) r ≤ ρ * maxSpan a (n1 + k) r := by
        dsimp [ρ]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith [ENNReal.toReal_nonneg (a := x)]
      calc maxSpan a (n1 + (k + 1)) r = maxSpan a (n1 + k + 1) r := by rw [add_assoc]
        _ ≤ ρ * maxSpan a (n1 + k) r := by linarith
        _ ≤ ρ * (ρ ^ k * maxSpan a n1 r) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (k + 1) * maxSpan a n1 r := by ring
  have ht : Tendsto (fun k : ℕ => ((n1 : ℝ) + k) * ρ ^ k * maxSpan a n1 r) atTop (nhds 0) := by
    have h3 := (((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (n1 : ℝ)).add
      (tendsto_self_mul_const_pow_of_lt_one hρ0 hρ1)).mul_const (maxSpan a n1 r)
    simp only [mul_zero, zero_add, zero_mul] at h3
    exact h3.congr fun k => by ring
  obtain ⟨k, hk⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hr0))
  have h4 := hk k le_rfl
  have h5 := OMA1221.le_N_maxSpan a (show 0 < n1 + k by omega) r
  have h7 := mul_le_mul_of_nonneg_left (hiter k) (Nat.cast_nonneg (n1 + k))
  push_cast at h5 h7
  nlinarith
