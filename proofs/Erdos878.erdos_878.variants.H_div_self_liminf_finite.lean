import FormalConjectures.ErdosProblems.«878»
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset Filter Real

namespace OMA878

private lemma inv_sq_sum_le (T : Finset ℕ) {a : ℕ} (ha : 0 < a) (hT : ∀ n ∈ T, a ≤ n) :
    (∑ n ∈ T, 1 / (n : ℝ) ^ 2) ≤ 2 / (a : ℝ) := by
  let b := max a (T.sup id + 1)
  have hsub : T ⊆ Ico a b := fun n hn =>
    mem_Ico.mpr ⟨hT n hn, (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)).trans_le (le_max_right _ _)⟩
  have hs : (∑ n ∈ Ico a b, (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) = 1 / a - 1 / b := by
    rw [sum_Ico_eq_sub _ (le_max_left _ _), sum_range_sub', sum_range_sub']; ring
  calc ∑ n ∈ T, 1 / (n : ℝ) ^ 2
      ≤ ∑ n ∈ Ico a b, 1 / (n : ℝ) ^ 2 := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ n ∈ Ico a b, 2 * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := sum_le_sum fun n hn => by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast ha.trans_le (mem_Ico.mp hn).1
        push_cast; field_simp; nlinarith only [hn1]
    _ = 2 * (1 / (a : ℝ) - 1 / b) := by rw [← mul_sum, hs]
    _ ≤ 2 / (a : ℝ) := by rw [show 2 / (a : ℝ) = 2 * (1 / (a : ℝ)) by ring]; linarith [show (0 : ℝ) ≤ 1 / b by positivity]

private lemma weighted_prime_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, 1 / ((p : ℝ) * Real.log p)) ≤ 8 / Real.log 2 := by
  let J := P.image (Nat.log 2)
  have hJ (j : ℕ) (hj : j ∈ J) : 1 ≤ j := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    exact Nat.le_log_of_pow_le (by decide) (by simpa using (hP p hp).two_le)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hblk (j : ℕ) (hj : 0 < j) :
      (∑ p ∈ P.filter (Nat.log 2 · = j), 1 / ((p : ℝ) * Real.log p)) ≤
        (4 / Real.log 2) * (1 / (j : ℝ) ^ 2) := by
    let Q := P.filter (Nat.log 2 · = j)
    have hb : Q ⊆ (2 ^ (j + 1)).primesLE := fun p hp => by
      obtain ⟨hp', hlog⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨(hlog ▸ Nat.lt_pow_succ_log_self (b := 2) (by decide) p).le, hP p hp'⟩
    have hθ := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (j + 1) : ℕ) : ℝ)) (by positivity)
    rw [Chebyshev.theta_eq_sum_primesLE_log] at hθ
    let d : ℝ := 2 ^ j * ((j : ℝ) * Real.log 2) ^ 2
    have hd : 0 < d := by positivity
    calc ∑ p ∈ Q, 1 / ((p : ℝ) * Real.log p)
        ≤ ∑ p ∈ Q, Real.log p / d := sum_le_sum fun p hp => by
          obtain ⟨hpP, hlog⟩ := mem_filter.mp hp
          have hp' := hP p hpP
          have h₁ : (2 : ℝ) ^ j ≤ p := by exact_mod_cast hlog ▸ Nat.pow_log_le_self 2 hp'.ne_zero
          have h₂ : (j : ℝ) * Real.log 2 ≤ Real.log p := by
            simpa [Real.log_pow] using Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ j) h₁
          have hPlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp'.one_lt)
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
          rw [div_le_div_iff₀ (mul_pos hp0 hPlog) hd, one_mul]
          calc d ≤ p * (Real.log p) ^ 2 :=
                mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ 2) (by positivity) (by positivity)
            _ = Real.log p * ((p : ℝ) * Real.log p) := by ring
      _ = (∑ p ∈ Q, Real.log (p : ℝ)) / d := (sum_div ..).symm
      _ ≤ (Real.log 4 * ((2 ^ (j + 1) : ℕ) : ℝ)) / d :=
          div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg hb fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (Nat.one_lt_of_mem_primesLE hp).le)).trans hθ) hd.le
      _ = (4 / Real.log 2) * (1 / (j : ℝ) ^ 2) := by
          have h4 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
          have hj0 : (j : ℝ) ≠ 0 := by positivity
          dsimp [d]; push_cast; rw [pow_succ, h4]; field_simp; ring
  calc ∑ p ∈ P, 1 / ((p : ℝ) * Real.log p)
      = ∑ j ∈ J, ∑ p ∈ P.filter (Nat.log 2 · = j), 1 / ((p : ℝ) * Real.log p) :=
        (sum_fiberwise_of_maps_to (fun _ hp => mem_image_of_mem _ hp) _).symm
    _ ≤ ∑ j ∈ J, (4 / Real.log 2) * (1 / (j : ℝ) ^ 2) := sum_le_sum fun j hj => hblk j (hJ j hj)
    _ ≤ (4 / Real.log 2) * (2 / (1 : ℝ)) := by
        rw [← mul_sum]
        simpa only [Nat.cast_one] using mul_le_mul_of_nonneg_left
          (inv_sq_sum_le J (by decide) hJ) (by positivity)
    _ = 8 / Real.log 2 := by ring

private lemma one_prime_sum {p X : ℕ} (hp : p.Prime) :
    (∑ n ∈ (Icc 1 X).filter (p ∣ ·), (p : ℝ) ^ Nat.log p n / (n : ℝ) ^ 2) ≤
      2 * Real.log X * (1 / ((p : ℝ) * Real.log p)) := by
  let B := (Icc 1 X).filter (p ∣ ·)
  let J := Icc 1 (Nat.log p X)
  have hm (n : ℕ) (hn : n ∈ B) : Nat.log p n ∈ J := by
    obtain ⟨hn, hpn⟩ := mem_filter.mp hn; obtain ⟨hn0, hnX⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨Nat.le_log_of_pow_le hp.one_lt (by simpa using Nat.le_of_dvd hn0 hpn), Nat.log_monotone hnX⟩
  have hblk (k : ℕ) (hk : 0 < k) :
      (∑ n ∈ B.filter (Nat.log p · = k), (p : ℝ) ^ Nat.log p n / (n : ℝ) ^ 2) ≤ 2 / p := by
    let Q := B.filter (Nat.log p · = k)
    let T := Q.image (· / p)
    have hQ (n : ℕ) (hn : n ∈ Q) : 0 < n ∧ p ∣ n ∧ Nat.log p n = k := by
      obtain ⟨hn, hnk⟩ := mem_filter.mp hn; obtain ⟨hn', hpn⟩ := mem_filter.mp hn
      exact ⟨(mem_Icc.mp hn').1, hpn, hnk⟩
    have hinj : Set.InjOn (· / p) (Q : Set ℕ) := fun n hn m hm heq =>
      (Nat.div_mul_cancel (hQ n (mem_coe.mp hn)).2.1).symm.trans
        ((congrArg (· * p) heq).trans (Nat.div_mul_cancel (hQ m (mem_coe.mp hm)).2.1))
    have hT (m : ℕ) (hm : m ∈ T) : p ^ (k - 1) ≤ m := by
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm; obtain ⟨hn0, _, hnk⟩ := hQ n hn
      have hn' := Nat.pow_log_le_self p hn0.ne'
      rw [hnk, ← Nat.sub_add_cancel hk, pow_succ] at hn'
      exact (Nat.le_div_iff_mul_le hp.pos).mpr hn'
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hpk : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
    calc ∑ n ∈ Q, (p : ℝ) ^ Nat.log p n / (n : ℝ) ^ 2
        = ((p : ℝ) ^ (k - 1) / p) * ∑ m ∈ T, 1 / (m : ℝ) ^ 2 := by
          rw [mul_sum, sum_image hinj]
          refine sum_congr rfl fun n hn => ?_
          obtain ⟨hn0, hnp, hnk⟩ := hQ n hn
          have hn' : (((n / p : ℕ) : ℝ)) * p = n := by exact_mod_cast Nat.div_mul_cancel hnp
          have hm0 : ((n / p : ℕ) : ℝ) ≠ 0 := by
            intro h; have h0 : n / p = 0 := by exact_mod_cast h
            have hd := Nat.div_mul_cancel hnp; rw [h0, zero_mul] at hd; omega
          rw [hnk, hpk, ← hn']; field_simp
      _ ≤ ((p : ℝ) ^ (k - 1) / p) * (2 / ((p ^ (k - 1) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (inv_sq_sum_le T (Nat.pow_pos hp.pos) hT) (by positivity)
      _ = 2 / p := by push_cast; field_simp
  have hL : (Nat.log p X : ℝ) * Real.log p ≤ Real.log X := by
    rcases eq_or_ne X 0 with rfl | hX
    · simp
    · have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      simpa [Real.log_pow] using Real.log_le_log (by positivity : 0 < (p : ℝ) ^ Nat.log p X)
        (by exact_mod_cast Nat.pow_log_le_self p hX)
  have hpl : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  calc ∑ n ∈ B, (p : ℝ) ^ Nat.log p n / (n : ℝ) ^ 2
      = ∑ k ∈ J, ∑ n ∈ B.filter (Nat.log p · = k), (p : ℝ) ^ Nat.log p n / (n : ℝ) ^ 2 :=
        (sum_fiberwise_of_maps_to hm _).symm
    _ ≤ ∑ _ ∈ J, 2 / (p : ℝ) := sum_le_sum fun k hk => hblk k (mem_Icc.mp hk).1
    _ = (Nat.log p X : ℝ) * (2 / p) := by simp [J, Nat.card_Icc, nsmul_eq_mul]
    _ ≤ (Real.log X / Real.log p) * (2 / p) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ hpl).mpr hL) (by positivity)
    _ = _ := by ring

private lemma H_weighted (X : ℕ) :
    (∑ x ∈ Icc 1 X, Erdos878.H x / (x : ℝ) ^ 2) ≤ 4 * (8 / Real.log 2) * Real.log X := by
  let I := Icc 1 X
  let P := X.primesLE
  have hf : (∑ n ∈ I, (Erdos878.f n : ℝ) / (n : ℝ) ^ 2) ≤ 2 * Real.log X * (8 / Real.log 2) := by
    let t (p n : ℕ) : ℝ := if p ∣ n then (p : ℝ) ^ Nat.log p n / (n : ℝ) ^ 2 else 0
    have ht (n : ℕ) (hn : n ∈ I) : (Erdos878.f n : ℝ) / (n : ℝ) ^ 2 = ∑ p ∈ P, t p n := by
      have hp : n.primeFactors = P.filter (· ∣ n) := by
        ext p; obtain ⟨hn0, hnX⟩ := mem_Icc.mp hn
        simp only [Nat.mem_primeFactors, mem_filter, P, Nat.mem_primesLE]
        exact ⟨fun ⟨hp, hpn, _⟩ => ⟨⟨(Nat.le_of_dvd hn0 hpn).trans hnX, hp⟩, hpn⟩,
          fun ⟨⟨_, hp⟩, hpn⟩ => ⟨hp, hpn, by omega⟩⟩
      rw [Erdos878.f, Nat.cast_sum, sum_div, hp, sum_filter]; simp [t, Nat.cast_pow]
    calc ∑ n ∈ I, (Erdos878.f n : ℝ) / (n : ℝ) ^ 2
        = ∑ p ∈ P, ∑ n ∈ I, t p n := (sum_congr rfl ht).trans sum_comm
      _ ≤ ∑ p ∈ P, 2 * Real.log X * (1 / ((p : ℝ) * Real.log p)) := sum_le_sum fun p hp => by
          dsimp [t]; rw [← sum_filter]; exact one_prime_sum (Nat.prime_of_mem_primesLE hp)
      _ ≤ 2 * Real.log X * (8 / Real.log 2) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (weighted_prime_bound P fun _ => Nat.prime_of_mem_primesLE) (by positivity)
  let u (x n : ℕ) : ℝ := if n < x then ((Erdos878.f n : ℝ) / n) * (1 / (x : ℝ) ^ 2) else 0
  have hu (x : ℕ) (hx : x ∈ I) : Erdos878.H x / (x : ℝ) ^ 2 = ∑ n ∈ I, u x n := by
    have hI : I.filter (· < x) = Ico 1 x := by
      ext n; have := (mem_Icc.mp hx).2; simp only [I, mem_filter, mem_Icc, mem_Ico]; omega
    rw [Erdos878.H, sum_div]; dsimp [u]; rw [← sum_filter, hI]; exact sum_congr rfl fun _ _ => by ring
  calc ∑ x ∈ I, Erdos878.H x / (x : ℝ) ^ 2
      = ∑ n ∈ I, ∑ x ∈ I, u x n := (sum_congr rfl hu).trans sum_comm
    _ ≤ ∑ n ∈ I, 2 * ((Erdos878.f n : ℝ) / (n : ℝ) ^ 2) := sum_le_sum fun n hn => by
        dsimp [u]; rw [← sum_filter, ← mul_sum]
        calc ((Erdos878.f n : ℝ) / n) * ∑ x ∈ I.filter (n < ·), 1 / (x : ℝ) ^ 2
            ≤ ((Erdos878.f n : ℝ) / n) * (2 / n) := mul_le_mul_of_nonneg_left
              (inv_sq_sum_le _ (mem_Icc.mp hn).1 fun _ hx => (mem_filter.mp hx).2.le) (by positivity)
          _ = _ := by ring
    _ ≤ 2 * (2 * Real.log X * (8 / Real.log 2)) := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hf (by norm_num)
    _ = _ := by ring

end OMA878

theorem OMA.solution : type_of% @Erdos878.erdos_878.variants.H_div_self_liminf_finite := by
  let C := 4 * (8 / Real.log 2) + 1
  refine ⟨C, ?_⟩
  by_contra h
  obtain ⟨M, hM⟩ := eventually_atTop.mp (not_frequently.mp h)
  let K := C * ∑ x ∈ Ico 1 M, 1 / (x : ℝ)
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop K)
  let N := max (max M X) 1
  have hMN : M ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hNK : K < Real.log (N : ℝ) := hX N ((le_max_right _ _).trans (le_max_left _ _))
  let T := (Icc 1 N).filter (M ≤ ·)
  have ht : (∑ x ∈ T, 1 / (x : ℝ)) + ∑ x ∈ Ico 1 M, 1 / (x : ℝ) = ∑ x ∈ Icc 1 N, 1 / (x : ℝ) := by
    classical
    have hs : (Icc 1 N).filter (¬M ≤ ·) = Ico 1 M := by
      ext x; simp only [mem_filter, mem_Icc, mem_Ico]; omega
    rw [← hs, show T = (Icc 1 N).filter (M ≤ ·) by rfl, sum_filter_add_sum_filter_not]
  have harm : Real.log (N : ℝ) ≤ ∑ x ∈ Icc 1 N, 1 / (x : ℝ) := by
    have h1 := log_add_one_le_harmonic N
    rw [harmonic_eq_sum_Icc] at h1; push_cast at h1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (le_max_right (max M X) 1)
    exact (Real.log_le_log hN0 (show (N : ℝ) ≤ N + 1 by linarith)).trans (by simpa [one_div] using h1)
  have htot : C * ∑ x ∈ Icc 1 N, 1 / (x : ℝ) ≤ 4 * (8 / Real.log 2) * Real.log N + K := by
    rw [← ht, mul_add]
    refine add_le_add ?_ le_rfl
    rw [mul_sum]
    refine (sum_le_sum fun x hx => ?_).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by unfold Erdos878.H; positivity).trans
        (OMA878.H_weighted N))
    have hx0 : (0 : ℝ) < x := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hx).1).1
    have hlt : C < Erdos878.H x / x := lt_of_not_ge (hM x (mem_filter.mp hx).2)
    exact (le_div_iff₀ (by positivity)).mpr <|
      (show C * (1 / (x : ℝ)) * (x : ℝ) ^ 2 = C * x by field_simp).trans_le ((le_div_iff₀ hx0).mp hlt.le)
  have hbound := (mul_le_mul_of_nonneg_left harm (by dsimp [C]; positivity)).trans htot
  dsimp [C] at hbound; linarith
