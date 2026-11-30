import FormalConjectures.Wikipedia.AgohGiuga

namespace AG8
open AgohGiuga
open scoped Nat

private lemma sum_zmod {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (p - 1 ∣ k → ∑ r ∈ Finset.range p, (r : ZMod p) ^ k = -1) ∧
    (¬(p - 1) ∣ k → ∑ r ∈ Finset.range p, (r : ZMod p) ^ k = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun ⟨c, hc⟩ => ?_, fun hnd => ?_⟩
  · rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp.pos, Nat.cast_zero, zero_pow hk.ne', zero_add]
    have ho : ∑ r ∈ Finset.Ico 1 p, (r : ZMod p) ^ k = ∑ _r ∈ Finset.Ico 1 p, (1 : ZMod p) :=
      Finset.sum_congr rfl fun r hr => by
        rcases Finset.mem_Ico.mp hr with ⟨hr1, hrp⟩
        have hne : (r : ZMod p) ≠ 0 := fun h0 => absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff r p).mp h0)) (by omega)
        rw [hc, pow_mul, ZMod.pow_card_sub_one_eq_one hne, one_pow]
    rw [ho, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hp.pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
  · have hrg : ∑ r ∈ Finset.range p, (r : ZMod p) ^ k = ∑ x : ZMod p, x ^ k :=
      Finset.sum_nbij (fun r : ℕ => (r : ZMod p)) (fun _ _ => Finset.mem_univ _)
        (fun r1 h1 r2 h2 he => by have hv := congrArg ZMod.val he; rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp h1), ZMod.val_natCast_of_lt (Finset.mem_range.mp h2)] at hv)
        (fun x _ => ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩) (fun _ _ => rfl)
    rw [hrg]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hne : (g : ZMod p) ^ k ≠ 1 := fun h1 => hnd (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h1)))
    have hbij : ∑ x : ZMod p, ((g : ZMod p) * x) ^ k = ∑ x : ZMod p, x ^ k := Equiv.sum_comp (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) (· ^ k)
    have hfac : ∑ x : ZMod p, ((g : ZMod p) * x) ^ k = (g : ZMod p) ^ k * ∑ x : ZMod p, x ^ k := by simp_rw [mul_pow, ← Finset.mul_sum]
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, ← hfac, hbij, sub_self])).resolve_left (sub_ne_zero.mpr hne)

end AG8

open AgohGiuga AG8
open scoped Nat in
theorem OMA.solution : type_of% @AgohGiuga.agoh_giuga.variants.le_primeFactors_card_of_isStrongGiuga := by
  intro a ⟨ha, hdvd⟩
  have ha1 : 1 < a := ha.1; have ha0 : a ≠ 0 := (by omega); have hk : 0 < a - 1 := by omega
  have hblk (q d : ℕ) : ((∑ i ∈ Finset.range (q * d), i ^ (a - 1) : ℕ) : ZMod d) = (q : ZMod d) * ∑ r ∈ Finset.range d, (r : ZMod d) ^ (a - 1) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [add_mul, one_mul, Finset.sum_range_add, Nat.cast_add, ih]
      rw [show ((∑ r ∈ Finset.range d, (q * d + r) ^ (a - 1) : ℕ) : ZMod d) = ∑ r ∈ Finset.range d, (r : ZMod d) ^ (a - 1) by push_cast; exact Finset.sum_congr rfl fun _ _ => by simp]
      push_cast; ring
  have hall (p : ℕ) (hp_mem : p ∈ a.primeFactors) : (p - 1) ∣ (a - 1) ∧ p ∣ a / p - 1 := by
    have hp := Nat.prime_of_mem_primeFactors hp_mem; have : Fact p.Prime := ⟨hp⟩
    have hpa := Nat.dvd_of_mem_primeFactors hp_mem
    have hge1 : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpa) hp.pos
    have hpd : p ∣ 1 + ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) := dvd_trans hpa hdvd
    have hrg : ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) = ∑ i ∈ Finset.range a, i ^ (a - 1) := by
      rw [show Finset.range a = insert 0 (Finset.Ioo 0 a) by ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega,
        Finset.sum_insert (by simp), zero_pow hk.ne', zero_add]
    rw [hrg, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one] at hpd
    have hsm := hblk (a / p) p; rw [Nat.div_mul_cancel hpa] at hsm; rw [hsm] at hpd
    by_cases h1 : p - 1 ∣ a - 1
    · rw [(sum_zmod hp hk).1 h1, mul_neg_one] at hpd
      refine ⟨h1, (ZMod.natCast_eq_zero_iff (a / p - 1) p).mp ?_⟩
      rw [Nat.cast_sub hge1, Nat.cast_one]; linear_combination -hpd
    · rw [(sum_zmod hp hk).2 h1, mul_zero, add_zero] at hpd; exact absurd hpd one_ne_zero
  have hsq : Squarefree a := Nat.squarefree_iff_prime_squarefree.mpr fun p hp ⟨k, hk'⟩ => by
    have hpa : p ∣ a := ⟨p * k, by rw [hk']; ring⟩
    have hd1 := (hall p (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩)).2
    have hdiv : a / p = p * k := by rw [hk', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    have hge1 : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpa) hp.pos
    exact hp.not_dvd_one ((Nat.dvd_add_right hd1).mp (by rw [Nat.sub_add_cancel hge1, hdiv]; exact dvd_mul_right p k))
  have h2not : 2 ∉ a.primeFactors := fun h2 => by
    have h2a := Nat.dvd_of_mem_primeFactors h2
    have hf : a.primeFactors = {2} := by
      ext p; simp only [Finset.mem_singleton]
      exact ⟨fun hp => by_contra fun hne => by
        have hp' := Nat.prime_of_mem_primeFactors hp
        have := (even_iff_two_dvd.mp (hp'.even_sub_one hne)).trans (hall p hp).1; omega, fun e => e ▸ h2⟩
    have hpr := Nat.prod_primeFactors_of_squarefree hsq; rw [hf] at hpr
    exact ha.2 ((by simpa using hpr.symm : a = 2) ▸ Nat.prime_two)
  set S : ℕ := ∑ p ∈ a.primeFactors, a / p
  have hS2 : 2 ≤ S := by
    have hmf := Nat.minFac_prime (by omega : a ≠ 1)
    have hlt := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ a)).mp ha.2
    have hmem : a.minFac ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hmf, Nat.minFac_dvd a, ha0⟩
    have hq : 2 ≤ a / a.minFac := by have := Nat.div_mul_cancel (Nat.minFac_dvd a); nlinarith
    exact hq.trans (Finset.single_le_sum (f := (a / ·)) (fun _ _ => Nat.zero_le _) hmem)
  have haS : a ∣ S - 1 := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.prod_primeFactors_dvd_iff (by omega)]
    intro p hp; refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, ?_, by omega⟩
    have hge1 : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) (Nat.prime_of_mem_primeFactors hp).pos
    have hsp : S = a / p + ∑ q ∈ a.primeFactors.erase p, a / q := (Finset.add_sum_erase a.primeFactors (a / ·) hp).symm
    have her : p ∣ ∑ q ∈ a.primeFactors.erase p, a / q := Finset.dvd_sum fun q hq => by
      rcases Finset.mem_erase.mp hq with ⟨hqp, hqm⟩
      have hcop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hqm)).mpr hqp.symm
      exact hcop.dvd_of_dvd_mul_right (by rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hqm)]; exact Nat.dvd_of_mem_primeFactors hp)
    rw [show S - 1 = (a / p - 1) + ∑ q ∈ a.primeFactors.erase p, a / q by omega, Nat.dvd_add_left her]
    exact (hall p hp).2
  have hgt : (1 : ℚ) < ∑ p ∈ a.primeFactors, (1 / p : ℚ) := by
    have hle : a ≤ S - 1 := Nat.le_of_dvd (by omega) haS
    have hmul : (a : ℚ) * ∑ p ∈ a.primeFactors, (1 / p : ℚ) = S := by
      rw [Finset.mul_sum]; push_cast [S]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      rw [mul_one_div, div_eq_iff hp0]; exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)).symm
    have hltq : (a : ℚ) < S := by exact_mod_cast (by omega : a < S)
    nlinarith [show (0 : ℚ) < a by exact_mod_cast (by omega : 0 < a)]
  by_contra! hcard
  let small : Finset ℕ := {3, 5, 7, 11, 13, 17, 19}
  have hsm : ∀ p : Fin 23, p.1.Prime → p.1 ≠ 2 → p.1 ∈ small := by decide
  have hcorr : ∑ p ∈ a.primeFactors.filter (· ∈ small), ((1 : ℚ) / p - 1 / 23) ≤ ∑ p ∈ small, ((1 : ℚ) / p - 1 / 23) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun _ hp => (Finset.mem_filter.mp hp).2) fun p hp _ => by
      simp only [small, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hlt1 : ∑ p ∈ a.primeFactors, (1 / p : ℚ) < 1 := by
    calc ∑ p ∈ a.primeFactors, (1 / p : ℚ) ≤ ∑ p ∈ a.primeFactors, ((1 / 23 : ℚ) + if p ∈ small then (1 : ℚ) / p - 1 / 23 else 0) :=
          Finset.sum_le_sum fun p hp => by
            by_cases h : p ∈ small
            · simp only [h, if_true]; linarith
            · simp only [h, if_false, add_zero]
              have hge : 23 ≤ p := by by_contra! hl; exact h (hsm ⟨p, hl⟩ (Nat.prime_of_mem_primeFactors hp) fun e => h2not (e ▸ hp))
              exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge)
      _ = (a.primeFactors.card : ℚ) * (1 / 23) + ∑ p ∈ a.primeFactors.filter (· ∈ small), ((1 : ℚ) / p - 1 / 23) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_filter]
      _ ≤ 8 * (1 / 23) + ∑ p ∈ small, ((1 : ℚ) / p - 1 / 23) := add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast (show a.primeFactors.card ≤ 8 by omega)) (by norm_num)) hcorr
      _ < 1 := by norm_num [small, Finset.sum_insert]
  linarith
