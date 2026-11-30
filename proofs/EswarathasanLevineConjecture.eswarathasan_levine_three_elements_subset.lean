import FormalConjectures.Wikipedia.EswarathasanLevineConjecture
import Mathlib.FieldTheory.Finite.Basic

namespace EL3
open EswarathasanLevineConjecture

private def PD (p k : ℕ) (q : ℚ) : Prop := ∃ N D : ℕ, ¬p ∣ D ∧ p ^ k ∣ N ∧ q = N / D

private lemma pd_add {p k : ℕ} (hp : p.Prime) {q1 q2 : ℚ} (h1 : PD p k q1) (h2 : PD p k q2) : PD p k (q1 + q2) := by
  rcases h1 with ⟨N1, D1, hD1, hN1, rfl⟩; rcases h2 with ⟨N2, D2, hD2, hN2, rfl⟩
  have h1' : (D1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h => hD1 (h ▸ dvd_zero p)
  have h2' : (D2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h => hD2 (h ▸ dvd_zero p)
  exact ⟨N1 * D2 + N2 * D1, D1 * D2, fun h => (hp.dvd_mul.mp h).elim hD1 hD2,
    dvd_add (dvd_mul_of_dvd_left hN1 D2) (dvd_mul_of_dvd_left hN2 D1), by push_cast; field_simp⟩

private lemma pd_sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PD p k (f i)) :
    PD p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, hp.not_dvd_one, dvd_zero _, by simp⟩
  | @insert a s ha ih => rw [Finset.sum_insert ha]; exact pd_add hp (hf a (Finset.mem_insert_self ..)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma pd_num {p : ℕ} (hp : p.Prime) {q : ℚ} (h : PD p 1 q) : (p : ℤ) ∣ q.num := by
  rcases h with ⟨N, D, hD, hN, hq⟩
  have hD0 : D ≠ 0 := fun h0 => hD (h0 ▸ dvd_zero p)
  have hmz : q.num * (D : ℤ) = (N : ℤ) * q.den := by
    exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz) (Nat.cast_ne_zero.mpr hD0)).mp (q.num_div_den.trans hq)
  have hpm : (p : ℤ) ∣ q.num * D := hmz ▸ dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (by simpa using hN)) _
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpm).resolve_right fun h => hD (Int.ofNat_dvd.mp h)

private lemma inv_sum {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : p.Prime) (s : Finset ι) (b : ι → ℕ) (hb : ∀ i ∈ s, ¬p ∣ b i) :
    ∃ N D : ℕ, ¬p ∣ D ∧ (∑ i ∈ s, ((b i : ℕ) : ℚ)⁻¹) = N / D ∧ (N : ZMod p) = D * ∑ i ∈ s, ((b i : ℕ) : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨∑ i ∈ s, ∏ j ∈ s.erase i, b j, ∏ i ∈ s, b i,
    fun h => by rcases (hp.prime.dvd_finsetProd_iff _).mp h with ⟨i, hi, hbi⟩; exact hb i hi hbi, ?_, ?_⟩
  · have hD0 : (∏ i ∈ s, b i : ℕ) ≠ 0 := fun h0 => by rcases Finset.prod_eq_zero_iff.mp h0 with ⟨i, hi, hbi⟩; exact hb i hi (hbi ▸ dvd_zero p)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr hD0), Finset.sum_mul]; push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hbi0 : (b i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 => hb i hi (h0 ▸ dvd_zero p)
    rw [← Finset.mul_prod_erase s (fun j => (b j : ℚ)) hi, inv_mul_cancel_left₀ hbi0]
  · rw [Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hbi0 : ((b i : ℕ) : ZMod p) ≠ 0 := fun h0 => hb i hi ((ZMod.natCast_eq_zero_iff (b i) p).mp h0)
    rw [← Finset.mul_prod_erase s (fun j => ((b j : ℕ) : ZMod p)) hi, mul_comm ((b i : ℕ) : ZMod p), mul_assoc, mul_inv_cancel₀ hbi0, mul_one]

private lemma sum_Ico_zm {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p) (hf0 : f 0 = 0) :
    ∑ r ∈ Finset.Ico 1 p, f (r : ZMod p) = ∑ x : ZMod p, f x := by
  have hp : p.Prime := Fact.out
  have hr : ∑ r ∈ Finset.range p, f (r : ZMod p) = ∑ x : ZMod p, f x :=
    Finset.sum_nbij (fun r : ℕ => (r : ZMod p)) (fun _ _ => Finset.mem_univ _)
      (fun r1 h1 r2 h2 he => by have hv := congrArg ZMod.val he; rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp h1), ZMod.val_natCast_of_lt (Finset.mem_range.mp h2)] at hv)
      (fun x _ => ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩) (fun _ _ => rfl)
  rw [← hr, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp.pos]; simp [hf0]

private lemma zm_inv_pow {p k : ℕ} [Fact p.Prime] (hk : k < p - 1) : ∑ x : ZMod p, (x ^ k)⁻¹ = 0 := by
  simpa [Equiv.inv, inv_pow] using (Equiv.sum_comp (Equiv.inv (ZMod p)) (· ^ k)).trans
    (FiniteField.sum_pow_lt_card_sub_one (ZMod p) k (by simp only [ZMod.card]; omega))

private def blk (p j : ℕ) : ℚ := ∑ r ∈ Finset.Ico 1 p, ((j * p + r : ℕ) : ℚ)⁻¹

private lemma pd_blk {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (j : ℕ) : PD p 1 (blk p j) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨N, D, hD, hEq, hZ⟩ := inv_sum hp (Finset.Ico 1 p) (fun r => j * p + r) fun r hr h => by
    rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩
    exact absurd (Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_left p j)).mp h)) (by omega)
  have hsz : ∑ r ∈ Finset.Ico 1 p, ((j * p + r : ℕ) : ZMod p)⁻¹ = 0 := by
    rw [Finset.sum_congr rfl (g := fun r => ((r : ℕ) : ZMod p)⁻¹) fun r _ => by simp, sum_Ico_zm (·⁻¹) inv_zero]
    simpa using zm_inv_pow (p := p) (k := 1) (by omega)
  rw [hsz, mul_zero] at hZ
  exact ⟨N, D, hD, by simpa using (ZMod.natCast_eq_zero_iff N p).mp hZ, hEq⟩

private lemma harm_add (a b : ℕ) : harmonic (a + b) = harmonic a + ∑ r ∈ Finset.Ico 1 (b + 1), ((a + r : ℕ) : ℚ)⁻¹ := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, harmonic_succ, ih, Finset.sum_Ico_succ_top (a := 1) (b := b + 1) (by omega)]; push_cast; ring

private lemma harm_mul {p : ℕ} (hp : p.Prime) (m : ℕ) : harmonic (m * p) = harmonic m / p + ∑ j ∈ Finset.range m, blk p j := by
  induction m with
  | zero => simp [harmonic]
  | succ m ih =>
    rw [add_mul, one_mul, harm_add, ih, Finset.sum_Ico_succ_top hp.pos, Finset.sum_range_succ, harmonic_succ, add_div]
    change harmonic m / p + ∑ j ∈ Finset.range m, blk p j + (blk p m + ((m * p + p : ℕ) : ℚ)⁻¹) = _
    rw [show ((m * p + p : ℕ) : ℚ)⁻¹ = ((m + 1 : ℕ) : ℚ)⁻¹ / p by rw [show m * p + p = (m + 1) * p by ring, Nat.cast_mul, mul_inv, div_eq_mul_inv]]
    ring

private lemma pd2_harm {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : PD p 2 (harmonic (p - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hrev : ∑ r ∈ Finset.Ico 1 p, ((p - r : ℕ) : ℚ)⁻¹ = ∑ r ∈ Finset.Ico 1 p, (r : ℚ)⁻¹ :=
    Finset.sum_nbij (p - ·) (fun r hr => by rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun r1 h1 r2 h2 he => by dsimp only at he; rcases Finset.mem_Ico.mp h1 with ⟨_, a1⟩; rcases Finset.mem_Ico.mp h2 with ⟨_, a2⟩; omega)
      (fun r hr => by rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩; exact ⟨p - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩)
      (fun _ _ => rfl)
  have hpair : (2 : ℚ) * harmonic (p - 1) = p * ∑ r ∈ Finset.Ico 1 p, ((r * (p - r) : ℕ) : ℚ)⁻¹ := by
    have h0 : harmonic (p - 1) = ∑ r ∈ Finset.Ico 1 p, (r : ℚ)⁻¹ := by
      have := harm_add 0 (p - 1); simpa [harmonic, Nat.sub_add_cancel hp.pos] using this
    rw [h0, show (2 : ℚ) * ∑ r ∈ Finset.Ico 1 p, (r : ℚ)⁻¹ = ∑ r ∈ Finset.Ico 1 p, ((r : ℚ)⁻¹ + ((p - r : ℕ) : ℚ)⁻¹) by rw [Finset.sum_add_distrib, hrev]; ring, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩
    have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpr0 : ((p - r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : (r : ℚ) + ((p - r : ℕ) : ℚ) = p := by exact_mod_cast Nat.add_sub_of_le (by omega : r ≤ p)
    rw [Nat.cast_mul]; field_simp; linarith
  obtain ⟨N, D, hD, hEq, hZ⟩ := inv_sum hp (Finset.Ico 1 p) (fun r => r * (p - r)) fun r hr h => by
    rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩
    rcases hp.dvd_mul.mp h with h' | h' <;> exact absurd (Nat.le_of_dvd (by omega) h') (by omega)
  have hsz : ∑ r ∈ Finset.Ico 1 p, ((r * (p - r) : ℕ) : ZMod p)⁻¹ = 0 := by
    have hs : ∑ r ∈ Finset.Ico 1 p, ((r * (p - r) : ℕ) : ZMod p)⁻¹ = -∑ r ∈ Finset.Ico 1 p, (((r : ℕ) : ZMod p) ^ 2)⁻¹ := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r hr => ?_
      rcases Finset.mem_Ico.mp hr with ⟨_, h2⟩
      rw [show ((r * (p - r) : ℕ) : ZMod p) = -(((r : ℕ) : ZMod p) ^ 2) by rw [Nat.cast_mul, Nat.cast_sub (by omega : r ≤ p), ZMod.natCast_self]; ring, inv_neg]
    rw [hs, sum_Ico_zm (fun x : ZMod p => (x ^ 2)⁻¹) (by simp), zm_inv_pow (by omega), neg_zero]
  rw [hsz, mul_zero] at hZ
  obtain ⟨M, rfl⟩ := (ZMod.natCast_eq_zero_iff N p).mp hZ
  have hp2 : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  refine ⟨p * (p * M), 2 * D, fun h => (hp.dvd_mul.mp h).elim hp2 hD, ⟨M, by ring⟩, ?_⟩
  rw [hEq] at hpair; push_cast at hpair ⊢
  linarith [show ((p : ℚ) * (p * M)) / ((2 : ℚ) * D) = ((p : ℚ) * ((p * M : ℚ) / D)) / 2 by ring,
    show harmonic (p - 1) = ((2 : ℚ) * harmonic (p - 1)) / 2 by ring]

end EL3

open EswarathasanLevineConjecture EL3 in
theorem OMA.solution : type_of% @EswarathasanLevineConjecture.eswarathasan_levine_three_elements_subset := by
  intro p hp hp5 n hn
  have hwol := pd2_harm hp hp5
  have hp2 : p + 1 ≤ p ^ 2 := by nlinarith
  have hmul : (p - 1) * p = p ^ 2 - p := by have : 1 ≤ p := hp.pos; zify [this, show p ≤ p ^ 2 by omega]; ring
  have hp2p : PD p 1 (harmonic (p ^ 2 - p)) := by
    rw [← hmul, harm_mul hp (p - 1)]
    refine pd_add hp (by rcases hwol with ⟨_, D, hD, ⟨M, rfl⟩, hq⟩; have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero; exact ⟨p * M, D, hD, by simp [pow_one], by rw [hq]; push_cast; field_simp⟩)
      (pd_sum hp (Finset.range (p - 1)) (blk p) fun j _ => pd_blk hp hp5 j)
  rcases hn with rfl | rfl | rfl
  · exact ⟨by omega, pd_num hp (by rcases hwol with ⟨N, D, hD, hN, hq⟩; exact ⟨N, D, hD, dvd_trans (by simp [pow_two]) hN, hq⟩)⟩
  · exact ⟨by omega, pd_num hp hp2p⟩
  · refine ⟨by omega, pd_num hp ?_⟩
    rw [show harmonic (p ^ 2 - 1) = harmonic (p ^ 2 - p) + blk p (p - 1) by rw [show p ^ 2 - 1 = (p ^ 2 - p) + (p - 1) by omega, harm_add, Nat.sub_add_cancel hp.pos, ← hmul]; rfl]
    exact pd_add hp hp2p (pd_blk hp hp5 (p - 1))
