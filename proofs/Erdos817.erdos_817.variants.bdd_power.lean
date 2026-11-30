import FormalConjectures.ErdosProblems.«817»

namespace E817
open Filter

private lemma pow4 (δ : ℕ → ℤ) (hδ : ∀ i, -2 ≤ δ i ∧ δ i ≤ 2) :
    ∀ n, ∑ i ∈ Finset.range n, δ i * 4 ^ i = 0 → ∀ i < n, δ i = 0 := by
  have bd (n : ℕ) : 3 * |∑ i ∈ Finset.range n, δ i * 4 ^ i| ≤ 2 * 4 ^ n - 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h1 := abs_add_le (∑ i ∈ Finset.range n, δ i * 4 ^ i) (δ n * 4 ^ n)
      have h2 : |δ n * 4 ^ n| ≤ 2 * 4 ^ n := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 4 ^ n)]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hδ n], by linarith [hδ n]⟩) (by positivity)
      linarith
  intro n; induction n with
  | zero => intro _ _ hi; omega
  | succ n ih =>
    intro h0 i hi; rw [Finset.sum_range_succ] at h0
    have hn : δ n = 0 := by
      by_contra hne
      have h1 : 4 ^ n ≤ |δ n * 4 ^ n| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 4 ^ n)]
        nlinarith [Int.one_le_abs hne, show (0 : ℤ) < 4 ^ n by positivity]
      have h2 : |∑ j ∈ Finset.range n, δ j * 4 ^ j| = |δ n * 4 ^ n| := by
        rw [show ∑ j ∈ Finset.range n, δ j * 4 ^ j = -(δ n * 4 ^ n) by linarith, abs_neg]
      linarith [bd n, show (0 : ℤ) < 4 ^ n by positivity]
    rw [hn, zero_mul, add_zero] at h0
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih h0 i hi
    · exact hn

private lemma key (A : Finset ℕ) (hpos : ∀ a ∈ A, 1 ≤ a)
    (hfree : ∀ X Y Z : Finset A, (∑ a ∈ X, ((a : ℕ) : ℤ)) + ∑ a ∈ Z, ((a : ℕ) : ℤ) = 2 * ∑ a ∈ Y, ((a : ℕ) : ℤ) →
      (∑ a ∈ X, ((a : ℕ) : ℤ)) = ∑ a ∈ Y, ((a : ℕ) : ℤ))
    (δ : A → ℤ) (hδ : ∀ a, -2 ≤ δ a ∧ δ a ≤ 2) (h0 : ∑ a : A, δ a * ((a : ℕ) : ℤ) = 0) : ∀ a, δ a = 0 := by
  classical
  let P (c : ℤ) : Finset A := Finset.univ.filter (δ · = c)
  let s (c : ℤ) : ℤ := ∑ a ∈ P c, ((a : ℕ) : ℤ)
  have disj {c d : ℤ} (h : c ≠ d) : Disjoint (P c) (P d) := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h (h1.symm.trans h2)
  have su {c d : ℤ} (h : c ≠ d) : ∑ a ∈ P c ∪ P d, ((a : ℕ) : ℤ) = s c + s d := Finset.sum_union (disj h)
  have su3 : ∑ a ∈ P 2 ∪ P 1 ∪ P (-1), ((a : ℕ) : ℤ) = s 2 + s 1 + s (-1) := by
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨disj (by omega), disj (by omega)⟩), su (by omega)]
  have hrel : 2 * s 2 + s 1 - s (-1) - 2 * s (-2) = 0 := by
    rw [← h0]; simp only [s, P, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := hδ a; have : δ a = -2 ∨ δ a = -1 ∨ δ a = 0 ∨ δ a = 1 ∨ δ a = 2 := by omega
    rcases this with h | h | h | h | h <;> simp [h]
  have ea := hfree (P 2 ∪ P 1) (P (-1) ∪ P (-2)) (P 2 ∪ P (-1))
  have eb := hfree (P 2) (P (-1) ∪ P (-2)) (P 2 ∪ P 1 ∪ P (-1))
  have he := hfree ∅ (P 2) (P 2 ∪ P (-2))
  rw [su (by omega), su (by omega), su (by omega)] at ea
  rw [su (by omega), su3] at eb
  rw [Finset.sum_empty, su (by omega)] at he
  have h1 := ea (by linarith); have h2 := eb (by linarith); have h3 := he (by linarith)
  have hz (c : ℤ) (hc : s c = 0) (a : A) : δ a ≠ c := fun ha => by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun (b : A) _ => Nat.cast_nonneg (b : ℕ))).mp hc a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
    have := hpos a a.2; omega
  intro a; have := hδ a; have := hz 2 (by linarith) a; have := hz 1 (by linarith) a; have := hz (-1) (by linarith) a; have := hz (-2) (by linarith) a; omega

private lemma hfree_of (A : Finset ℕ) (hA : ∀ s, s ⊆ {∑ a ∈ B, a | B ∈ A.powerset} → s.IsAPOfLengthFree 3)
    (X Y Z : Finset A) (h : (∑ a ∈ X, ((a : ℕ) : ℤ)) + ∑ a ∈ Z, ((a : ℕ) : ℤ) = 2 * ∑ a ∈ Y, ((a : ℕ) : ℤ)) :
    (∑ a ∈ X, ((a : ℕ) : ℤ)) = ∑ a ∈ Y, ((a : ℕ) : ℤ) := by
  have hm (W : Finset A) : ∑ a ∈ W, (a : ℕ) ∈ {∑ a ∈ B, a | B ∈ A.powerset} :=
    ⟨W.map (Function.Embedding.subtype _), Finset.mem_powerset.mpr fun b hb => by obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hb; exact a.2, by rw [Finset.sum_map]; rfl⟩
  have ap3 {x y z : ℕ} (he : x + z = 2 * y) (hxy : x < y) : ({x, y, z} : Set ℕ).IsAPOfLength 3 := by
    refine ⟨x, y - x, by change ({x, y, z} : Set ℕ).encard = 3; rw [Set.encard_insert_of_notMem (by simp; omega), Set.encard_pair (by omega)]; rfl, ?_⟩
    ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq, smul_eq_mul]
    exact ⟨fun | .inl rfl => ⟨0, by norm_num, by ring⟩ | .inr (.inl rfl) => ⟨1, by norm_num, by omega⟩ | .inr (.inr rfl) => ⟨2, by norm_num, by omega⟩,
      fun ⟨k, hk, he⟩ => by subst he; have : k < 3 := (by exact_mod_cast hk); interval_cases k <;> omega⟩
  push_cast [← Nat.cast_sum] at h ⊢; norm_cast at h ⊢
  set x := ∑ a ∈ X, (a : ℕ); set y := ∑ a ∈ Y, (a : ℕ); set z := ∑ a ∈ Z, (a : ℕ)
  by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd (hA _ (fun _ hw => by rcases hw with rfl | rfl | rfl; exacts [hm X, hm Y, hm Z]) _ subset_rfl (ap3 h hlt)) (by decide)
  · exact absurd (hA _ (fun _ hw => by rcases hw with rfl | rfl | rfl; exacts [hm Z, hm Y, hm X]) _ subset_rfl (ap3 (by omega) (by omega))) (by decide)

private lemma witness (n : ℕ) : ∀ s, s ⊆ {∑ a ∈ B, a | B ∈ ((Finset.range n).image (4 ^ ·)).powerset} → s.IsAPOfLengthFree 3 := by
  classical
  intro s hs t ht ⟨a, d, hc, heq⟩
  have hm (k : ℕ) (hk : k < 3) : a + k * d ∈ t := by rw [heq]; exact ⟨k, by exact_mod_cast hk, by simp⟩
  have hd : d ≠ 0 := by
    rintro rfl; have := Set.encard_le_encard (show t ⊆ {a} from fun w hw => by rw [heq] at hw; obtain ⟨_, _, rfl⟩ := hw; simp)
    have hc' : t.encard = 3 := hc; rw [Set.encard_singleton, hc'] at this; exact absurd this (by decide)
  obtain ⟨X, hX, hXs⟩ := hs (ht (hm 0 (by omega)))
  obtain ⟨Y, hY, hYs⟩ := hs (ht (hm 1 (by omega)))
  obtain ⟨Z, hZ, hZs⟩ := hs (ht (hm 2 (by omega)))
  rw [Finset.mem_powerset] at hX hY hZ
  have hrep (B : Finset ℕ) (hB : B ⊆ (Finset.range n).image (4 ^ ·)) : ∑ b ∈ B, b = ∑ i ∈ Finset.range n, if 4 ^ i ∈ B then 4 ^ i else 0 := by
    rw [← Finset.sum_filter]
    have hBe : B = ((Finset.range n).filter (4 ^ · ∈ B)).image (4 ^ ·) := by
      ext b; simp only [Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hb => by obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (hB hb); exact ⟨i, ⟨hi, he.symm ▸ hb⟩, he⟩, fun ⟨_, ⟨_, hb⟩, he⟩ => he ▸ hb⟩
    conv_lhs => rw [hBe]
    exact Finset.sum_image fun _ _ _ _ h => Nat.pow_right_injective (by norm_num) h
  have hsum : ∑ b ∈ X, b + ∑ b ∈ Z, b = 2 * ∑ b ∈ Y, b := by rw [hXs, hYs, hZs]; ring
  rw [hrep X hX, hrep Y hY, hrep Z hZ] at hsum
  let δ (i : ℕ) : ℤ := (if 4 ^ i ∈ X then 1 else 0) + (if 4 ^ i ∈ Z then 1 else 0) - 2 * if 4 ^ i ∈ Y then 1 else 0
  have h0 : ∑ i ∈ Finset.range n, δ i * 4 ^ i = 0 := by
    have hz : ((∑ i ∈ Finset.range n, if 4 ^ i ∈ X then 4 ^ i else 0 : ℕ) : ℤ) +
        ((∑ i ∈ Finset.range n, if 4 ^ i ∈ Z then 4 ^ i else 0 : ℕ) : ℤ) -
        2 * ((∑ i ∈ Finset.range n, if 4 ^ i ∈ Y then 4 ^ i else 0 : ℕ) : ℤ) = 0 := by
      rw [← Nat.cast_add, hsum]; push_cast; ring
    rw [← hz]; push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [δ]; split_ifs <;> ring
  have hall := pow4 δ (fun i => by simp only [δ]; split_ifs <;> norm_num) n h0
  have hXY : ∑ b ∈ X, b = ∑ b ∈ Y, b := by
    rw [hrep X hX, hrep Y hY]; refine Finset.sum_congr rfl fun i hi => ?_
    have := hall i (Finset.mem_range.mp hi); simp only [δ] at this
    by_cases h1 : 4 ^ i ∈ X <;> by_cases h2 : 4 ^ i ∈ Y <;> by_cases h3 : 4 ^ i ∈ Z <;> simp [h1, h2, h3] at this ⊢
  omega

end E817

open E817 Filter in
theorem OMA.solution : type_of% @Erdos817.erdos_817.variants.bdd_power := by
  refine ⟨1, one_pos, Asymptotics.IsBigO.of_bound 4 ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne : {N | ∃ A ⊆ Finset.Icc 1 N, A.card = n ∧ ∀ s, s ⊆ {∑ a ∈ B, a | B ∈ A.powerset} → s.IsAPOfLengthFree 3}.Nonempty :=
    ⟨4 ^ n, (Finset.range n).image (4 ^ ·), fun b hb => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb; exact Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ (by norm_num), Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.mp hi).le⟩,
      by rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (by norm_num)), Finset.card_range], witness n⟩
  obtain ⟨A, hA, hcard, hfree⟩ := Nat.sInf_mem hne
  let Φ (ε : A → Fin 3) : ℕ := ∑ a : A, (ε a : ℕ) * (a : ℕ)
  have hΦle (ε) : Φ ε < 2 * A.card * Erdos817.g 3 n + 1 := by
    have h1 : Φ ε ≤ ∑ _a : A, 2 * Erdos817.g 3 n := Finset.sum_le_sum fun a _ => Nat.mul_le_mul (by omega) (Finset.mem_Icc.mp (hA a.2)).2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at h1; nlinarith
  have hinj : Function.Injective Φ := fun ε ε' he => by
    have h0 : ∑ a : A, (((ε a : ℕ) : ℤ) - (ε' a : ℕ)) * (a : ℕ) = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      have : ((Φ ε : ℕ) : ℤ) = Φ ε' := by rw [he]
      simp only [Φ] at this; push_cast at this; linarith
    have hz := key A (fun a ha => (Finset.mem_Icc.mp (hA ha)).1) (hfree_of A hfree) _ (fun a => by constructor <;> omega) h0
    funext a; exact Fin.ext (by have := hz a; omega)
  have hcnt : 3 ^ n ≤ 2 * n * Erdos817.g 3 n + 1 := by
    have := Fintype.card_le_of_injective (fun ε => (⟨Φ ε, hΦle ε⟩ : Fin (2 * A.card * Erdos817.g 3 n + 1))) (fun _ _ h => hinj (by simpa using h))
    simpa [Fintype.card_fun, Fintype.card_coe, hcard] using this
  have h3 : 2 ≤ 3 ^ n := (by norm_num : 2 ≤ 3 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) hn)
  have hR : (3 : ℝ) ^ n ≤ 4 * n * Erdos817.g 3 n := by exact_mod_cast (by nlinarith : 3 ^ n ≤ 4 * n * Erdos817.g 3 n)
  rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), div_le_iff₀ (by exact_mod_cast hn)]
  linarith
