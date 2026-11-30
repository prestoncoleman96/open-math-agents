import FormalConjectures.ErdosProblems.«772»

namespace E772
open Finset Filter AdditiveCombinatorics

private def mass (A X : Finset ℕ) (p : ℝ) : ℝ := p ^ X.card * (1 - p) ^ (A \ X).card

private lemma moment (A B : Finset ℕ) (h : B ⊆ A) (p : ℝ) :
    (∑ X ∈ A.powerset, if B ⊆ X then mass A X p else 0) = p ^ B.card := by
  classical
  let g (i : ℕ) := if i ∈ B then (0 : ℝ) else 1 - p
  have ha : ∏ i ∈ A, (p + g i) = p ^ B.card := by
    have hf : A.filter (· ∈ B) = B := by ext i; simp; exact fun hi => h hi
    calc _ = ∏ i ∈ A, if i ∈ B then p else 1 := prod_congr rfl fun i _ => by by_cases hi : i ∈ B <;> simp [g, hi]
      _ = _ := by rw [prod_ite]; simp [hf]
  rw [← ha, prod_add]
  refine sum_congr rfl fun X _ => ?_
  by_cases hBX : B ⊆ X
  · have hp : ∏ i ∈ A \ X, g i = (1 - p) ^ (A \ X).card :=
      (prod_congr rfl fun i hi => if_neg fun hh => (mem_sdiff.mp hi).2 (hBX hh)).trans (by simp)
    simp [hBX, mass, hp]
  · obtain ⟨v, hv, hvX⟩ := not_subset.mp hBX
    have hp : ∏ i ∈ A \ X, g i = 0 := prod_eq_zero (mem_sdiff.mpr ⟨h hv, hvX⟩) (if_pos hv)
    simp [hBX, hp]

private lemma exp_cnt {α : Type*} (s : Finset α) (e : α → Finset ℕ) (A : Finset ℕ) (p : ℝ) (he : ∀ z ∈ s, e z ⊆ A) :
    (∑ X ∈ A.powerset, mass A X p * ((s.filter fun z => e z ⊆ X).card : ℝ)) = ∑ z ∈ s, p ^ (e z).card := by
  classical
  calc _ = ∑ X ∈ A.powerset, ∑ z ∈ s, if e z ⊆ X then mass A X p else 0 :=
      sum_congr rfl fun X _ => by rw [← sum_filter]; simp [mul_comm]
    _ = _ := by rw [sum_comm]; exact sum_congr rfl fun z hz => moment A _ (he z hz) p

private lemma select {α β : Type*} (A : Finset ℕ) (s : Finset α) (t : Finset β)
    (e : α → Finset ℕ) (g : β → Finset ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : ∀ i ∈ s, e i ⊆ A ∧ (e i).card = 3) (hg : ∀ i ∈ t, g i ⊆ A ∧ (g i).card = 4) :
    ∃ X ⊆ A, (A.card : ℝ) * p - s.card * p ^ 3 - t.card * p ^ 4 ≤
      (X.card : ℝ) - (s.filter fun i => e i ⊆ X).card - (t.filter fun i => g i ⊆ X).card := by
  classical
  have hnorm : ∑ X ∈ A.powerset, mass A X p = 1 := by simpa using moment A ∅ (empty_subset _) p
  have h1 : ∑ X ∈ A.powerset, mass A X p * (X.card : ℝ) = A.card * p := by
    have hh := exp_cnt A ({·}) A p (by simp)
    have eq1 : ∑ X ∈ A.powerset, mass A X p * (X.card : ℝ) = ∑ X ∈ A.powerset, mass A X p * ((A.filter fun z => ({z} : Finset ℕ) ⊆ X).card : ℝ) :=
      sum_congr rfl fun X hX => by congr 3; ext i; simp; exact fun hi => mem_powerset.mp hX hi
    simpa [eq1] using hh
  have h3 := exp_cnt s e A p fun i hi => (he i hi).1
  have h4 := exp_cnt t g A p fun i hi => (hg i hi).1
  rw [sum_congr rfl fun i hi => congrArg (p ^ ·) (he i hi).2] at h3
  rw [sum_congr rfl fun i hi => congrArg (p ^ ·) (hg i hi).2] at h4
  simp only [sum_const, nsmul_eq_mul] at h3 h4
  by_contra! h
  let v := (A.card : ℝ) * p - s.card * p ^ 3 - t.card * p ^ 4
  let sc (X : Finset ℕ) := (X.card : ℝ) - (s.filter fun i => e i ⊆ X).card - (t.filter fun i => g i ⊆ X).card
  have hw (X) : 0 ≤ mass A X p := mul_nonneg (pow_nonneg hp _) (pow_nonneg (by linarith) _)
  obtain ⟨X, hX, hpos⟩ : ∃ X ∈ A.powerset, 0 < mass A X p := by by_contra! hz; linarith [sum_nonpos hz]
  have hlt : ∑ Y ∈ A.powerset, mass A Y p * sc Y < ∑ Y ∈ A.powerset, mass A Y p * v :=
    sum_lt_sum (fun Y hY => mul_le_mul_of_nonneg_left (h Y (mem_powerset.mp hY)).le (hw Y))
      ⟨X, hX, mul_lt_mul_of_pos_left (h X (mem_powerset.mp hX)) hpos⟩
  rw [← sum_mul, hnorm, one_mul] at hlt
  simp only [sc, mul_sub, sum_sub_distrib, h1, h3, h4] at hlt
  exact lt_irrefl v hlt

private def reps (A : Finset ℕ) (m : ℕ) := (antidiagonal m).filter fun z : ℕ × ℕ => z.1 ∈ A ∧ z.2 ∈ A
private def tP (z : Σ _ : ℕ, ℕ × ℕ) : Finset ℕ := {z.1, z.2.1, z.2.2}
private def qP (z : Σ _ : ℕ × ℕ, ℕ × ℕ) : Finset ℕ := {z.1.1, z.1.2, z.2.1, z.2.2}
private def tris (A : Finset ℕ) := (A.sigma fun x => reps A (x + x)).filter fun z => (tP z).card = 3
private def quads (A : Finset ℕ) := ((A.product A).sigma fun z => reps A (z.1 + z.2)).filter fun z => (qP z).card = 4

private lemma clean {A X : Finset ℕ} (hX : X ⊆ A) :
    ∃ S ⊆ X, IsSidon (S : Set ℕ) ∧ (X.card : ℝ) - ((tris A).filter fun z => tP z ⊆ X).card -
      ((quads A).filter fun z => qP z ⊆ X).card ≤ S.card := by
  classical
  let T := (tris A).filter fun z => tP z ⊆ X
  let Q := (quads A).filter fun z => qP z ⊆ X
  let bad := T.image Sigma.fst ∪ Q.image fun z => z.1.1
  let S := X \ bad
  have hT {x a b} (hx : x ∈ S) (ha : a ∈ S) (hb : b ∈ S) (h : x + x = a + b) (hn : a ≠ b) : False := by
    have hx' := mem_sdiff.mp hx; have ha' := mem_sdiff.mp ha; have hb' := mem_sdiff.mp hb
    have hxa : x ≠ a := by omega
    have hxb : x ≠ b := by omega
    refine hx'.2 (mem_union_left _ (mem_image.mpr ⟨⟨x, a, b⟩, mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_sigma.mpr ⟨hX hx'.1, by simp [reps, h.symm, hX ha'.1, hX hb'.1]⟩, by simp [tP, hxa, hxb, hn]⟩,
      insert_subset hx'.1 (insert_subset ha'.1 (singleton_subset_iff.mpr hb'.1))⟩, rfl⟩))
  have hbc : bad.card ≤ T.card + Q.card := (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hsz : X.card ≤ S.card + bad.card :=
    (card_le_card fun x hx => by by_cases hb : x ∈ bad; exact mem_union_right _ hb; exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hb⟩)).trans (card_union_le _ _)
  refine ⟨S, sdiff_subset, fun a ha b hb c hc d hd he => by_contra fun hnot => ?_,
    by change (X.card : ℝ) - T.card - Q.card ≤ S.card; exact_mod_cast (show (X.card : ℤ) - T.card - Q.card ≤ S.card by omega)⟩
  have hab : a ≠ b := fun h => hnot (.inl ⟨h, by omega⟩)
  have had : a ≠ d := fun h => hnot (.inr ⟨h, by omega⟩)
  have hcb : c ≠ b := by omega
  have hcd : c ≠ d := by omega
  by_cases hac : a = c; · subst c; exact hT ha hb hd he (by omega)
  by_cases hbd : b = d; · subst d; exact hT hb ha hc he.symm hac
  have ha' := mem_sdiff.mp ha; have hb' := mem_sdiff.mp hb; have hc' := mem_sdiff.mp hc; have hd' := mem_sdiff.mp hd
  exact ha'.2 (mem_union_right _ (mem_image.mpr ⟨⟨(a, c), b, d⟩, mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_sigma.mpr ⟨mem_product.mpr ⟨hX ha'.1, hX hc'.1⟩, by simp [reps, he.symm, hX hb'.1, hX hd'.1]⟩,
    by simp [qP, hac, hab, had, hcb, hcd, hbd]⟩,
    insert_subset ha'.1 (insert_subset hc'.1 (insert_subset hb'.1 (singleton_subset_iff.mpr hd'.1)))⟩, rfl⟩))

private lemma bound (A : Finset ℕ) (k : ℕ) (hn : 1 ≤ A.card) (hk : 1 ≤ k) (hrep : ∀ m, sumRep A m ≤ k) :
    ∃ S ⊆ A, IsSidon (S : Set ℕ) ∧ (A.card : ℝ) ^ (2 / 3 : ℝ) / (8 * k) ≤ S.card := by
  let n := A.card; let r : ℝ := (n : ℝ) ^ (1 / 3 : ℝ); let p : ℝ := 1 / (4 * k * r)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 1 ≤ r := Real.one_le_rpow hn' (by norm_num)
  have h3 : r ^ 3 = n := by rw [← Real.rpow_natCast, show r = _ from rfl, ← Real.rpow_mul (by positivity)]; norm_num
  have h2 : r ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_natCast, show r = _ from rfl, ← Real.rpow_mul (by positivity)]; norm_num
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith [one_le_mul_of_one_le_of_one_le hk' hr])
  have hparam : (n : ℝ) ^ (2 / 3 : ℝ) / (8 * k) ≤ n * p - n * k * p ^ 3 - n ^ 2 * k * p ^ 4 := by
    have hA : (n : ℝ) * p = r ^ 2 / (4 * k) := by rw [← h3]; dsimp [p]; field_simp
    have hB : (n : ℝ) * k * p ^ 3 ≤ r ^ 2 / (16 * k) := by
      rw [show (n : ℝ) * k * p ^ 3 = 1 / (64 * (k : ℝ) ^ 2) by rw [← h3]; dsimp [p]; field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hr) hk']
    have hC : (n : ℝ) ^ 2 * k * p ^ 4 ≤ r ^ 2 / (16 * k) := by
      rw [show (n : ℝ) ^ 2 * k * p ^ 4 = r ^ 2 / (256 * (k : ℝ) ^ 3) by rw [← h3]; dsimp [p]; field_simp; ring]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      nlinarith [one_le_pow₀ (n := 2) hk']
    rw [hA, ← h2]; linarith [show r ^ 2 / (8 * k) = r ^ 2 / (4 * k) - r ^ 2 / (16 * k) - r ^ 2 / (16 * k) by ring]
  have tv (z) (hz : z ∈ tris A) : tP z ⊆ A ∧ (tP z).card = 3 := by
    rcases z with ⟨a, b, c⟩; obtain ⟨hz, hc⟩ := mem_filter.mp hz; obtain ⟨ha, hr⟩ := mem_sigma.mp hz
    simp only [reps, mem_filter] at hr; exact ⟨insert_subset ha (insert_subset hr.2.1 (singleton_subset_iff.mpr hr.2.2)), hc⟩
  have qv (z) (hz : z ∈ quads A) : qP z ⊆ A ∧ (qP z).card = 4 := by
    rcases z with ⟨⟨a, b⟩, c, d⟩; obtain ⟨hz, hc⟩ := mem_filter.mp hz; obtain ⟨hab, hr⟩ := mem_sigma.mp hz
    obtain ⟨ha, hb⟩ := mem_product.mp hab; simp only [reps, mem_filter] at hr
    exact ⟨insert_subset ha (insert_subset hb (insert_subset hr.2.1 (singleton_subset_iff.mpr hr.2.2))), hc⟩
  obtain ⟨X, hXA, hsc⟩ := select A (tris A) (quads A) tP qP p hp0 hp1 tv qv
  obtain ⟨S, hSX, hsid, hcl⟩ := clean hXA
  have tc : ((tris A).card : ℝ) ≤ n * k := by
    exact_mod_cast ((card_filter_le _ _).trans <| (card_sigma _ _).le.trans <|
      (sum_le_sum fun a _ => by simpa [reps] using hrep (a + a)).trans (by simp [n]))
  have qc : ((quads A).card : ℝ) ≤ (n : ℝ) ^ 2 * k := by
    exact_mod_cast ((card_filter_le _ _).trans <| (card_sigma _ _).le.trans <|
      (sum_le_sum fun z _ => by simpa [reps] using hrep (z.1 + z.2)).trans (by simp [sq, n]))
  refine ⟨S, hSX.trans hXA, hsid, hparam.trans <| le_trans ?_ (hsc.trans hcl)⟩
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_right tc (pow_nonneg hp0 3)) _)
    (mul_le_mul_of_nonneg_right qc (pow_nonneg hp0 4))

end E772

open Filter AdditiveCombinatorics Erdos772 in
theorem OMA.solution : type_of% @Erdos772.erdos_772.variants.alon_erdos := fun k hk => by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨1 / (8 * k), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  let b := (n : ℝ) ^ (2 / 3 : ℝ) / (8 * k)
  have hb : b ≤ n := (div_le_iff₀ (by positivity)).mpr <|
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans <| by
      rw [Real.rpow_one]; exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hh : ⌈b⌉₊ ≤ H k n := le_csSup ⟨n, fun _ hr => hr.1⟩ ⟨Nat.ceil_le.mpr hb, fun A hA hrep => by
    obtain ⟨S, hS, hsid, hsz⟩ := E772.bound A k (by omega) hk hrep
    rw [hA] at hsz; exact ⟨S, hS, hsid, Nat.ceil_le.mpr hsz⟩⟩
  exact (show 1 / (8 * k) * (n : ℝ) ^ (2 / 3 : ℝ) = b by dsimp [b]; ring).le.trans <|
    (Nat.le_ceil b).trans (by exact_mod_cast hh)
