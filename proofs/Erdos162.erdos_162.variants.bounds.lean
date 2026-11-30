import FormalConjectures.ErdosProblems.«162»

open Finset Filter Erdos162
open scoped Topology
namespace E162

private def mono {n : ℕ} (c : Sym2 (Fin n) → Bool) (b : Bool) (H : Finset (Fin n)) :=
  ∀ x ∈ H, ∀ y ∈ H, x ≠ y → c s(x, y) = b

private lemma ramsey {n : ℕ} (c : Sym2 (Fin n) → Bool) :
    ∀ a b (V : Finset (Fin n)), 2 ^ (a + b) ≤ V.card →
      (∃ H ⊆ V, H.card = a ∧ mono c false H) ∨ (∃ H ⊆ V, H.card = b ∧ mono c true H)
  | 0, _, _, _ => .inl ⟨∅, empty_subset _, rfl, by simp [mono]⟩
  | _ + 1, 0, _, _ => .inr ⟨∅, empty_subset _, rfl, by simp [mono]⟩
  | a + 1, b + 1, V, hs => by
    classical
    obtain ⟨v, hv⟩ := card_pos.mp ((by positivity : 0 < 2 ^ (a + 1 + (b + 1))).trans_le hs)
    let W := V.erase v; let P := W.filter (c s(v, ·) = false); let Q := W.filter (¬c s(v, ·) = false)
    have hsum : P.card + Q.card = V.card - 1 := by rw [← card_erase_of_mem hv]; exact card_filter_add_card_filter_not _
    have hpow : 2 ^ (a + 1 + (b + 1)) = 2 * 2 ^ (a + b + 1) := by rw [show a + 1 + (b + 1) = a + b + 1 + 1 by omega, pow_succ, mul_comm]
    have extm {d : Bool} {H : Finset (Fin n)} (hm : mono c d H) (h : ∀ y ∈ H, c s(v, y) = d) : mono c d (insert v H) := fun x hx y hy hne => by
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact (hne rfl).elim
      · exact h _ hy'
      · rw [Sym2.eq_swap]; exact h _ hx'
      · exact hm _ hx' _ hy' hne
    have hP : P ⊆ V := (filter_subset ..).trans (erase_subset ..)
    have hQ : Q ⊆ V := (filter_subset ..).trans (erase_subset ..)
    by_cases hh : 2 ^ (a + b + 1) ≤ P.card
    · rcases ramsey c a (b + 1) P (by simpa [Nat.add_assoc] using hh) with ⟨H, hH, hc, hm⟩ | ⟨H, hH, hc, hm⟩
      · have hvH : v ∉ H := fun h => notMem_erase _ _ (mem_filter.mp (hH h)).1
        exact .inl ⟨insert v H, insert_subset hv (hH.trans hP), by simp [hvH, hc], extm hm fun y hy => (mem_filter.mp (hH hy)).2⟩
      · exact .inr ⟨H, hH.trans hP, hc, hm⟩
    · rcases ramsey c (a + 1) b Q (by simpa [Nat.add_right_comm] using show 2 ^ (a + b + 1) ≤ Q.card by rw [hpow] at hs; omega) with ⟨H, hH, hc, hm⟩ | ⟨H, hH, hc, hm⟩
      · exact .inl ⟨H, hH.trans hQ, hc, hm⟩
      · have hvH : v ∉ H := fun h => notMem_erase _ _ (mem_filter.mp (hH h)).1
        exact .inr ⟨insert v H, insert_subset hv (hH.trans hQ), by simp [hvH, hc], extm hm fun y hy => Bool.eq_true_of_not_eq_false (mem_filter.mp (hH hy)).2⟩

private lemma lower (n : ℕ) (α : ℝ) (hα : 0 ≤ α) (hn : 0 < n) : Real.log n / Real.log 4 < F n α := by
  classical
  let k := F n α
  obtain ⟨c, hc⟩ := Nat.sInf_mem (⟨n + 1, fun _ => true, isBalancedAbove_succ n α _⟩ : {j | ∃ c, IsBalancedAbove n α c j}.Nonempty)
  change IsBalancedAbove n α c k at hc
  have hlt : n < 4 ^ k := by
    by_contra! hp
    have absM (H : Finset (Fin n)) (b : Bool) (hH : H.card = k) (hm : mono c b H) : False := by
      have hz : colourEdgeCount c H (!b) = 0 := by
        rw [colourEdgeCount, card_eq_zero, filter_eq_empty_iff]
        intro e; induction e using Sym2.inductionOn with | _ x y =>
          intro he hd; obtain ⟨hx, hy⟩ := mk_mem_sym2_iff.mp he
          have := hm x hx y hy (by simpa using hd.1); cases b <;> simp_all
      have hpos := hc H (by omega) (!b); rw [hz, Nat.cast_zero] at hpos
      exact not_lt_of_ge (mul_nonneg hα (Nat.cast_nonneg _)) hpos
    rcases ramsey c k k univ (by simpa [show 2 ^ (k + k) = 4 ^ k by rw [← two_mul, pow_mul]; norm_num] using hp) with ⟨H, _, hs, h⟩ | ⟨H, _, hs, h⟩
    · exact absM H false hs h
    · exact absM H true hs h
  have hl := Real.log_lt_log (by exact_mod_cast hn) (by exact_mod_cast hlt : (n : ℝ) < 4 ^ k)
  rw [Real.log_pow] at hl; exact (div_lt_iff₀ (Real.log_pos (by norm_num))).mpr hl

private def edges {n : ℕ} (H : Finset (Fin n)) := H.sym2.filter fun e => ¬e.IsDiag
private def cost {V : Type*} [DecidableEq V] (E X : Finset V) (u v : ℝ) : ℝ := u ^ (E ∩ X).card * v ^ (E \ X).card

private lemma mean_cost {V : Type*} [DecidableEq V] [Fintype V] (E : Finset V) (u v : ℝ) :
    ∑ X ∈ (univ : Finset V).powerset, cost E X u v = 2 ^ Fintype.card V * ((u + v) / 2) ^ E.card := by
  classical
  let f (e : V) := if e ∈ E then u else 1; let g (e : V) := if e ∈ E then v else 1
  have hp (X : Finset V) (a : ℝ) : ∏ e ∈ X, (if e ∈ E then a else 1) = a ^ (E ∩ X).card := by rw [prod_ite, filter_mem_eq_inter, inter_comm]; simp
  calc _ = ∑ X ∈ (univ : Finset V).powerset, (∏ e ∈ X, f e) * ∏ e ∈ univ \ X, g e :=
        sum_congr rfl fun X _ => by rw [show ∏ e ∈ X, f e = _ from hp X u, show ∏ e ∈ univ \ X, g e = _ from hp _ v, show E ∩ (univ \ X) = E \ X by ext; simp]; rfl
    _ = ∏ e : V, (f e + g e) := (prod_add f g univ).symm
    _ = ∏ e : V, if e ∈ E then u + v else 2 := prod_congr rfl fun e _ => by by_cases h : e ∈ E <;> norm_num [f, g, h]
    _ = _ := by
      rw [prod_ite, show (univ.filter fun e : V => e ∉ E) = univ \ E by ext; simp]
      simp only [filter_mem_eq_inter, univ_inter, prod_const, card_sdiff_of_subset (subset_univ E), card_univ, div_pow]
      rw [show (2 : ℝ) ^ Fintype.card V = 2 ^ (Fintype.card V - E.card) * 2 ^ E.card by rw [← pow_add, Nat.sub_add_cancel E.card_le_univ]]
      field_simp

private lemma select {n k : ℕ} (a t : ℝ) (ht : 0 < t)
    (hh : 2 * ∑ H ∈ (univ : Finset (Fin n)).powerset.filter (k ≤ ·.card), ((Real.exp ((a - 1) * t) + Real.exp (a * t)) / 2) ^ H.card.choose 2 < 1) :
    F n a ≤ k := by
  classical
  let u := Real.exp ((a - 1) * t); let v := Real.exp (a * t)
  let A := (univ : Finset (Sym2 (Fin n))).powerset; let S := (univ : Finset (Fin n)).powerset.filter (k ≤ ·.card)
  let C : ℝ := 2 ^ Fintype.card (Sym2 (Fin n))
  let P (H : Finset (Fin n)) (X : Finset (Sym2 (Fin n))) := cost (edges H) X u v + cost (edges H) X v u
  have ec (H : Finset (Fin n)) : (edges H).card = H.card.choose 2 := by rw [edges, sym2_eq_image, Sym2.filter_image_mk_not_isDiag, Sym2.card_image_offDiag]
  have hmean (H) : ∑ X ∈ A, P H X = C * (2 * ((u + v) / 2) ^ H.card.choose 2) := by
    dsimp only [P, A, C]; rw [sum_add_distrib, mean_cost, mean_cost, ec, add_comm v u]; ring
  have hm : ∑ X ∈ A, ∑ H ∈ S, P H X < ∑ _X ∈ A, (1 : ℝ) := by
    rw [sum_comm, sum_congr rfl fun H _ => hmean H, ← mul_sum, ← mul_sum]
    simp only [sum_const, nsmul_eq_mul, mul_one, show (A.card : ℝ) = C by simp [A, C]]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hh (by dsimp [C]; positivity : 0 < C)
  obtain ⟨X, _, hX⟩ := exists_lt_of_sum_lt hm
  refine Nat.sInf_le ⟨fun e => decide (e ∈ X), fun H hH b => ?_⟩
  have hlt : P H X < 1 := (single_le_sum (fun H _ => by dsimp [P, cost, u, v]; positivity) (show H ∈ S by simp [S, hH])).trans_lt hX
  let E := edges H
  have he : (H.card.choose 2 : ℝ) = (E ∩ X).card + (E \ X).card := by exact_mod_cast ((card_inter_add_card_sdiff E X).trans (ec H)).symm
  have ep (i j : ℕ) (h : (i : ℝ) ≤ a * (i + j)) : 1 ≤ u ^ i * v ^ j := by
    dsimp [u, v]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.one_le_exp_iff]
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr h)]
  have htr : colourEdgeCount (fun e => decide (e ∈ X)) H true = (E ∩ X).card := congrArg card (by ext; simp [E, edges, and_assoc])
  have hfl : colourEdgeCount (fun e => decide (e ∈ X)) H false = (E \ X).card := congrArg card (by ext; simp [E, edges, and_assoc])
  change u ^ (E ∩ X).card * v ^ (E \ X).card + v ^ (E ∩ X).card * u ^ (E \ X).card < 1 at hlt
  cases b
  · rw [hfl, he]; by_contra! h; rw [add_comm] at h
    have := ep (E \ X).card (E ∩ X).card h
    linarith [show 0 ≤ u ^ (E ∩ X).card * v ^ (E \ X).card by dsimp [u, v]; positivity, mul_comm (u ^ (E \ X).card) (v ^ (E ∩ X).card)]
  · rw [htr, he]; by_contra! h; have := ep (E ∩ X).card (E \ X).card h
    linarith [show 0 ≤ v ^ (E ∩ X).card * u ^ (E \ X).card by dsimp [u, v]; positivity]

end E162

open Finset Filter Erdos162 E162
open scoped Topology
theorem OMA.solution : type_of% @Erdos162.erdos_162.variants.bounds := fun a ha ha' => by
  have ⟨t, ht, hr'⟩ : ∃ t : ℝ, 0 < t ∧ (Real.exp ((a - 1) * t) + Real.exp (a * t)) / 2 < 1 := by
    let f (x : ℝ) := (Real.exp ((a - 1) * x) + Real.exp (a * x)) / 2
    have hd : HasDerivAt f (a - 1 / 2) 0 := by
      rw [show a - 1 / 2 = (Real.exp ((a - 1) * id 0) * ((a - 1) * 1) + Real.exp (a * id 0) * (a * 1)) / 2 by norm_num; ring]
      exact ((((hasDerivAt_id (0 : ℝ)).const_mul (a - 1)).exp).add (((hasDerivAt_id (0 : ℝ)).const_mul a).exp)).div_const 2
    obtain ⟨t, ht, h⟩ := (Filter.Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)
      (hd.tendsto_slope_zero_right.eventually_lt_const (show a - 1 / 2 < 0 by linarith))).exists
    simp only [zero_add, show f 0 = 1 by norm_num [f], smul_eq_mul] at h
    exact ⟨t, ht, sub_neg.mp (neg_of_mul_neg_right h (inv_pos.mpr ht).le)⟩
  let r := (Real.exp ((a - 1) * t) + Real.exp (a * t)) / 2
  have hr : 0 < r := by dsimp [r]; positivity
  let D := -Real.log r; have hD : 0 < D := neg_pos.mpr (Real.log_neg hr hr')
  let c := (Real.log 4)⁻¹; have hc : 0 < c := inv_pos.mpr (Real.log_pos (by norm_num))
  refine ⟨c, c + 4 / D + 3, hc, by have := div_pos (by norm_num : (0 : ℝ) < 4) hD; linarith, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 < Real.log n := (Real.lt_log_iff_exp_lt (by positivity)).mpr ((Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 4)).trans_le hn4)
  refine ⟨by simpa [c, div_eq_inv_mul] using lower n a ha (by omega), ?_⟩
  classical
  let q := 4 * Real.log n / D + 1; have hq : 0 < q := by dsimp [q]; positivity
  let k := ⌈q⌉₊; have hle : q ≤ k := Nat.le_ceil _; have hk : 0 < k := by exact_mod_cast hq.trans_le hle
  let x : ℝ := 1 / (4 * n); have hx : 0 < x := by dsimp [x]; positivity
  have hcut (h : ℕ) (hh : k ≤ h) : r ^ h.choose 2 ≤ x ^ h := by
    have he : 4 * Real.log n ≤ ((h : ℝ) - 1) * D := (div_le_iff₀ hD).mp (by have : (k : ℝ) ≤ h := (by exact_mod_cast hh); dsimp [q] at hle; linarith)
    have hln := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hn4
    refine (Real.log_le_log_iff (pow_pos hr _) (pow_pos hx _)).mp ?_
    rw [Real.log_pow, Real.log_pow, Nat.cast_choose_two, show Real.log x = -(Real.log 4 + Real.log n) by dsimp [x]; rw [Real.log_div (by norm_num) (by positivity), Real.log_one, Real.log_mul (by norm_num) (by positivity)]; ring]
    dsimp [D] at he; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (sub_nonneg.mpr he), mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (sub_nonneg.mpr hln)]
  let S := (univ : Finset (Fin n)).powerset
  have htot : 2 * ∑ H ∈ S.filter (k ≤ ·.card), r ^ H.card.choose 2 < 1 := by
    have ha' : ∑ H ∈ S.filter (k ≤ ·.card), r ^ H.card.choose 2 ≤ ∑ H ∈ S.erase ∅, x ^ H.card :=
      (sum_le_sum fun H hH => hcut _ (mem_filter.mp hH).2).trans <|
        sum_le_sum_of_subset_of_nonneg (fun H hH => mem_erase.mpr ⟨by rintro rfl; have := (mem_filter.mp hH).2; simp at this; omega, (mem_filter.mp hH).1⟩) fun _ _ _ => (pow_pos hx _).le
    have hm := sum_erase_add S (fun H : Finset (Fin n) => x ^ H.card) (show (∅ : Finset (Fin n)) ∈ S by simp [S])
    rw [show ∑ H ∈ S, x ^ H.card = (x + 1) ^ n by simpa [S] using sum_pow_mul_eq_add_pow x (1 : ℝ) (univ : Finset (Fin n))] at hm
    simp only [card_empty, pow_zero] at hm
    have hpow : (x + 1) ^ n ≤ Real.exp (1 / 4) := (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) _).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; dsimp [x]; field_simp)
    have h2 := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 : ℝ) / 4 < 1)
    linarith
  have hFn : (F n a : ℝ) ≤ k := by exact_mod_cast select a t ht htot
  have hup : (k : ℝ) < (4 / D) * Real.log n + 2 := by
    have := Nat.ceil_lt_add_one hq.le; change (k : ℝ) < 4 * Real.log n / D + 1 + 1 at this; rw [show 4 * Real.log n / D = (4 / D) * Real.log n by ring] at this; linarith
  nlinarith [mul_pos hc (lt_trans (by norm_num : (0 : ℝ) < 1) hl)]
