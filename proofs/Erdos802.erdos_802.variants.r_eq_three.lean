import FormalConjectures.ErdosProblems.«802»

open Real Finset

namespace OMA802

private noncomputable def φ (y : ℝ) : ℝ := log y / y
private noncomputable def g (y : ℝ) : ℝ := (1 - log y) / y ^ 2
private noncomputable def f (d : ℝ) : ℝ := φ (d + 8) / 20
private noncomputable def f' (d : ℝ) : ℝ := g (d + 8) / 20

private lemma log_ge_two {y : ℝ} (hy : 8 ≤ y) : 2 ≤ log y := by
  have h8 : log 8 = 3 * log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  linarith [log_two_gt_d9, log_le_log (by norm_num : (0 : ℝ) < 8) hy]

private lemma g_mono {a b : ℝ} (ha : 8 ≤ a) (hab : a ≤ b) : g a ≤ g b := by
  rcases hab.eq_or_lt with rfl | hab'
  · exact le_rfl
  set s := b / a
  have ha0 : 0 < a := by linarith
  have hs1 : 1 < s := (one_lt_div ha0).2 hab'
  have hb : b = a * s := by dsimp [s]; field_simp
  have hlb : log b = log a + log s := by rw [hb, log_mul ha0.ne' (by linarith)]
  have hlogs : log s ≤ s - 1 := log_le_sub_one_of_pos (by linarith)
  have key : log s ≤ (s ^ 2 - 1) * (log a - 1) := by
    have := log_ge_two ha
    have := mul_le_mul_of_nonneg_left (show 1 ≤ log a - 1 by linarith) (show 0 ≤ s ^ 2 - 1 by nlinarith)
    nlinarith
  have hb0 : 0 < b := by linarith
  rw [g, g, div_le_div_iff₀ (by positivity) (by positivity), hlb, hb]
  nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg a) (sub_nonneg.2 key)]

private lemma f_tangent {d x : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) : f d + f' d * (x - d) ≤ f x := by
  have hdv (y : ℝ) (hy : 8 ≤ y) : HasDerivAt φ (g y) y :=
    ((hasDerivAt_log (by linarith)).div (hasDerivAt_id y) (show id y ≠ 0 by simp; linarith)).congr_deriv (by
      simp only [id, g]; field_simp)
  have hcont (a b : ℝ) (ha : 8 ≤ a) : ContinuousOn φ (Set.Icc a b) := fun y hy =>
    (hdv y (ha.trans hy.1)).continuousAt.continuousWithinAt
  have ht (u w : ℝ) (hu : 8 ≤ u) (hw : 8 ≤ w) : φ u + g u * (w - u) ≤ φ w := by
    rcases lt_trichotomy u w with h | rfl | h
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope φ g h (hcont u w hu) fun y hy => hdv y (by linarith [hy.1])
      have := g_mono hu hc.1.le
      have : φ w - φ u = g c * (w - u) := by rw [hc', div_mul_cancel₀ _ (by linarith)]
      nlinarith
    · simp
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope φ g h (hcont w u hw) fun y hy => hdv y (by linarith [hy.1])
      have := g_mono (by linarith [hc.1]) hc.2.le
      have : φ u - φ w = g c * (u - w) := by rw [hc', div_mul_cancel₀ _ (by linarith)]
      nlinarith
  have := ht (d + 8) (x + 8) (by linarith) (by linarith)
  rw [show x + 8 - (d + 8) = x - d by ring] at this
  unfold f f'; linarith

private lemma f'_nonpos {d : ℝ} (hd : 0 ≤ d) : f' d ≤ 0 := by
  unfold f' g
  have := log_ge_two (y := d + 8) (by linarith)
  have : (1 - log (d + 8)) / (d + 8) ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

private lemma f_ode {d : ℝ} (hd : 0 ≤ d) : 0 ≤ 1 - (d + 1) * f d + f' d * (d - d ^ 2) := by
  unfold f f' φ g
  set y := d + 8
  have hLy : log y ≤ y := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hL2 : 2 ≤ log y := log_ge_two (by linarith)
  have hy0 : y ≠ 0 := by dsimp [y]; linarith
  have e : 1 - (d + 1) * (log y / y / 20) + (1 - log y) / y ^ 2 / 20 * (d - d ^ 2) =
      (20 * y ^ 2 - (log y * (10 * d + 8) + d ^ 2 - d)) / (20 * y ^ 2) := by
    field_simp; rw [show d = y - 8 by linarith]; ring
  rw [e]; apply div_nonneg _ (by positivity)
  have : log y * (10 * d + 8) ≤ y * (10 * y) := by nlinarith
  nlinarith

section Graph
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def deg (W : Finset V) (x : V) : ℕ := #(W.filter (G.Adj x))
private def e2 (W : Finset V) : ℕ := #((W ×ˢ W).filter fun p => G.Adj p.1 p.2)

private lemma pairs_card (N W : Finset V) :
    #((N ×ˢ W).filter fun p => G.Adj p.1 p.2) = ∑ x ∈ N, deg G W x := by
  simp only [deg, card_filter, sum_product]

private lemma e2_remove (hG : G.CliqueFree 3) (W : Finset V) (v : V) :
    e2 G (W.filter fun x => x ≠ v ∧ ¬G.Adj v x) + 2 * ∑ w ∈ W.filter (G.Adj v), deg G W w ≤ e2 G W := by
  set W' := W.filter fun x => x ≠ v ∧ ¬G.Adj v x
  set N := W.filter (G.Adj v)
  set P1 := (N ×ˢ W).filter fun p => G.Adj p.1 p.2
  set P2 := P1.image Prod.swap
  set P3 := (W' ×ˢ W').filter fun p => G.Adj p.1 p.2
  have hd12 : Disjoint P1 P2 := disjoint_left.2 fun p hp1 hp2 => by
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp2
    simp only [P1, mem_filter, mem_product] at hp1 hq
    exact hG {v, q.1, q.2} (SimpleGraph.is3Clique_triple_iff.2
      ⟨(mem_filter.1 hq.1.1).2, (mem_filter.1 hp1.1.1).2, hq.2⟩)
  have hd3 : Disjoint (P1 ∪ P2) P3 := disjoint_left.2 fun p hp hp3 => by
    simp only [P3, mem_filter, mem_product] at hp3
    rcases mem_union.1 hp with hp | hp
    · simp only [P1, mem_filter, mem_product] at hp
      exact (mem_filter.1 hp3.1.1).2.2 (mem_filter.1 hp.1.1).2
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      simp only [P1, mem_filter, mem_product] at hq
      exact (mem_filter.1 hp3.1.2).2.2 (mem_filter.1 hq.1.1).2
  have hsub : P1 ∪ P2 ∪ P3 ⊆ (W ×ˢ W).filter fun p => G.Adj p.1 p.2 := fun p hp => by
    simp only [mem_filter, mem_product]
    rcases mem_union.1 hp with hp | hp
    · rcases mem_union.1 hp with hp | hp
      · simp only [P1, mem_filter, mem_product] at hp
        exact ⟨⟨(mem_filter.1 hp.1.1).1, hp.1.2⟩, hp.2⟩
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
        simp only [P1, mem_filter, mem_product] at hq
        exact ⟨⟨hq.1.2, (mem_filter.1 hq.1.1).1⟩, hq.2.symm⟩
    · simp only [P3, mem_filter, mem_product] at hp
      exact ⟨⟨(mem_filter.1 hp.1.1).1, (mem_filter.1 hp.1.2).1⟩, hp.2⟩
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hd3, card_union_of_disjoint hd12, card_image_of_injective _ Prod.swap_injective,
    pairs_card] at hcard
  change #P3 + 2 * ∑ w ∈ N, deg G W w ≤ #((W ×ˢ W).filter fun p => G.Adj p.1 p.2)
  omega

private lemma exists_good (W : Finset V) (hW : W.Nonempty) :
    ∃ v ∈ W, 0 ≤ 1 - ((deg G W v : ℝ) + 1) * f ((e2 G W : ℝ) / #W) +
      f' ((e2 G W : ℝ) / #W) * (((deg G W v : ℝ) + 1) * ((e2 G W : ℝ) / #W) -
        2 * ∑ w ∈ W.filter (G.Adj v), (deg G W w : ℝ)) := by
  set n : ℝ := ((#W : ℕ) : ℝ)
  have hnpos : 0 < n := by dsimp [n]; exact_mod_cast hW.card_pos
  set d : ℝ := (e2 G W : ℝ) / n
  have hd0 : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsumdeg : ∑ x ∈ W, (deg G W x : ℝ) = n * d := by
    rw [← show (e2 G W : ℝ) = n * d by dsimp [d]; field_simp]
    exact_mod_cast (pairs_card G W W).symm
  have hS : ∑ v ∈ W, ∑ w ∈ W.filter (G.Adj v), (deg G W w : ℝ) = ∑ w ∈ W, (deg G W w : ℝ) ^ 2 := by
    simp_rw [sum_filter]; rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, sq]
    congr 1; exact_mod_cast congrArg Finset.card (by ext v; simp [G.adj_comm] : W.filter (G.Adj · w) = W.filter (G.Adj w))
  by_contra hcon; push Not at hcon
  have hsum := sum_lt_sum_of_nonempty hW hcon
  simp only [sum_const_zero] at hsum
  have hCS : (n * d) ^ 2 ≤ n * ∑ x ∈ W, (deg G W x : ℝ) ^ 2 := by
    rw [← hsumdeg]; exact sq_sum_le_card_mul_sum_sq
  have hsq : n * d ^ 2 ≤ ∑ x ∈ W, (deg G W x : ℝ) ^ 2 :=
    le_of_mul_le_mul_left (by nlinarith) hnpos
  have expand : ∑ v ∈ W, (1 - ((deg G W v : ℝ) + 1) * f d +
      f' d * (((deg G W v : ℝ) + 1) * d - 2 * ∑ w ∈ W.filter (G.Adj v), (deg G W w : ℝ))) =
      n - (n * d + n) * f d + f' d * ((n * d + n) * d - 2 * ∑ x ∈ W, (deg G W x : ℝ) ^ 2) := by
    rw [← hS]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul, mul_one, hsumdeg]
    rfl
  rw [expand] at hsum
  have h1 := mul_le_mul_of_nonpos_left (show (n * d + n) * d - 2 * ∑ x ∈ W, (deg G W x : ℝ) ^ 2 ≤
    (n * d + n) * d - 2 * (n * d ^ 2) by linarith) (f'_nonpos hd0)
  have h2 := mul_nonneg hnpos.le (f_ode hd0)
  nlinarith

private lemma ind (hG : G.CliqueFree 3) : ∀ k, ∀ W : Finset V, #W = k →
    ∃ I ⊆ W, G.IsIndepSet (I : Set V) ∧ (#W : ℝ) * f ((e2 G W : ℝ) / #W) ≤ #I := by
  intro k; induction k using Nat.strong_induction_on with | _ k ih =>
  intro W hWk
  rcases W.eq_empty_or_nonempty with rfl | hW
  · exact ⟨∅, empty_subset _, by simp, by simp⟩
  obtain ⟨v, hvW, hgood⟩ := exists_good G W hW
  set W' := W.filter fun x => x ≠ v ∧ ¬G.Adj v x
  set N := W.filter (G.Adj v)
  have hcompl : W.filter (fun x => ¬(x ≠ v ∧ ¬G.Adj v x)) = insert v N := by
    ext x; simp only [mem_filter, mem_insert, N]
    exact ⟨fun ⟨hx, h⟩ => by by_cases hxv : x = v <;> [exact Or.inl hxv; exact Or.inr ⟨hx, by tauto⟩],
      by rintro (rfl | ⟨hx, h⟩) <;> [exact ⟨hvW, by simp⟩; exact ⟨hx, fun h' => h'.2 h⟩]⟩
  have hcard : #W' + (#N + 1) = #W := by
    rw [← card_insert_of_notMem (by simp [N] : v ∉ N), ← hcompl]; exact card_filter_add_card_filter_not _
  obtain ⟨I', hI'W', hI'ind, hI'⟩ := ih _ (by omega) W' rfl
  have hvI' : v ∉ I' := fun h => (mem_filter.1 (hI'W' h)).2.1 rfl
  refine ⟨insert v I', insert_subset hvW (hI'W'.trans (filter_subset _ _)), ?_, ?_⟩
  · rw [coe_insert]
    exact hI'ind.insert fun u hu _ => let h := (mem_filter.1 (hI'W' hu)).2.2; ⟨h, fun h' => h h'.symm⟩
  · rw [card_insert_of_notMem hvI']; push_cast
    have hremR : (e2 G W' : ℝ) + 2 * ∑ w ∈ N, (deg G W w : ℝ) ≤ e2 G W := by
      exact_mod_cast e2_remove G hG W v
    set n : ℝ := ((#W : ℕ) : ℝ); set n' : ℝ := ((#W' : ℕ) : ℝ); set D : ℝ := ((#N : ℕ) : ℝ)
    set S : ℝ := ∑ w ∈ N, (deg G W w : ℝ)
    have hnn : n = n' + D + 1 := by dsimp [n, n', D]; exact_mod_cast hcard.symm.trans (by ring)
    have hnpos : 0 < n := by dsimp [n]; exact_mod_cast hW.card_pos
    set d : ℝ := (e2 G W : ℝ) / n; set d' : ℝ := (e2 G W' : ℝ) / n'
    have hd0 : 0 ≤ d := by dsimp [d]; positivity
    have he : (e2 G W : ℝ) = n * d := by dsimp [d]; field_simp
    have he' : n' * d' = (e2 G W' : ℝ) := by
      rcases Nat.eq_zero_or_pos #W' with h0 | h0
      · have hW'e : W' = ∅ := card_eq_zero.1 h0
        have : e2 G W' = 0 := by rw [e2, hW'e]; rfl
        simp [n', h0, this]
      · have : n' ≠ 0 := by dsimp [n']; exact_mod_cast h0.ne'
        dsimp [d']; field_simp
    have h1 : n' * (f d + f' d * (d' - d)) ≤ n' * f d' :=
      mul_le_mul_of_nonneg_left (f_tangent hd0 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonpos_left (show n' * d' ≤ n * d - 2 * S by linarith) (f'_nonpos hd0)
    have hgood' : 0 ≤ 1 - (D + 1) * f d + f' d * ((D + 1) * d - 2 * S) := hgood
    have : n * f d = n' * f d + (D + 1) * f d := by rw [hnn]; ring
    have : n' * (f d + f' d * (d' - d)) = n' * f d + f' d * (n' * d') - f' d * (n' * d) := by ring
    have : f' d * (n * d - 2 * S) - f' d * (n' * d) = f' d * ((D + 1) * d - 2 * S) := by rw [hnn]; ring
    linarith

end Graph

end OMA802

open scoped Classical in
theorem OMA.solution : type_of% @Erdos802.erdos_802.variants.r_eq_three := by
  refine ⟨1 / 180, by norm_num, fun n G hG => ?_⟩
  obtain ⟨I, -, hI, hIc⟩ := OMA802.ind G hG _ (univ : Finset (Fin n)) rfl
  have hα : (#I : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
  set t : ℝ := ((G.averageDegree : ℚ) : ℝ)
  have hdeg (x : Fin n) : OMA802.deg G univ x = G.degree x := by
    rw [OMA802.deg, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have hdt : (OMA802.e2 G (univ : Finset (Fin n)) : ℝ) / #(univ : Finset (Fin n)) = t := by
    have he : OMA802.e2 G (univ : Finset (Fin n)) = ∑ x, G.degree x := by
      rw [OMA802.e2, OMA802.pairs_card G univ univ]; simp [hdeg]
    dsimp [t]; rw [he, SimpleGraph.averageDegree]; push_cast; simp
  rw [hdt, card_univ, Fintype.card_fin] at hIc
  have ht0 : 0 ≤ t := by
    rw [show t = ((G.averageDegree : ℚ) : ℝ) from rfl, SimpleGraph.averageDegree]
    exact_mod_cast (show (0 : ℚ) ≤ (∑ v, (G.degree v : ℚ)) / (Fintype.card (Fin n) : ℚ) by positivity)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rcases le_or_gt t 1 with h1 | h1
  · have hle : log t / t ≤ 0 := by
      rcases ht0.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · exact div_nonpos_of_nonpos_of_nonneg (log_nonpos ht0 h1) ht0
    have : (0 : ℝ) ≤ G.indepNum := Nat.cast_nonneg _
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hn0]
  · have hlog8 : log t ≤ log (t + 8) := log_le_log (by linarith) (by linarith)
    have hlog : 0 ≤ log t := log_nonneg h1.le
    have h9 : log t / t ≤ 9 * log (t + 8) / (t + 8) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have key : 1 / 180 * (log t / t) ≤ OMA802.f t := by
      rw [OMA802.f, OMA802.φ, show log (t + 8) / (t + 8) / 20 = 1 / 180 * (9 * log (t + 8) / (t + 8)) by ring]; linarith
    have := mul_le_mul_of_nonneg_right key hn0
    linarith
