import FormalConjectures.ErdosProblems.«1087»

open Filter Asymptotics Finset Erdos1087
open scoped EuclideanGeometry

namespace OMA1087

private lemma two_circles (P : Finset ℝ²) {c₁ c₂ : ℝ²} (hc : c₁ ≠ c₂) (r₁ r₂ : ℝ) :
    #(P.filter fun p => dist p c₁ = r₁ ∧ dist p c₂ = r₂) ≤ 2 := by
  by_contra h
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := two_lt_card.1 (not_le.1 h)
  simp only [mem_filter] at ha hb hc'
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
    hc hab ha.2.1 hb.2.1 hc'.2.1 ha.2.2 hb.2.2 hc'.2.2 with h1 | h1
  · exact hac h1.symm
  · exact hbc h1.symm

private lemma cfp {α β : Type*} (Y : Finset β) (X : Finset α) (q : β → α → Prop)
    [∀ b a, Decidable (q b a)] :
    #((Y ×ˢ X).filter fun p => q p.1 p.2) = ∑ y ∈ Y, #(X.filter fun x => q y x) := by
  simp only [card_filter, sum_product]

private lemma kst {α β : Type*} [DecidableEq α] (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] (k : ℕ)
    (h : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → #(Y.filter fun y => R x y ∧ R x' y) ≤ k) :
    (∑ y ∈ Y, #(X.filter fun x => R x y)) ^ 2 ≤
      #Y * (∑ y ∈ Y, #(X.filter fun x => R x y) + #X * #X * k) := by
  refine sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_left _ ?_)
  have hsq : ∑ y ∈ Y, #(X.filter fun x => R x y) ^ 2 =
      ∑ x ∈ X, ∑ x' ∈ X, #(Y.filter fun y => R x y ∧ R x' y) := by
    simp only [card_filter, sq, sum_mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun x' _ => sum_congr rfl fun y _ => by
      by_cases h1 : R x y <;> by_cases h2 : R x' y <;> simp [h1, h2]
  rw [hsq, show ∑ y ∈ Y, #(X.filter fun x => R x y) = ∑ x ∈ X, #(Y.filter fun y => R x y) by
    simp only [card_filter]; rw [sum_comm]]
  calc _ ≤ ∑ x ∈ X, (#(Y.filter fun y => R x y) + #X * k) := sum_le_sum fun x hx => by
          rw [← add_sum_erase X _ hx]; refine Nat.add_le_add (by simp) ?_
          exact (sum_le_sum fun x' hx' => h x hx x' (mem_of_mem_erase hx') (ne_of_mem_erase hx').symm).trans
            (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ card_erase_le)
    _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_assoc]

private lemma arith {I a b : ℕ} (h : I ^ 2 ≤ a * (I + b * 2)) (hab : a ≤ b) :
    I ^ 2 ≤ 4 * (a * b) := by
  have ha2 : a * a ≤ a * b := Nat.mul_le_mul_left a hab
  zify at h ha2 ⊢
  nlinarith [sq_nonneg (2 * (a : ℤ) - I)]

private noncomputable def isoS (P : Finset ℝ²) : Finset ((ℝ² × ℝ²) × ℝ²) :=
  (((P ×ˢ P).filter fun yz => yz.1 ≠ yz.2) ×ˢ P).filter fun t => dist t.2 t.1.1 = dist t.2 t.1.2

private noncomputable def eqS (P : Finset ℝ²) : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) :=
  ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun t => dist t.2.1 t.2.2 = dist t.1.1 t.1.2

private lemma iso_bound (P : Finset ℝ²) : #(isoS P) ^ 2 ≤ 4 * #P ^ 5 := by
  classical
  set Y := (P ×ˢ P).filter fun yz : ℝ² × ℝ² => yz.1 ≠ yz.2
  have h1 : #(isoS P) ^ 2 ≤ #P ^ 2 * (#(isoS P) + #P ^ 3 * 2) := by
    rw [isoS, cfp Y P (fun yz x => dist x yz.1 = dist x yz.2)]
    refine (kst P Y (fun x yz => dist x yz.1 = dist x yz.2) (2 * #P) fun x _ x' _ hxx' => ?_).trans ?_
    · calc #(Y.filter fun yz => dist x yz.1 = dist x yz.2 ∧ dist x' yz.1 = dist x' yz.2)
          ≤ #((P ×ˢ P).filter fun yz : ℝ² × ℝ² =>
              dist yz.2 x = dist yz.1 x ∧ dist yz.2 x' = dist yz.1 x') := card_le_card fun yz hyz => by
                simp only [Y, mem_filter] at hyz ⊢
                exact ⟨hyz.1.1, by rw [dist_comm yz.2, dist_comm yz.1]; exact hyz.2.1.symm,
                  by rw [dist_comm yz.2, dist_comm yz.1]; exact hyz.2.2.symm⟩
        _ = ∑ y ∈ P, #(P.filter fun z => dist z x = dist y x ∧ dist z x' = dist y x') :=
            cfp P P (fun y z => dist z x = dist y x ∧ dist z x' = dist y x')
        _ ≤ ∑ _ ∈ P, 2 := sum_le_sum fun _ _ => two_circles P hxx' _ _
        _ = 2 * #P := by rw [sum_const, smul_eq_mul, mul_comm]
    · rw [show #P * #P * (2 * #P) = #P ^ 3 * 2 by ring]
      exact Nat.mul_le_mul_right _ (by rw [sq, ← card_product]; exact card_filter_le _ _)
  have h23 : #P ^ 2 ≤ #P ^ 3 := by
    rcases Nat.eq_zero_or_pos #P with h | h <;> [simp [h]; exact Nat.pow_le_pow_right h (by omega)]
  simpa [show #P ^ 2 * #P ^ 3 = #P ^ 5 by ring] using arith h1 h23

private lemma eq_bound (P : Finset ℝ²) : #(eqS P) ^ 2 ≤ 4 * #P ^ 7 := by
  classical
  have hm (d : ℝ) : #((P ×ˢ P).filter fun xy : ℝ² × ℝ² => dist xy.1 xy.2 = d) ^ 2 ≤ 4 * #P ^ 3 := by
    have hk := kst P P (fun x y => dist y x = d) 2 fun x _ x' _ hxx' => two_circles P hxx' d d
    rw [← cfp P P (fun y x => dist y x = d), show #P * #P * 2 = #P ^ 2 * 2 by ring] at hk
    simpa [show #P * #P ^ 2 = #P ^ 3 by ring] using arith hk (Nat.le_self_pow (by omega) _)
  rw [eqS, cfp (P ×ˢ P) (P ×ˢ P) (fun zw xy => dist xy.1 xy.2 = dist zw.1 zw.2)]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  calc #(P ×ˢ P) * ∑ zw ∈ P ×ˢ P,
        #((P ×ˢ P).filter fun xy : ℝ² × ℝ² => dist xy.1 xy.2 = dist zw.1 zw.2) ^ 2
      ≤ #(P ×ˢ P) * ∑ _ ∈ P ×ˢ P, 4 * #P ^ 3 := Nat.mul_le_mul_left _ (sum_le_sum fun _ _ => hm _)
    _ = 4 * #P ^ 7 := by rw [sum_const, smul_eq_mul, card_product]; ring

private lemma exists_pairs {S : Finset ℝ²} (h : HasRepeatedDistance S) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, a ≠ b ∧ c ≠ d ∧ s(a, b) ≠ s(c, d) ∧ dist a b = dist c d := by
  classical
  by_contra hcon; push Not at hcon
  apply lt_irrefl (S.card.choose 2)
  refine lt_of_le_of_lt ?_ h
  rw [← Sym2.card_image_offDiag]
  unfold distinctDistances distanceSet
  refine card_le_card_of_injOn (Sym2.lift ⟨dist, dist_comm⟩) ?_ ?_
  · rintro _ he; simp only [coe_image, Set.mem_image, mem_coe] at he ⊢
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := he; exact ⟨(a, b), hab, rfl⟩
  · intro e₁ he₁ e₂ he₂ heq
    simp only [coe_image, Set.mem_image, mem_coe] at he₁ he₂
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := he₁; obtain ⟨⟨c, d⟩, hcd, rfl⟩ := he₂
    simp only [mem_offDiag] at hab hcd
    by_contra hne; exact hcon a hab.1 b hab.2.1 c hcd.1 d hcd.2.1 hab.2.2 hcd.2.2 hne heq

private lemma eq4 {S : Finset ℝ²} (hS : #S = 4) {x y z w : ℝ²} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (hw : w ∈ S) (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z)
    (hyw : y ≠ w) (hzw : z ≠ w) : ({x, y, z, w} : Finset ℝ²) = S := by
  classical
  refine eq_of_subset_of_card_le ?_ ?_
  · intro p hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption
  · rw [hS, card_insert_of_notMem (by simp [hxy, hxz, hxw]), card_insert_of_notMem (by simp [hyz, hyw]), card_pair hzw]

private lemma degenerate_le (P : Finset ℝ²) : degenerateCount P ≤ #(isoS P) * #P + #(eqS P) := by
  classical
  unfold degenerateCount
  let g1 : ((ℝ² × ℝ²) × ℝ²) × ℝ² → Finset ℝ² := fun t => {t.1.2, t.1.1.1, t.1.1.2, t.2}
  let g2 : (ℝ² × ℝ²) × (ℝ² × ℝ²) → Finset ℝ² := fun t => {t.2.1, t.2.2, t.1.1, t.1.2}
  have hsub : (P.powersetCard 4).filter HasRepeatedDistance ⊆
      ((isoS P ×ˢ P).image g1) ∪ ((eqS P).image g2) := by
    intro S hS
    rw [mem_filter, mem_powersetCard] at hS
    obtain ⟨⟨hSP, hS4⟩, hrep⟩ := hS
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, hdist⟩ := exists_pairs hrep
    have hiso (x y z : ℝ²) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hyz : y ≠ z) (hxyz : dist x y = dist x z) :
        S ∈ ((isoS P ×ˢ P).image g1) ∪ ((eqS P).image g2) := by
      have hxy : x ≠ y := by rintro rfl; exact hyz (dist_eq_zero.1 (by simpa using hxyz.symm))
      have hxz : x ≠ z := by rintro rfl; exact hyz (dist_eq_zero.1 (by simpa using hxyz)).symm
      obtain ⟨w, hwS, hw⟩ := exists_mem_notMem_of_card_lt_card (card_le_three.trans_lt (by omega : 3 < #S))
      simp only [mem_insert, mem_singleton, not_or] at hw
      refine mem_union_left _ (mem_image.2 ⟨(((y, z), x), w), ?_,
        eq4 hS4 hx hy hz hwS hxy hxz (Ne.symm hw.1) hyz (Ne.symm hw.2.1) (Ne.symm hw.2.2)⟩)
      simp [isoS, hSP hx, hSP hy, hSP hz, hSP hwS, hyz, hxyz]
    by_cases hac : a = c
    · subst hac; exact hiso a b d ha hb hd (by rintro rfl; exact hne rfl) hdist
    by_cases had : a = d
    · subst had; exact hiso a b c ha hb hc (by rintro rfl; exact hne Sym2.eq_swap) (by rw [hdist, dist_comm])
    by_cases hbc : b = c
    · subst hbc; exact hiso b a d hb ha hd had (by rw [dist_comm, hdist])
    by_cases hbd : b = d
    · subst hbd; exact hiso b a c hb ha hc hac (by rw [dist_comm, hdist, dist_comm])
    exact mem_union_right _ (mem_image.2 ⟨((c, d), (a, b)),
      by simp [eqS, hSP ha, hSP hb, hSP hc, hSP hd, hdist],
      eq4 hS4 ha hb hc hd hab hac had hbc hbd hcd⟩)
  calc #((P.powersetCard 4).filter HasRepeatedDistance)
      ≤ #(((isoS P ×ˢ P).image g1) ∪ ((eqS P).image g2)) := card_le_card hsub
    _ ≤ #((isoS P ×ˢ P).image g1) + #((eqS P).image g2) := card_union_le _ _
    _ ≤ #(isoS P ×ˢ P) + #(eqS P) := Nat.add_le_add card_image_le card_image_le
    _ = #(isoS P) * #P + #(eqS P) := by rw [card_product]

private lemma f_sq (n : ℕ) : f n ^ 2 ≤ 16 * n ^ 7 := by
  have hle : f n ≤ Nat.sqrt (16 * n ^ 7) := by
    refine csSup_le' ?_; rintro m ⟨P, rfl, rfl⟩
    rw [Nat.le_sqrt']
    have h1 := degenerate_le P; have h2 := iso_bound P; have h3 := eq_bound P
    have h4 : (#(isoS P) * #P) ^ 2 ≤ 4 * #P ^ 7 := by
      calc (#(isoS P) * #P) ^ 2 = #(isoS P) ^ 2 * #P ^ 2 := by ring
        _ ≤ 4 * #P ^ 5 * #P ^ 2 := Nat.mul_le_mul_right _ h2
        _ = 4 * #P ^ 7 := by ring
    have h5 : degenerateCount P ^ 2 ≤ (#(isoS P) * #P + #(eqS P)) ^ 2 := Nat.pow_le_pow_left h1 2
    have h6 : (#(isoS P) * #P + #(eqS P)) ^ 2 ≤ 2 * ((#(isoS P) * #P) ^ 2 + #(eqS P) ^ 2) := by
      zify; nlinarith [sq_nonneg ((#(isoS P) : ℤ) * #P - #(eqS P))]
    omega
  exact (Nat.pow_le_pow_left hle 2).trans (Nat.sqrt_le' _)

end OMA1087

theorem OMA.solution : type_of% @Erdos1087.erdos_1087.variants.upper := by
  refine IsBigO.of_bound 4 (Eventually.of_forall fun n => ?_)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpow : ((n : ℝ) ^ (7 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 7 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn]; norm_num
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hn _)]
  refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).1 ?_
  rw [mul_pow, hpow]
  exact_mod_cast (by norm_num [OMA1087.f_sq n] : f n ^ 2 ≤ 16 * n ^ 7)
