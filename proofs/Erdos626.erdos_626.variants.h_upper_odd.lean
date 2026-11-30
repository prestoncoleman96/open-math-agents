import FormalConjectures.ErdosProblems.«626»

open SimpleGraph

namespace OMA626
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

private lemma short_cycle_of_two_paths : ∀ {x v : V} (P Q : G.Walk x v), P.IsPath → Q.IsPath → P ≠ Q →
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length ≤ P.length + Q.length := by
  intro x v P
  induction P with
  | nil => intro Q _ hQ hne; exact absurd (Walk.isPath_iff_eq_nil.mp hQ).symm hne
  | @cons x u v h P' ih =>
    intro Q hP hQ hne
    cases Q with
    | nil => exact absurd (Walk.isPath_iff_eq_nil.mp hP) (by simp)
    | @cons _ w _ h2 Q' =>
      rw [Walk.cons_isPath_iff] at hP hQ
      by_cases huw : u = w
      · subst huw
        obtain ⟨z, c, hc, hl⟩ := ih Q' hP.1 hQ.1 (by rintro rfl; exact hne rfl)
        exact ⟨z, c, hc, by simp only [Walk.length_cons]; omega⟩
      · let W : G.Walk u x := P'.append (Q'.reverse.concat h2.symm)
        have hW : s(x, u) ∉ W.edges := fun hmem => by
          simp only [W, Walk.edges_append, Walk.edges_concat, Walk.edges_reverse, List.mem_append,
            List.concat_eq_append, List.mem_reverse, List.mem_singleton] at hmem
          rcases hmem with h1 | h1 | h1
          · exact hP.2 (P'.fst_mem_support_of_mem_edges h1)
          · exact hQ.2 (Q'.fst_mem_support_of_mem_edges h1)
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨-, h3⟩ | ⟨-, h3⟩
            · exact G.ne_of_adj h h3.symm
            · exact huw h3
        refine ⟨x, Walk.cons h W.bypass, (Walk.cons_isCycle_iff _ _).mpr
          ⟨W.bypass_isPath, fun hm => hW (W.edges_bypass_subset_edges hm)⟩, ?_⟩
        have h1 := W.length_bypass_le_length
        have h2 : W.length = P'.length + Q'.length + 1 := by
          simp only [W, Walk.length_append, Walk.length_concat, Walk.length_reverse]; omega
        simp only [Walk.length_cons]; omega

private def restr (G : SimpleGraph V) (T : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ T ∧ b ∈ T
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

open Classical in
private lemma big_indep [Fintype V] (k D : ℕ) (hk : 1 ≤ k)
    (hgirth : ∀ (u : V) (c : G.Walk u u), c.IsCycle → 2 * k ≤ c.length)
    (T : Finset V) (hT : T.Nonempty) (hdeg : ∀ v ∈ T, D + 1 ≤ (T.filter (G.Adj v)).card) :
    ∃ I ⊆ T, D ^ (k - 1) ≤ I.card ∧ ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y := by
  classical
  obtain ⟨v, hv⟩ := hT
  let H := restr G T
  have hadjH {x y} (hx : x ∈ T) (hy : y ∈ T) (h : G.Adj x y) : H.Adj x y := ⟨h, hx, hy⟩
  have hle : H ≤ G := fun _ _ h => h.1
  have huniq : ∀ {x : V} (P Q : H.Walk x v), P.IsPath → Q.IsPath → P.length + Q.length < 2 * k → P = Q := by
    intro x P Q hP hQ hl; by_contra hne
    obtain ⟨u, c, hc, hcl⟩ := short_cycle_of_two_paths P Q hP hQ hne
    have := hgirth u (c.mapLe hle) (hc.mapLe hle); rw [Walk.length_mapLe] at this; omega
  let S (j : ℕ) : Finset V := T.filter fun x => ∃ p : H.Walk x v, p.IsPath ∧ p.length = j
  have grow (j : ℕ) (hj : j + 2 ≤ k) : D * (S j).card ≤ (S (j + 1)).card := by
    choose pth hpth using fun x (hx : x ∈ S j) => (Finset.mem_filter.mp hx).2
    let E (x : {x // x ∈ S j}) : Finset V := (T.filter (G.Adj x.1)).filter (· ∉ (pth x.1 x.2).support)
    have hEsub : (S j).attach.biUnion E ⊆ S (j + 1) := fun y hy => by
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, E, Finset.mem_filter] at hy
      obtain ⟨⟨x, hx⟩, ⟨hyT, hxy⟩, hns⟩ := hy
      exact Finset.mem_filter.mpr ⟨hyT, Walk.cons (hadjH hyT (Finset.mem_filter.mp hx).1 hxy.symm) (pth x hx),
        (Walk.cons_isPath_iff _ _).mpr ⟨(hpth x hx).1, hns⟩, by rw [Walk.length_cons, (hpth x hx).2]⟩
    have hEdisj : ∀ a ∈ (S j).attach, ∀ b ∈ (S j).attach, a ≠ b → Disjoint (E a) (E b) := fun a _ b _ hab =>
      Finset.disjoint_left.mpr fun y hya hyb => by
        simp only [E, Finset.mem_filter] at hya hyb
        let Pa := Walk.cons (hadjH hya.1.1 (Finset.mem_filter.mp a.2).1 hya.1.2.symm) (pth a.1 a.2)
        let Pb := Walk.cons (hadjH hyb.1.1 (Finset.mem_filter.mp b.2).1 hyb.1.2.symm) (pth b.1 b.2)
        have hPal : Pa.length = j + 1 := (hpth a.1 a.2).2 ▸ rfl
        have hPbl : Pb.length = j + 1 := (hpth b.1 b.2).2 ▸ rfl
        have heq := huniq Pa Pb ((Walk.cons_isPath_iff _ _).mpr ⟨(hpth _ _).1, hya.2⟩)
          ((Walk.cons_isPath_iff _ _).mpr ⟨(hpth _ _).1, hyb.2⟩) (by omega)
        have h1 := congrArg (·.getVert 1) heq
        simp only [Pa, Pb, Walk.getVert_cons_succ, Walk.getVert_zero] at h1
        exact hab (Subtype.ext h1)
    have hEcard (x : {x // x ∈ S j}) : D ≤ (E x).card := by
      rcases x with ⟨x, hx⟩; have hxT := (Finset.mem_filter.mp hx).1; have hp := hpth x hx
      have hone : ((T.filter (G.Adj x)).filter (· ∈ (pth x hx).support)).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        suffices hh : ∀ y ∈ (T.filter (G.Adj x)).filter (· ∈ (pth x hx).support), y = (pth x hx).getVert 1 from
          fun a ha b hb => (hh a ha).trans (hh b hb).symm
        intro y hy; simp only [Finset.mem_filter] at hy; obtain ⟨⟨hyT, hxy⟩, hys⟩ := hy
        have hxq : x ∉ ((pth x hx).dropUntil y hys).support := fun hxq => by
          have hnd := hp.1.support_nodup
          rw [← (pth x hx).take_spec hys, Walk.support_append] at hnd
          rw [← Walk.cons_tail_support] at hxq
          rcases List.mem_cons.mp hxq with h | h
          · exact G.ne_of_adj hxy h
          · exact List.disjoint_of_nodup_append hnd ((pth x hx).takeUntil y hys).start_mem_support h
        let Q := Walk.cons (hadjH hxT hyT hxy) ((pth x hx).dropUntil y hys)
        have hql : ((pth x hx).dropUntil y hys).length ≤ j := hp.2 ▸ (pth x hx).length_dropUntil_le_length hys
        have hQl : Q.length = ((pth x hx).dropUntil y hys).length + 1 := rfl
        have h2 := congrArg (·.getVert 1) (huniq Q (pth x hx)
          ((Walk.cons_isPath_iff _ _).mpr ⟨hp.1.dropUntil hys, hxq⟩) hp.1 (by omega))
        simpa only [Q, Walk.getVert_cons_succ, Walk.getVert_zero] using h2
      have := Finset.card_filter_add_card_filter_not (s := T.filter (G.Adj x)) (· ∈ (pth x hx).support)
      have := hdeg x hxT; show D ≤ ((T.filter (G.Adj x)).filter (· ∉ (pth x hx).support)).card; omega
    calc D * (S j).card = ∑ _ ∈ (S j).attach, D := by simp [mul_comm]
      _ ≤ ∑ x ∈ (S j).attach, (E x).card := Finset.sum_le_sum fun x _ => hEcard x
      _ = ((S j).attach.biUnion E).card := (Finset.card_biUnion hEdisj).symm
      _ ≤ _ := Finset.card_le_card hEsub
  have size : ∀ j, j + 1 ≤ k → D ^ j ≤ (S j).card := by
    intro j; induction j with
    | zero => intro _; simpa using Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, Walk.nil, .nil, rfl⟩⟩
    | succ j ih => intro hj; rw [pow_succ']; exact (Nat.mul_le_mul_left D (ih (by omega))).trans (grow j (by omega))
  refine ⟨S (k - 1), Finset.filter_subset _ _, size (k - 1) (by omega), fun x hx y hy hxy => ?_⟩
  obtain ⟨hxT, px, hpx, hlx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyT, py, hpy, hly⟩ := Finset.mem_filter.mp hy
  by_cases hxs : x ∈ py.support
  · have hlen : (py.dropUntil x hxs).length + 1 ≤ py.length := by
      have h1 := congrArg Walk.length (py.take_spec hxs); rw [Walk.length_append] at h1
      have h2 : (py.takeUntil x hxs).length ≠ 0 := fun h0 => G.ne_of_adj hxy (Walk.eq_of_length_eq_zero h0).symm
      omega
    have := huniq (py.dropUntil x hxs) px (hpy.dropUntil hxs) hpx (by omega)
    rw [this] at hlen; omega
  · let Q := Walk.cons (hadjH hxT hyT hxy) py
    have hQl : Q.length = py.length + 1 := rfl
    have h3 := congrArg Walk.length (huniq Q px ((Walk.cons_isPath_iff _ _).mpr ⟨hpy, hxs⟩) hpx (by omega))
    omega

private lemma color_bound [Fintype V] (k D : ℕ) (hk : 1 ≤ k)
    (hgirth : ∀ (u : V) (c : G.Walk u u), c.IsCycle → 2 * k ≤ c.length) :
    ∀ r (T : Finset V), T.card ≤ D ^ (k - 1) * r →
      ∃ c : V → Fin (r + D + 1), ∀ u ∈ T, ∀ w ∈ T, G.Adj u w → c u ≠ c w := by
  classical
  intro r; induction r with
  | zero => intro T hT; exact ⟨fun _ => 0, by simp [Finset.card_eq_zero.mp (by simpa using hT)]⟩
  | succ r ihr =>
    intro T; induction T using Finset.strongInduction with
    | H T ih =>
      intro hT
      by_cases hsp : ∃ v ∈ T, (T.filter (G.Adj v)).card ≤ D
      · obtain ⟨v, hvT, hv⟩ := hsp
        obtain ⟨c, hc⟩ := ih (T.erase v) (Finset.erase_ssubset hvT)
          ((Finset.card_le_card (Finset.erase_subset _ _)).trans hT)
        have hlt : ((T.filter (G.Adj v)).image c).card < (Finset.univ : Finset (Fin (r + 1 + D + 1))).card :=
          (Finset.card_image_le.trans hv).trans_lt (by simp)
        obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have hnv (y : V) (hy : y ∈ T) (hvy : G.Adj v y) : col ≠ c y := fun h =>
          hcol (h ▸ Finset.mem_image_of_mem _ (by simp [hy, hvy]))
        refine ⟨Function.update c v col, fun u hu w hw huw => ?_⟩
        by_cases huv : u = v
        · subst huv; rw [Function.update_self, Function.update_of_ne (G.ne_of_adj huw).symm]; exact hnv w hw huw
        by_cases hwv : w = v
        · subst hwv; rw [Function.update_self, Function.update_of_ne huv]; exact (hnv u hu huw.symm).symm
        rw [Function.update_of_ne huv, Function.update_of_ne hwv]
        exact hc u (by simp [hu, huv]) w (by simp [hw, hwv]) huw
      · push Not at hsp
        rcases T.eq_empty_or_nonempty with rfl | hne
        · exact ⟨fun _ => 0, by simp⟩
        obtain ⟨I, hIT, hIcard, hI⟩ := big_indep k D hk hgirth T hne fun v hv => hsp v hv
        have hcard : (T \ I).card ≤ D ^ (k - 1) * r := by
          have := Finset.card_sdiff_add_card_eq_card hIT; rw [Nat.mul_succ] at hT; omega
        obtain ⟨c, hc⟩ := ihr (T \ I) hcard
        refine ⟨fun x => if x ∈ I then ⟨r + D + 1, by omega⟩ else ⟨(c x).1, by omega⟩, fun u hu w hw huw => ?_⟩
        by_cases huI : u ∈ I <;> by_cases hwI : w ∈ I
        · exact absurd huw (hI u huI w hwI)
        · simp only [huI, hwI, if_true, if_false]; intro h; have h1 := congrArg Fin.val h; simp at h1; have := (c w).isLt; omega
        · simp only [huI, hwI, if_true, if_false]; intro h; have h1 := congrArg Fin.val h; simp at h1; have := (c u).isLt; omega
        · simp only [huI, hwI, if_false]; intro h
          exact hc u (by simp [hu, huI]) w (by simp [hw, hwI]) huw (Fin.ext (by simpa using congrArg Fin.val h))

private lemma h_le (k n D : ℕ) (hk : 1 ≤ k) (hD : n ≤ D ^ k) :
    Erdos626.h (2 * k - 1) n ≤ 2 * D + 1 := by
  classical
  unfold Erdos626.h
  by_cases hne : {c : ℕ | ∃ G : SimpleGraph (Fin n), ((2 * k - 1 : ℕ) : ℕ∞) < G.egirth ∧ G.chromaticNumber = c}.Nonempty
  swap; · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
  refine csSup_le hne ?_; rintro c ⟨G, hG, hc⟩
  have hgirth (u : Fin n) (w : G.Walk u u) (hw : w.IsCycle) : 2 * k ≤ w.length := by
    have h1 : ((2 * k : ℕ) : ℕ∞) ≤ G.egirth := by
      rw [show 2 * k = (2 * k - 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
      exact Order.add_one_le_of_lt hG
    exact_mod_cast le_egirth.mp h1 u w hw
  obtain ⟨col, hcol⟩ := color_bound (G := G) k D hk hgirth D Finset.univ (by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hD.trans_eq (by rw [← pow_succ, Nat.sub_add_cancel hk]))
  have hcolor : G.Colorable (D + D + 1) := ⟨Coloring.mk col fun {u w} huw => hcol u (by simp) w (by simp) huw⟩
  have hle : c ≤ D + D + 1 := by have := hcolor.chromaticNumber_le; rw [hc] at this; exact_mod_cast this
  omega

end OMA626

open Filter in
theorem OMA.solution : type_of% @Erdos626.erdos_626.variants.h_upper_odd := by
  rintro m ⟨j, rfl⟩ ε hε
  have hev : ∀ᶠ n : ℕ in atTop, (5 : ℝ) ≤ (n : ℝ) ^ ε :=
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 5
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hexp : 2 / (((2 * j + 1 : ℕ) : ℝ) + 1) = 1 / ((j + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
  rw [hexp]
  set a : ℝ := (n : ℝ) ^ (1 / ((j + 1 : ℕ) : ℝ))
  set D : ℕ := ⌈a⌉₊
  have ha1 : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
  have hD : n ≤ D ^ (j + 1) := by
    have h1 : (n : ℝ) = a ^ (j + 1) := by
      rw [show a = (n : ℝ) ^ (1 / ((j + 1 : ℕ) : ℝ)) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
        one_div_mul_cancel (by positivity), Real.rpow_one]
    have h2 : (n : ℝ) ≤ ((D ^ (j + 1) : ℕ) : ℝ) := by
      push_cast; rw [h1]; exact pow_le_pow_left₀ (by linarith) (Nat.le_ceil a) _
    exact_mod_cast h2
  have hhR : (Erdos626.h (2 * j + 1) n : ℝ) ≤ 2 * D + 1 := by
    exact_mod_cast (by simpa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] using OMA626.h_le (j + 1) n D (by omega) hD)
  have hDa : (D : ℝ) < a + 1 := Nat.ceil_lt_add_one (by linarith)
  rw [Real.rpow_add hn0]
  calc (Erdos626.h (2 * j + 1) n : ℝ) ≤ 2 * D + 1 := hhR
    _ ≤ 5 * a := by linarith
    _ ≤ a * (n : ℝ) ^ ε := by nlinarith
