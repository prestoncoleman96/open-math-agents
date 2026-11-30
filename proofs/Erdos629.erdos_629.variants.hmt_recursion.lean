import FormalConjectures.ErdosProblems.«629»

open SimpleGraph
open scoped BigOperators

namespace OMA629

private lemma choosable_mono {V : Type*} {G : SimpleGraph V} {k l : ℕ}
    (hkl : k ≤ l) (hk : G.IsKChoosable k) : G.IsKChoosable l := fun L hL => by
  choose M hMs hMc using fun v => Finset.exists_subset_card_eq (n := k) (by rw [hL]; exact hkl)
  obtain ⟨C, hC⟩ := hk M hMc
  exact ⟨C, fun v => hMs v (hC v)⟩

private lemma finite_choosable {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsKChoosable (Fintype.card V) := fun L hL => by
  have hHall (S : Finset V) : S.card ≤ (S.biUnion L).card := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    · exact (Finset.card_le_univ S).trans <| (hL v).symm.trans_le <|
        Finset.card_le_card fun c hc => Finset.mem_biUnion.mpr ⟨v, hv, hc⟩
  obtain ⟨c, hci, hcm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hHall
  exact ⟨Coloring.mk c fun h => hci.ne h.ne, hcm⟩

private lemma exists_graph_of_obs {V : Type} [Fintype V] (k : ℕ) (side : V → Bool)
    (L : V → Finset ℕ) (hsize : ∀ v, (L v).card = k)
    (hbad : ∀ f : ℕ → Bool, ∃ v, ∀ c ∈ L v, f c ≠ side v) :
    ∃ G : SimpleGraph (Fin (Fintype.card V)), G.Colorable 2 ∧ k < G.listChromaticNumber := by
  classical
  let e := (Fintype.equivFin V).symm
  let G : SimpleGraph (Fin (Fintype.card V)) :=
    { Adj := fun x y => side (e x) ≠ side (e y)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  have hbip : G.Colorable 2 := ⟨Coloring.mk (fun x => finTwoEquiv.symm (side (e x)))
    fun hadj heq => hadj (finTwoEquiv.symm.injective heq)⟩
  have hnot : ¬G.IsKChoosable k := fun h => by
    obtain ⟨C, hC⟩ := h (fun x => L (e x)) (fun x => hsize (e x))
    let f (c : ℕ) : Bool := if ∃ x, side (e x) = true ∧ C x = c then true else false
    obtain ⟨v, hv⟩ := hbad f
    let x := e.symm v
    have hx : e x = v := e.apply_symm_apply v
    apply hv (C x) (hx ▸ hC x)
    cases hs : side v
    · apply if_neg; rintro ⟨y, hy, heq⟩
      exact C.valid (show side (e y) ≠ side (e x) by simp [hy, hx, hs]) heq
    · exact if_pos ⟨x, hx.symm ▸ hs, rfl⟩
  refine ⟨G, hbip, ?_⟩
  by_contra! hle
  exact hnot (choosable_mono hle (Nat.sInf_mem (s := {j : ℕ | G.IsKChoosable j}) ⟨_, finite_choosable G⟩))

private lemma old_obs (q : ℕ) :
    ∃ (side : Fin (Erdos629.n q) → Bool) (L : Fin (Erdos629.n q) → Finset ℕ),
      (∀ v, (L v).card = q) ∧ (∀ f : ℕ → Bool, ∃ v, ∀ c ∈ L v, f c ≠ side v) := by
  classical
  have hne : {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ q < G.listChromaticNumber}.Nonempty := by
    let V := Bool × {s : Finset (Fin (2 * q - 1)) // s.card = q}
    refine ⟨Fintype.card V, exists_graph_of_obs q Prod.fst (fun v => v.2.1.map Fin.valEmbedding)
      (fun v => by rw [Finset.card_map, v.2.2]) fun f => ?_⟩
    let A : Finset (Fin (2 * q - 1)) := Finset.univ.filter fun x => f x.1 = false
    by_cases hA : q ≤ A.card
    · obtain ⟨s, hsA, hsc⟩ := Finset.exists_subset_card_eq hA
      refine ⟨(true, ⟨s, hsc⟩), fun c hc => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hc
      simp [(Finset.mem_filter.mp (hsA hx)).2]
    · have hB : q ≤ (Finset.univ \ A).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨s, hsB, hsc⟩ := Finset.exists_subset_card_eq hB
      refine ⟨(false, ⟨s, hsc⟩), fun c hc => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hc
      have hna := (Finset.mem_sdiff.mp (hsB hx)).2
      exact fun h => hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  obtain ⟨G, ⟨D⟩, hChrom⟩ := Nat.sInf_mem hne
  have hBad : ¬G.IsKChoosable q := fun h => (not_le_of_gt hChrom) (Nat.sInf_le h)
  obtain ⟨L, hL, hNo⟩ : ∃ L : Fin (Erdos629.n q) → Finset ℕ,
      (∀ v, (L v).card = q) ∧ ¬∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v := by
    by_contra h; exact hBad fun L hL => by_contra fun hC => h ⟨L, hL, hC⟩
  refine ⟨fun v => decide (D v = 0), L, hL, fun f => ?_⟩
  by_contra! hall
  choose col hMem hSide using hall
  have hInj : Function.Injective (fun d : Fin 2 => decide (d = 0)) := by decide
  exact hNo ⟨Coloring.mk col fun hAdj hEq =>
    D.valid hAdj (hInj ((hSide _).symm.trans ((congrArg f hEq).trans (hSide _)))), hMem⟩

private def wordSide {k : ℕ} (f : Fin k → Bool) : Bool := ∑ i, f i
private def wordPick {k : ℕ} (f : Fin k → Bool) (i : Fin k) : Bool := if wordSide f then f i else !(f i)

private lemma exists_word {k : ℕ} (χ : Fin k → Bool → Bool) (b : Bool)
    (hχ : ∀ j, ∃ x, χ j x = b) : ∃ w : Fin k → Bool, ∀ j, χ j (wordPick w j) ≠ wordSide w := by
  by_cases hmono : ∃ j₀, ∀ x, χ j₀ x = b
  · obtain ⟨j₀, hj₀⟩ := hmono
    have hex (j : Fin k) : ∃ x, χ j (if !b then x else !x) = b := by
      obtain ⟨x, hx⟩ := hχ j; cases b <;> [exact ⟨x, hx⟩; exact ⟨!x, by simpa using hx⟩]
    choose f hf using hex
    have hflip : wordSide (Function.update f j₀ (!(f j₀))) = !(wordSide f) := by
      unfold wordSide
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀), ← Finset.sum_erase_add _ f (Finset.mem_univ j₀)]
      have : ∑ i ∈ Finset.univ.erase j₀, Function.update f j₀ (!(f j₀)) i = ∑ i ∈ Finset.univ.erase j₀, f i :=
        Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      rw [this, Function.update_self]; generalize (∑ i ∈ Finset.univ.erase j₀, f i) = a
      cases a <;> cases f j₀ <;> decide
    let w := if wordSide f = !b then f else Function.update f j₀ (!(f j₀))
    have hw : wordSide w = !b := by
      dsimp [w]; split_ifs with hs
      · exact hs
      · rw [hflip]; cases b <;> cases h : wordSide f <;> simp_all
    refine ⟨w, fun j => ?_⟩
    have hval : χ j (wordPick w j) = b := by
      rw [wordPick, hw]
      by_cases hs : wordSide f = !b
      · simpa [w, hs] using hf j
      · by_cases hj : j = j₀
        · subst hj; exact hj₀ _
        · simpa [w, hs, Function.update_of_ne hj] using hf j
    rw [hval, hw]; cases b <;> decide
  · push Not at hmono
    have hex0 (j : Fin k) : ∃ x, χ j x = false := by
      cases b
      · exact hχ j
      · obtain ⟨x, hx⟩ := hmono j; exact ⟨x, Bool.eq_false_iff.mpr hx⟩
    choose f hf using hex0
    refine ⟨f, fun j => ?_⟩
    have h1 : χ j (!(f j)) = true := by
      obtain ⟨x, hx⟩ : ∃ x, χ j x = true := by
        cases b
        · obtain ⟨x, hx⟩ := hmono j; exact ⟨x, by cases h : χ j x <;> simp_all⟩
        · exact hχ j
      have := hf j; cases hx' : x <;> cases hfj : f j <;> simp_all
    cases hs : wordSide f <;> simp [wordPick, hs, hf j, h1]

private def col {k : ℕ} (j : Fin k) (b : Bool) : ℕ := 2 * j.1 + b.toNat

end OMA629

theorem OMA.solution : type_of% @Erdos629.erdos_629.variants.hmt_recursion := by
  intro k hk
  obtain ⟨oldSide, oldList, hOldSize, hOldBad⟩ := OMA629.old_obs (k - 2)
  let V := (Fin k × Fin (Erdos629.n (k - 2))) ⊕ (Fin k → Bool)
  let side : V → Bool := Sum.elim (fun jv => oldSide jv.2) OMA629.wordSide
  let pad (j : Fin k) (L : Finset ℕ) : Finset ℕ :=
    insert (OMA629.col j false) (insert (OMA629.col j true) (L.image (· + 2 * k)))
  let wlist (w : Fin k → Bool) : Finset ℕ := Finset.univ.image fun j => OMA629.col j (OMA629.wordPick w j)
  let lists : V → Finset ℕ := Sum.elim (fun jv => pad jv.1 (oldList jv.2)) wlist
  have hsize (v : V) : (lists v).card = k := by
    rcases v with ⟨j, v⟩ | w
    · have hj := j.isLt
      have hnot (b : Bool) : OMA629.col j b ∉ (oldList v).image (· + 2 * k) := fun h => by
        obtain ⟨c, _, he⟩ := Finset.mem_image.mp h; cases b <;> simp [OMA629.col] at he <;> omega
      have hne : OMA629.col j false ≠ OMA629.col j true := by simp [OMA629.col]
      change (pad j (oldList v)).card = k
      rw [Finset.card_insert_of_notMem (by simpa using And.intro hne (hnot false)),
        Finset.card_insert_of_notMem (hnot true),
        Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h), hOldSize]
      omega
    · have hinj : Function.Injective (fun j : Fin k => OMA629.col j (OMA629.wordPick w j)) := fun j l h => by
        have : (OMA629.wordPick w j).toNat ≤ 1 := by cases OMA629.wordPick w j <;> decide
        have : (OMA629.wordPick w l).toNat ≤ 1 := by cases OMA629.wordPick w l <;> decide
        change 2 * j.1 + (OMA629.wordPick w j).toNat = 2 * l.1 + (OMA629.wordPick w l).toNat at h
        exact Fin.ext (by omega)
      change (wlist w).card = k
      rw [Finset.card_image_of_injective _ hinj]; simp
  have hbad (f : ℕ → Bool) : ∃ v, ∀ c ∈ lists v, f c ≠ side v := by
    obtain ⟨v, hv⟩ := hOldBad fun c => f (c + 2 * k)
    by_cases hpairs : ∀ j : Fin k, ∃ b : Bool, f (OMA629.col j b) = oldSide v
    · obtain ⟨w, hw⟩ := OMA629.exists_word (fun j b => f (OMA629.col j b)) (oldSide v) hpairs
      refine ⟨.inr w, fun c hc => ?_⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
      exact hw j
    · push Not at hpairs; obtain ⟨j, hj⟩ := hpairs
      refine ⟨.inl (j, v), fun c hc => ?_⟩
      simp only [lists, Sum.elim_inl, pad, Finset.mem_insert, Finset.mem_image] at hc
      rcases hc with rfl | rfl | ⟨d, hd, rfl⟩
      · exact hj false
      · exact hj true
      · exact hv d hd
  obtain ⟨G, hbip, hlt⟩ := OMA629.exists_graph_of_obs k side lists hsize hbad
  simpa only [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool] using Erdos629.n_le G hbip hlt
