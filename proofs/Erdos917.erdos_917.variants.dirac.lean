import FormalConjectures.ErdosProblems.«917»

open SimpleGraph
namespace E917

private def cyc (n a b : ℕ) : Prop := a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b = 2 * n) ∨ (a = 2 * n ∧ b = 0)
private def adjN (n i j : ℕ) : Prop := i % 2 ≠ j % 2 ∨ (i % 2 = j % 2 ∧ cyc n (i / 2) (j / 2))

private def dg (n : ℕ) : SimpleGraph (Fin (4 * n + 2)) where
  Adj i j := 0 < n ∧ adjN n i.1 j.1
  symm := ⟨fun _ _ h => ⟨h.1, by have := h.2; unfold adjN cyc at *; omega⟩⟩
  loopless := ⟨fun _ h => by have := h.1; have := h.2; unfold adjN cyc at *; omega⟩

private def col3 (n a : ℕ) : ℕ := if a = 2 * n then 2 else a % 2
private def c6 (n i : ℕ) : ℕ := 3 * (i % 2) + col3 n (i / 2)
private def sh (n q a : ℕ) : ℕ := if q ≤ a then a - q else a + (2 * n + 1) - q
private def fv (n v i : ℕ) : ℕ := if i % 2 = v % 2 then sh n (v / 2) (i / 2) % 2 else 2 + col3 n (i / 2)
private def qq (pu pv : ℕ) : ℕ := if pu + 1 = pv then pv else if pv + 1 = pu then pu else 0
private def geS (n q su si pi : ℕ) : ℕ := if si = su then sh n q pi % 2 else 2 + col3 n pi
private def geC (n su pu pv si pi : ℕ) : ℕ :=
  if si = su then (if sh n pu pi = 0 then 4 else sh n pu pi % 2) else (if sh n pv pi = 0 then 4 else 2 + sh n pv pi % 2)
private def ge (n u v i : ℕ) : ℕ :=
  if u % 2 = v % 2 then geS n (qq (u / 2) (v / 2)) (u % 2) (i % 2) (i / 2) else geC n (u % 2) (u / 2) (v / 2) (i % 2) (i / 2)

set_option maxHeartbeats 4000000 in
private lemma geS_ne {n su pu pv si pi sj pj : ℕ} (hn : 0 < n) (hpu : pu ≤ 2 * n) (hpv : pv ≤ 2 * n)
    (hpi : pi ≤ 2 * n) (hpj : pj ≤ 2 * n) (hsu : su < 2) (hsi : si < 2) (hsj : sj < 2)
    (huv : cyc n pu pv) (h : si ≠ sj ∨ (si = sj ∧ cyc n pi pj))
    (hne : ¬((si = su ∧ pi = pu ∧ sj = su ∧ pj = pv) ∨ (si = su ∧ pi = pv ∧ sj = su ∧ pj = pu))) :
    geS n (qq pu pv) su si pi ≠ geS n (qq pu pv) su sj pj := by
  unfold cyc at h huv; unfold geS col3 sh qq
  rcases huv with huv | huv | huv | huv <;> rcases h with h | ⟨h, h' | h' | h' | h'⟩ <;> split_ifs <;> omega

set_option maxHeartbeats 4000000 in
private lemma geC_ne {n su sv pu pv si pi sj pj : ℕ} (hn : 0 < n) (hpu : pu ≤ 2 * n) (hpv : pv ≤ 2 * n)
    (hpi : pi ≤ 2 * n) (hpj : pj ≤ 2 * n) (hsu : su < 2) (hsv : sv < 2) (hsi : si < 2) (hsj : sj < 2)
    (huv : su ≠ sv) (h : si ≠ sj ∨ (si = sj ∧ cyc n pi pj))
    (hne : ¬((si = su ∧ pi = pu ∧ sj = sv ∧ pj = pv) ∨ (si = sv ∧ pi = pv ∧ sj = su ∧ pj = pu))) :
    geC n su pu pv si pi ≠ geC n su pu pv sj pj := by
  unfold cyc at h; unfold geC sh
  rcases h with h | ⟨h, h' | h' | h' | h'⟩ <;> split_ifs <;> omega

private lemma col_nat {V : Type*} (H : SimpleGraph V) (k : ℕ) (f : V → ℕ)
    (hlt : ∀ v, f v < k) (hne : ∀ a b, H.Adj a b → f a ≠ f b) : H.Colorable k :=
  ⟨Coloring.mk (fun v => ⟨f v, hlt v⟩) fun {a b} h heq => hne a b h (congrArg Fin.val heq)⟩

private def vtx (n k : ℕ) : Fin (4 * n + 2) := ⟨k % (4 * n + 2), Nat.mod_lt _ (by omega)⟩

private lemma six5 (x0 x1 x2 y0 y1 y2 : Fin 5) (h1 : x0 ≠ x1) (h2 : x0 ≠ x2) (h3 : x1 ≠ x2)
    (h4 : y0 ≠ y1) (h5 : y0 ≠ y2) (h6 : y1 ≠ y2) (h7 : x0 ≠ y0) (h8 : x0 ≠ y1) (h9 : x0 ≠ y2)
    (h10 : x1 ≠ y0) (h11 : x1 ≠ y1) (h12 : x1 ≠ y2) (h13 : x2 ≠ y0) (h14 : x2 ≠ y1) (h15 : x2 ≠ y2) : False := by
  have := Fintype.card_le_of_injective (![x0, x1, x2, y0, y1, y2]) fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
  simp at this

private lemma not5 (n : ℕ) (hn : 0 < n) : ¬(dg n).Colorable 5 := by
  rintro ⟨c⟩
  have hadj (i j : ℕ) (hi : i < 4 * n + 2) (hj : j < 4 * n + 2) (h : adjN n i j) : c (vtx n i) ≠ c (vtx n j) :=
    c.valid ⟨hn, by simp only [vtx, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]; exact h⟩
  have odd_s (s : ℕ) (hs : s < 2) : ∃ a ≤ 2 * n, c (vtx n (2 * a + s)) ≠ c (vtx n s) ∧ c (vtx n (2 * a + s)) ≠ c (vtx n (2 + s)) := by
    by_contra hcon
    have hall (a) (ha : a ≤ 2 * n) : c (vtx n (2 * a + s)) = c (vtx n s) ∨ c (vtx n (2 * a + s)) = c (vtx n (2 + s)) := by
      by_contra h; push Not at h; exact hcon ⟨a, ha, h.1, h.2⟩
    have hev (k) (hk : k ≤ n) : c (vtx n (2 * (2 * k) + s)) = c (vtx n s) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have e1 := hadj (2 * (2 * k) + s) (2 * (2 * k + 1) + s) (by omega) (by omega) (by unfold adjN cyc; omega)
        have e2 := hadj (2 * (2 * k + 1) + s) (2 * (2 * (k + 1)) + s) (by omega) (by omega) (by unfold adjN cyc; omega)
        have h0 := ih (by omega)
        rcases hall (2 * k) (by omega) with h1 | h1 <;> rcases hall (2 * k + 1) (by omega) with h2 | h2 <;>
          rcases hall (2 * (k + 1)) (by omega) with h3 | h3 <;> simp_all
    exact hadj (2 * (2 * n) + s) s (by omega) (by omega) (by unfold adjN cyc; omega) (hev n le_rfl)
  obtain ⟨a, ha, ha1, ha2⟩ := odd_s 0 (by omega)
  obtain ⟨b, hb, hb1, hb2⟩ := odd_s 1 (by omega)
  exact six5 _ _ _ _ _ _ (hadj 0 2 (by omega) (by omega) (by unfold adjN cyc; omega)) ha1.symm ha2.symm
    (hadj 1 3 (by omega) (by omega) (by unfold adjN cyc; omega)) hb1.symm hb2.symm
    (hadj 0 1 (by omega) (by omega) (by unfold adjN; omega)) (hadj 0 3 (by omega) (by omega) (by unfold adjN; omega))
    (hadj 0 (2 * b + 1) (by omega) (by omega) (by unfold adjN; omega)) (hadj 2 1 (by omega) (by omega) (by unfold adjN; omega))
    (hadj 2 3 (by omega) (by omega) (by unfold adjN; omega)) (hadj 2 (2 * b + 1) (by omega) (by omega) (by unfold adjN; omega))
    (hadj (2 * a) 1 (by omega) (by omega) (by unfold adjN; omega)) (hadj (2 * a) 3 (by omega) (by omega) (by unfold adjN; omega))
    (hadj (2 * a) (2 * b + 1) (by omega) (by omega) (by unfold adjN; omega))

private lemma crit (n : ℕ) (hn : 0 < n) : Erdos917.IsKCritical (dg n) 6 := by
  have h6 : (dg n).Colorable 6 := col_nat _ 6 (fun i => c6 n i.1) (fun _ => by unfold c6 col3; split_ifs <;> omega)
    fun a b h => by have := h.2; have := a.2; have := b.2; unfold adjN cyc at *; unfold c6 col3; split_ifs <;> omega
  have h5 := not5 n hn
  have hchi : (dg n).chromaticNumber = ((6 : ℕ) : ℕ∞) := by
    rw [(chromaticNumber_eq_iff_colorable_not_colorable (G := dg n) (n := 5)).mpr ⟨h6, h5⟩]; norm_num
  have h56 : ((5 : ℕ) : ℕ∞) < ((6 : ℕ) : ℕ∞) := by exact_mod_cast (by norm_num : 5 < 6)
  refine ⟨⟨hchi, fun v => lt_of_le_of_lt ?_ ((lt_chromaticNumber_iff_not_colorable).mpr fun ⟨c⟩ => h5 ⟨Coloring.mk (fun x => c ⟨x, Set.mem_univ _⟩) fun h => c.valid h⟩)⟩, fun e he => ?_⟩
  · refine Colorable.chromaticNumber_le (col_nat _ 5 (fun x => fv n v.1 x.1.1) (fun _ => by unfold fv col3; split_ifs <;> omega) fun a b hab => ?_)
    rw [Subgraph.coe_adj, Subgraph.deleteVerts_adj] at hab
    obtain ⟨_, hav, _, hbv, hadj⟩ := hab
    have h1 := (Subgraph.top_adj.mp hadj).2; have := a.1.2; have := b.1.2; have := v.2
    have hne1 : a.1.1 ≠ v.1 := fun e => hav (Set.mem_singleton_iff.mpr (Fin.ext e))
    have hne2 : b.1.1 ≠ v.1 := fun e => hbv (Set.mem_singleton_iff.mpr (Fin.ext e))
    unfold adjN cyc at h1; unfold fv col3 sh; split_ifs <;> omega
  · induction e using Sym2.ind with
    | _ u w =>
      change ((dg n).deleteEdges {s(u, w)}).chromaticNumber < (dg n).chromaticNumber
      rw [hchi]; refine lt_of_le_of_lt (Colorable.chromaticNumber_le (col_nat _ 5 (fun x => ge n u.1 w.1 x.1)
        (fun _ => by unfold ge geS geC col3; split_ifs <;> omega) fun a b hab => ?_)) h56
      rw [deleteEdges_adj] at hab; obtain ⟨hadj, hne⟩ := hab
      have hne' : ¬((a.1 = u.1 ∧ b.1 = w.1) ∨ (a.1 = w.1 ∧ b.1 = u.1)) := fun hc => hne <| by
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        exact hc.imp (fun ⟨h1, h2⟩ => ⟨Fin.ext h1, Fin.ext h2⟩) (fun ⟨h1, h2⟩ => ⟨Fin.ext h1, Fin.ext h2⟩)
      have hu := u.2; have hw := w.2; have ha := a.2; have hb := b.2; have huv := he.2; have hab' := hadj.2
      unfold adjN at huv hab'; unfold ge; by_cases hs : u.1 % 2 = w.1 % 2
      · rw [if_pos hs, if_pos hs]
        exact geS_ne hn (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (huv.elim (fun h => (h hs).elim) And.right) hab' (by intro h; apply hne'; omega)
      · rw [if_neg hs, if_neg hs]
        exact geC_ne hn (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          hs hab' (by intro h; apply hne'; omega)

private def emap (n : ℕ) : (Fin (2 * n + 1) × Fin (2 * n + 1)) ⊕ (Fin 2 × Fin (2 * n + 1)) → Sym2 (Fin (4 * n + 2))
  | .inl (a, b) => s(⟨2 * a.1, by have := a.2; omega⟩, ⟨2 * b.1 + 1, by have := b.2; omega⟩)
  | .inr (s, a) => s(⟨2 * a.1 + s.1, by have := a.2; have := s.2; omega⟩,
      ⟨2 * (if a.1 = 2 * n then 0 else a.1 + 1) + s.1, by have := a.2; have := s.2; split_ifs <;> omega⟩)

end E917

open SimpleGraph E917 in
theorem OMA.solution : type_of% @Erdos917.erdos_917.variants.dirac := fun n hn => by
  have hinj : Function.Injective (emap n) := by
    rintro (⟨a, b⟩ | ⟨s, a⟩) (⟨a', b'⟩ | ⟨s', a'⟩) h <;> simp only [emap, Sym2.eq_iff, Fin.mk.injEq] at h
    · have h' : a.1 = a'.1 ∧ b.1 = b'.1 := by omega
      exact congrArg Sum.inl (Prod.ext (Fin.ext h'.1) (Fin.ext h'.2))
    · have := s'.2; split_ifs at h <;> omega
    · have := s.2; split_ifs at h <;> omega
    · have := s.2; have := s'.2; have := a.2; have := a'.2
      have h' : s.1 = s'.1 ∧ a.1 = a'.1 := by split_ifs at h <;> omega
      exact congrArg Sum.inr (Prod.ext (Fin.ext h'.1) (Fin.ext h'.2))
  have hsub : Set.range (emap n) ⊆ (dg n).edgeSet := by
    rintro _ ⟨⟨a, b⟩ | ⟨s, a⟩, rfl⟩ <;> refine ⟨hn, ?_⟩
    · change adjN n (2 * a.1) (2 * b.1 + 1); unfold adjN; omega
    · change adjN n (2 * a.1 + s.1) (2 * (if a.1 = 2 * n then 0 else a.1 + 1) + s.1)
      have := a.2; have := s.2; unfold adjN cyc; split_ifs <;> omega
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card] at hle
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hle
  exact (show 4 * n ^ 2 + 8 * n + 3 ≤ (dg n).edgeSet.ncard by nlinarith).trans (Erdos917.edgeSet_ncard_le_f (crit n hn))
