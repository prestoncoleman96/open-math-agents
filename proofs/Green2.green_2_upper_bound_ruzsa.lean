import FormalConjectures.GreensOpenProblems.«2»

namespace G2R
open Filter Finset Real

private lemma init_seg {α : Type*} [DecidableEq α] (score : α → ℕ) (n : ℕ) :
    ∀ m (s : Finset α), s.card = m → n ≤ m → ∃ t ⊆ s, t.card = n ∧ ∀ {x y}, x ∈ t → y ∈ s → score y < score x → y ∈ t := by
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
    intro s hm hn; rcases eq_or_lt_of_le hn with rfl | hlt
    · exact ⟨s, Subset.rfl, hm, fun _ hy _ => hy⟩
    obtain ⟨w, hw, hmax⟩ := exists_max_image s score (card_pos.mp (by omega))
    obtain ⟨t, ht, hcard, hdown⟩ := ih (m - 1) (by omega) (s.erase w) (by rw [card_erase_of_mem hw, hm]) (by omega)
    exact ⟨t, ht.trans (erase_subset _ _), hcard, fun hx hy hxy =>
      hdown hx (mem_erase.mpr ⟨fun e => not_lt_of_ge (hmax _ (erase_subset _ _ (ht hx))) (e ▸ hxy), hy⟩) hxy⟩

private def dval {d : ℕ} (b : ℕ) (x : Fin d → ℕ) : ℕ := ∑ j, x j * b ^ j.1

private lemma dval_inj {d b : ℕ} (hb : 1 < b) {x y : Fin d → ℕ} (hx : ∀ j, x j < b) (hy : ∀ j, y j < b)
    (h : dval b x = dval b y) : x = y := by
  have hs {k} (z : Fin (k + 1) → ℕ) : dval b z = z 0 + b * dval b (fun j => z j.succ) := by
    unfold dval; rw [Fin.sum_univ_succ, mul_sum]; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1; exact sum_congr rfl fun j _ => by ring
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    rw [hs x, hs y] at h
    have h0 : x 0 = y 0 := by simpa [Nat.add_mod, Nat.mod_eq_of_lt (hx 0), Nat.mod_eq_of_lt (hy 0), Nat.mul_mod_right] using congrArg (· % b) h
    rw [h0, Nat.add_right_inj] at h
    have ht := ih (fun j => hx j.succ) (fun j => hy j.succ) (Nat.eq_of_mul_eq_mul_left (by omega) h)
    funext j; exact Fin.cases h0 (congrFun ht) j

private abbrev Lay (d M R : ℕ) := Fin R × (Fin d → Fin M)
private def wt {d M R : ℕ} (p : Lay d M R) : ℕ := p.1.1 + 2 * ∑ j : Fin d, (p.2 j).1 ^ 2
private def row {d M R : ℕ} (p : Lay d M R) : Fin (d + 1) → ℕ := Fin.cons (2 ^ p.1.1) fun j => 2 ^ p.1.1 * (p.2 j).1
private def base (M R : ℕ) : ℕ := 2 ^ R * (M + 1) + 1
private def code {d M R : ℕ} (p : Lay d M R) : ℤ := dval (base M R) (row p)
private def cls {d M R : ℕ} (p : Lay d M R) : Fin R × (Fin d → Fin 2) := (p.1, fun j => ⟨(p.2 j).1 % 2, Nat.mod_lt _ (by decide)⟩)

private lemma code_inj {d M R : ℕ} : Function.Injective (@code d M R) := fun p q h => by
  have rbd (u : Lay d M R) (j : Fin (d + 1)) : row u j < base M R := by
    have hp : 2 ^ u.1.1 ≤ 2 ^ R := Nat.pow_le_pow_right (by decide) u.1.isLt.le
    refine Fin.cases ?_ (fun j => Nat.lt_succ_of_le (Nat.mul_le_mul hp (by have := (u.2 j).isLt; omega))) j
    change 2 ^ u.1.1 < 2 ^ R * (M + 1) + 1; nlinarith [Nat.one_le_two_pow (n := R)]
  have hrs := dval_inj (by unfold base; nlinarith [Nat.one_le_two_pow (n := R)]) (rbd p) (rbd q) (Int.ofNat.inj h)
  have hf : (2 : ℕ) ^ p.1.1 = 2 ^ q.1.1 := congrFun hrs 0
  have he : p.1.1 = q.1.1 := (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective hf
  refine Prod.ext (Fin.ext he) (funext fun j => Fin.ext ?_)
  have hs : 2 ^ p.1.1 * (p.2 j).1 = 2 ^ q.1.1 * (q.2 j).1 := congrFun hrs j.succ
  rw [← hf] at hs; exact Nat.eq_of_mul_eq_mul_left (by positivity) hs

private lemma same_sum {d M R : ℕ} {p q : Lay d M R} (hpq : p ≠ q) (hc : cls p = cls q) (hcap : max (wt p) (wt q) < R) :
    ∃ r : Lay d M R, wt r < max (wt p) (wt q) ∧ code r = code p + code q := by
  have hi : p.1 = q.1 := congrArg (fun c : Fin R × (Fin d → Fin 2) => c.1) hc
  let i := p.1.1; let x j := (p.2 j).1; let y j := (q.2 j).1; let z j := (x j + y j) / 2
  have hpar (j : Fin d) : x j % 2 = y j % 2 := congrArg (fun c : Fin R × (Fin d → Fin 2) => (c.2 j).1) hc
  have hz (j : Fin d) : 2 * z j = x j + y j := by have := hpar j; dsimp [z]; omega
  have hzm (j : Fin d) : z j < M := by have hx : x j < M := (p.2 j).isLt; have hy : y j < M := (q.2 j).isLt; have := hz j; omega
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by by_contra! hall; exact hpq (Prod.ext hi (funext fun j => Fin.ext (hall j)))
  have hsq : 4 ≤ ∑ l : Fin d, ((x l : ℤ) - y l) ^ 2 := by
    have hd : 4 ≤ ((x j : ℤ) - y j) ^ 2 := by
      have : 2 + (x j : ℤ) ≤ y j ∨ 2 + (y j : ℤ) ≤ x j := by have := hpar j; omega
      rcases this with h | h <;> nlinarith
    exact hd.trans (single_le_sum (fun l _ => sq_nonneg ((x l : ℤ) - y l)) (mem_univ j))
  have hid : 4 * (∑ l : Fin d, (z l : ℤ) ^ 2) + ∑ l : Fin d, ((x l : ℤ) - y l) ^ 2 =
      2 * (∑ l : Fin d, (x l : ℤ) ^ 2) + 2 * ∑ l : Fin d, (y l : ℤ) ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by have hcast : 2 * (z l : ℤ) = x l + y l := (by exact_mod_cast hz l); nlinarith
  have hs : 4 * (∑ l : Fin d, z l ^ 2) + 4 ≤ 2 * (∑ l : Fin d, x l ^ 2) + 2 * ∑ l : Fin d, y l ^ 2 := by exact_mod_cast (by omega : 4 * (∑ l : Fin d, (z l : ℤ) ^ 2) + 4 ≤ 2 * (∑ l : Fin d, (x l : ℤ) ^ 2) + 2 * ∑ l : Fin d, (y l : ℤ) ^ 2)
  have hp : wt p = i + 2 * ∑ l : Fin d, x l ^ 2 := rfl
  have hq : wt q = i + 2 * ∑ l : Fin d, y l ^ 2 := by rw [wt, ← hi]
  have hiR : i + 1 < R := by omega
  let r : Lay d M R := (⟨i + 1, hiR⟩, fun l => ⟨z l, hzm l⟩)
  refine ⟨r, by change i + 1 + 2 * ∑ l : Fin d, z l ^ 2 < _; omega, ?_⟩
  have hrow (l : Fin (d + 1)) : row r l = row p l + row q l :=
    Fin.cases (by change (2 : ℕ) ^ (i + 1) = 2 ^ p.1.1 + 2 ^ q.1.1; rw [← hi, pow_succ]; dsimp [i]; omega)
      (fun l => by change (2 : ℕ) ^ (i + 1) * z l = 2 ^ p.1.1 * x l + 2 ^ q.1.1 * y l; rw [← hi, pow_succ, mul_assoc, hz, mul_add]) l
  have hrd : dval (base M R) (row r) = dval (base M R) (row p) + dval (base M R) (row q) := by
    unfold dval; simp only [hrow, add_mul, sum_add_distrib]
  unfold code; exact_mod_cast hrd

private lemma ruzsa_fin {n d M : ℕ} (hn : n ≤ M ^ d) :
    ∃ A : Finset ℤ, A.card = n ∧ Green2.maxRestrictedSumAvoidingSubsetSize A ≤ (2 * d * M ^ 2 + 1) * 2 ^ d := by
  classical
  let R := 2 * d * M ^ 2 + 1
  let s := (univ : Finset (Lay d M R)).filter (wt · < R)
  let zl : (Fin d → Fin M) → Lay d M R := fun x => (⟨0, by dsimp [R]; omega⟩, x)
  have hsn : n ≤ s.card := hn.trans <| by
    have h := card_le_card (show univ.image zl ⊆ s from fun p hp => by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hp
      refine mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_of_le ?_⟩
      change 0 + 2 * ∑ j : Fin d, (x j).1 ^ 2 ≤ 2 * d * M ^ 2
      rw [zero_add, mul_assoc]; exact Nat.mul_le_mul_left 2 ((sum_le_sum fun j _ => Nat.pow_le_pow_left (x j).isLt.le 2).trans (by simp)))
    simpa [card_image_of_injective _ (show Function.Injective zl from fun _ _ h => congrArg Prod.snd h), Fintype.card_fun] using h
  obtain ⟨t, ht, htn, hdown⟩ := init_seg wt n s.card s rfl hsn
  refine ⟨t.image code, (card_image_of_injective _ code_inj).trans htn, Finset.sup_le fun B hB => ?_⟩
  obtain ⟨hBA, hdis⟩ := mem_filter.mp hB; have hBA := mem_powerset.mp hBA
  let C := t.filter (code · ∈ B)
  have hC : C.image code = B := by
    ext b; simp only [mem_image, mem_filter, C]
    exact ⟨fun ⟨_, ⟨_, hb⟩, he⟩ => he ▸ hb, fun hb => by obtain ⟨p, hp, he⟩ := mem_image.mp (hBA hb); exact ⟨p, ⟨hp, he.symm ▸ hb⟩, he⟩⟩
  have hcl : Set.InjOn cls (C : Set (Lay d M R)) := fun p hp q hq heq => by_contra fun hne => by
    obtain ⟨hpt, hpB⟩ := mem_filter.mp (mem_coe.mp hp); obtain ⟨hqt, hqB⟩ := mem_filter.mp (mem_coe.mp hq)
    have hpc := (mem_filter.mp (ht hpt)).2; have hqc := (mem_filter.mp (ht hqt)).2
    obtain ⟨r, hw, hrs⟩ := same_sum hne heq (max_lt hpc hqc)
    have hrs' : r ∈ s := mem_filter.mpr ⟨mem_univ _, hw.trans (max_lt hpc hqc)⟩
    have hrt : r ∈ t := (le_total (wt p) (wt q)).elim (fun h => hdown hqt hrs' (by rwa [max_eq_right h] at hw))
      (fun h => hdown hpt hrs' (by rwa [max_eq_left h] at hw))
    exact Finset.disjoint_left.mp hdis (hrs ▸ mem_image.mpr ⟨(code p, code q), mem_offDiag.mpr ⟨hpB, hqB, fun h => hne (code_inj h)⟩, rfl⟩) (mem_image.mpr ⟨r, hrt, rfl⟩)
  rw [← hC, card_image_of_injective _ code_inj]
  simpa [Fintype.card_prod, Fintype.card_fun, R] using card_le_card_of_injOn cls (fun _ _ => mem_univ _) hcl

end G2R

open Filter Real G2R in
theorem OMA.solution : type_of% @Green2.green_2_upper_bound_ruzsa := by
  refine ⟨10, by norm_num, ?_⟩
  have hT : Tendsto (fun n : ℕ => √(log (n : ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hT.eventually (eventually_ge_atTop (2 : ℝ)), eventually_ge_atTop (2 : ℕ)] with n ht hn
  let t := √(log (n : ℝ)); change 2 ≤ t at ht; let d := ⌈t⌉₊; let M := ⌈exp t⌉₊
  have ht0 : 0 ≤ t := by linarith
  have hd : t ≤ d := Nat.le_ceil _; have hd' : (d : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one ht0).le
  have hM : exp t ≤ M := Nat.le_ceil _; have hM0 : (0 : ℝ) < M := (exp_pos _).trans_le hM
  have hMlo : t ≤ log M := by rw [← log_exp t]; exact (log_le_log_iff (exp_pos _) hM0).mpr hM
  have hnM : n ≤ M ^ d := by
    have : (n : ℝ) ≤ (M : ℝ) ^ d := (log_le_log_iff (by positivity) (pow_pos hM0 _)).mp <| by
      rw [log_pow, ← sq_sqrt (log_natCast_nonneg n), sq]; exact mul_le_mul hd hMlo ht0 (Nat.cast_nonneg d)
    exact_mod_cast this
  obtain ⟨A, hA, hb⟩ := ruzsa_fin hnM
  refine ⟨A, hA, ?_⟩; rw [hA]
  have hb' : (Green2.maxRestrictedSumAvoidingSubsetSize A : ℝ) ≤ (2 * d * (M : ℝ) ^ 2 + 1) * 2 ^ d := by exact_mod_cast hb
  refine hb'.trans_lt ((log_lt_log_iff (by positivity) (exp_pos _)).mp ?_)
  have hlog2 : log 2 ≤ 1 := by rw [← log_exp 1]; exact (log_le_log_iff (by norm_num) (exp_pos _)).mpr (by linarith [add_one_le_exp (1 : ℝ)])
  have hMhi : log M ≤ t + 1 := ((log_le_log_iff hM0 (by positivity)).mpr (by linarith [(Nat.ceil_lt_add_one (exp_pos t).le).le, one_le_exp ht0] : (M : ℝ) ≤ 2 * exp t)).trans <| by
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]; linarith
  have hLR : log (2 * d * (M : ℝ) ^ 2 + 1) ≤ 2 * d + 2 * log M := by
    have h1 := (log_le_log_iff (by positivity) (by positivity)).mpr (by nlinarith [one_le_exp ht0] : 2 * (d : ℝ) * (M : ℝ) ^ 2 + 1 ≤ (2 * d + 1) * (M : ℝ) ^ 2)
    rw [log_mul (by positivity) (by positivity), log_pow] at h1
    have h2 := log_le_sub_one_of_pos (show 0 < 2 * (d : ℝ) + 1 by positivity)
    norm_num at h1; linarith
  rw [log_mul (by positivity) (by positivity), log_pow, log_exp]
  nlinarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg d)]
