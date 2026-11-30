import FormalConjectures.ErdosProblems.«214»

open scoped EuclideanGeometry Congruent
namespace E214

private def X : Fin 12 → ℤ := ![-15, 15, -45, 45, -15, 15, -45, 45, -15, 15, -45, 45]
private def Y : Fin 12 → ℤ := ![0, 0, 0, 0, 39, 39, 39, 39, -39, -39, -39, -39]
private noncomputable def L (a b : ℤ) : ℝ² := !₂[2 * (a : ℝ) + b, 7 / 4 * (b : ℝ)]
private def S : Set ℝ² := {x | ∃ a b : ℤ, dist x (L a b) < 1 / 2}
private noncomputable def K (i : Fin 12) : ℝ² := !₂[(X i : ℝ) / 50, (Y i : ℝ) / 50]

private lemma dsq (x y : ℝ²) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma lat_cov (qx qy : ℝ) : ∃ a b : ℤ, (qx - (2 * (a : ℝ) + b)) ^ 2 + (qy - 7 / 4 * (b : ℝ)) ^ 2 ≤ 27 / 20 := by
  have core (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
      u ^ 2 + 49 / 16 * v ^ 2 ≤ 27 / 20 ∨ (1 - u) ^ 2 + 49 / 16 * (1 - v) ^ 2 ≤ 27 / 20 := by
    have c1 (u v : ℝ) (a : 0 ≤ u) (b : u ≤ 1) (c : 0 ≤ v) (h : 2 * u + 49 / 8 * v ≤ 65 / 16) : u ^ 2 + 49 / 16 * v ^ 2 ≤ 27 / 20 := by
      nlinarith [mul_nonneg a (sub_nonneg.2 b), mul_nonneg c (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 b) (sub_nonneg.2 h), mul_nonneg a c, mul_nonneg (sub_nonneg.2 b) c]
    rcases le_total (2 * u + 49 / 8 * v) (65 / 16) with h | h
    · exact .inl (c1 u v hu0 hu1 hv0 h)
    · exact .inr (c1 (1 - u) (1 - v) (by linarith) (by linarith) (by linarith) (by linarith))
  set b0 : ℤ := ⌊4 * qy / 7⌋; set a0 : ℤ := ⌊(qx - b0) / 2⌋
  have hv0 := Int.floor_le (4 * qy / 7); have hv1 := Int.lt_floor_add_one (4 * qy / 7)
  have hh0 := Int.floor_le ((qx - b0) / 2); have hh1 := Int.lt_floor_add_one ((qx - b0) / 2)
  set v : ℝ := 4 * qy / 7 - b0; set h : ℝ := qx - b0 - 2 * a0
  have ey0 : qy - 7 / 4 * (b0 : ℝ) = 7 / 4 * v := by dsimp [v]; ring
  have ey1 : qy - 7 / 4 * ((b0 + 1 : ℤ) : ℝ) = -(7 / 4 * (1 - v)) := by dsimp [v]; push_cast; ring
  rcases le_total h 1 with hle | hle
  · rcases core h v (by linarith) hle (by linarith) (by linarith) with hc | hc
    · exact ⟨a0, b0, by rw [show qx - (2 * (a0 : ℝ) + b0) = h by dsimp [h]; ring, ey0]; nlinarith⟩
    · exact ⟨a0, b0 + 1, by rw [show qx - (2 * (a0 : ℝ) + ((b0 + 1 : ℤ) : ℝ)) = -(1 - h) by dsimp [h]; push_cast; ring, ey1]; nlinarith⟩
  · rcases core (2 - h) v (by linarith) (by linarith) (by linarith) (by linarith) with hc | hc
    · exact ⟨a0 + 1, b0, by rw [show qx - (2 * ((a0 + 1 : ℤ) : ℝ) + b0) = -(2 - h) by dsimp [h]; push_cast; ring, ey0]; nlinarith⟩
    · exact ⟨a0, b0 + 1, by rw [show qx - (2 * (a0 : ℝ) + ((b0 + 1 : ℤ) : ℝ)) = 1 - (2 - h) by dsimp [h]; push_cast; ring, ey1]; nlinarith⟩

private lemma S_avoid : Erdos214.UnitDistanceAvoiding S := fun x ⟨a, b, hab⟩ y ⟨a', b', hab'⟩ hxy => by
  by_cases he : (a, b) = (a', b')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; linarith [dist_triangle_right x y (L a b)]
  · have hne : a - a' ≠ 0 ∨ b - b' ≠ 0 := by by_contra hc; simp only [not_or, not_not] at hc; exact he (Prod.ext (by omega) (by omega))
    have h64 : (64 : ℤ) ≤ 16 * (2 * (a - a') + (b - b')) ^ 2 + 49 * (b - b') ^ 2 := by
      rcases (by omega : b - b' = 0 ∨ b - b' = 1 ∨ b - b' = -1 ∨ 2 ≤ b - b' ∨ b - b' ≤ -2) with h | h | h | h | h
      · rw [h]; rcases (by omega : a - a' ≤ -1 ∨ 1 ≤ a - a') with h' | h' <;> nlinarith
      · rw [h]; rcases (by omega : 2 * (a - a') + 1 ≤ -1 ∨ 1 ≤ 2 * (a - a') + 1) with h' | h' <;> nlinarith
      · rw [h]; rcases (by omega : 2 * (a - a') - 1 ≤ -1 ∨ 1 ≤ 2 * (a - a') - 1) with h' | h' <;> nlinarith
      · nlinarith [sq_nonneg (2 * (a - a') + (b - b'))]
      · nlinarith [sq_nonneg (2 * (a - a') + (b - b'))]
    have h64r : (64 : ℝ) ≤ 16 * (2 * ((a : ℝ) - a') + ((b : ℝ) - b')) ^ 2 + 49 * ((b : ℝ) - b') ^ 2 := by exact_mod_cast h64
    have h4 : (4 : ℝ) ≤ dist (L a b) (L a' b') ^ 2 := by rw [dsq]; simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; nlinarith
    have h2 : 2 ≤ dist (L a b) (L a' b') := by nlinarith [dist_nonneg (x := L a b) (y := L a' b')]
    rw [dist_comm] at hab; linarith [dist_triangle (L a b) x (L a' b'), dist_triangle x y (L a' b')]

private lemma cover (zx zy : ℝ) (hzr : zx ^ 2 + zy ^ 2 ≤ 27 / 20) :
    ∃ i : Fin 12, (zx - (X i : ℝ) / 50) ^ 2 + (zy - (Y i : ℝ) / 50) ^ 2 < 1 / 4 := by
  have hx1 : zx ≤ 117 / 100 := by nlinarith [sq_nonneg zy, sq_nonneg (zx - 117 / 100)]
  have hx2 : -117 / 100 ≤ zx := by nlinarith [sq_nonneg zy, sq_nonneg (zx + 117 / 100)]
  have hy1 : zy ≤ 117 / 100 := by nlinarith [sq_nonneg zx, sq_nonneg (zy - 117 / 100)]
  have hy2 : -117 / 100 ≤ zy := by nlinarith [sq_nonneg zx, sq_nonneg (zy + 117 / 100)]
  obtain ⟨x, hx, hxb⟩ : ∃ x : ℝ, (x = -45 / 50 ∨ x = -15 / 50 ∨ x = 15 / 50 ∨ x = 45 / 50) ∧ (zx - x) ^ 2 ≤ 9 / 100 := by
    rcases le_total zx (-6 / 10) with c1 | c1; · exact ⟨-45 / 50, by norm_num, by nlinarith⟩
    rcases le_total zx 0 with c2 | c2; · exact ⟨-15 / 50, by norm_num, by nlinarith⟩
    rcases le_total zx (6 / 10) with c3 | c3; · exact ⟨15 / 50, by norm_num, by nlinarith⟩
    · exact ⟨45 / 50, by norm_num, by nlinarith⟩
  obtain ⟨y, hy, hyb⟩ : ∃ y : ℝ, (y = -39 / 50 ∨ y = 0 ∨ y = 39 / 50) ∧ (zy - y) ^ 2 ≤ 1521 / 10000 := by
    rcases le_total zy (-39 / 100) with c1 | c1; · exact ⟨-39 / 50, by norm_num, by nlinarith⟩
    rcases le_total zy (39 / 100) with c2 | c2; · exact ⟨0, by norm_num, by nlinarith⟩
    · exact ⟨39 / 50, by norm_num, by nlinarith⟩
  have hlt : (zx - x) ^ 2 + (zy - y) ^ 2 < 1 / 4 := by linarith
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact ⟨10, by simp [X, Y]; norm_num at hlt ⊢; linarith⟩
  · exact ⟨2, by simp [X, Y]; norm_num at hlt ⊢; linarith⟩
  · exact ⟨6, by simp [X, Y]; norm_num at hlt ⊢; linarith⟩
  · exact ⟨8, by simp [X, Y]; norm_num at hlt ⊢; linarith⟩
  · exact ⟨0, by simp [X, Y]; norm_num at hlt ⊢; linarith⟩
  · exact ⟨4, by simp [X, Y]; norm_num at hlt ⊢; linarith⟩
  · exact ⟨9, by simp [X, Y]; norm_num at hlt ⊢; linarith⟩
  · exact ⟨1, by simp [X, Y]; norm_num at hlt ⊢; linarith⟩
  · exact ⟨5, by simp [X, Y]; norm_num at hlt ⊢; linarith⟩
  · exact ⟨11, by simp [X, Y]; norm_num at hlt ⊢; linarith⟩
  · exact ⟨3, by simp [X, Y]; norm_num at hlt ⊢; linarith⟩
  · exact ⟨7, by simp [X, Y]; norm_num at hlt ⊢; linarith⟩

end E214

open E214 in
open scoped EuclideanGeometry Congruent in
theorem OMA.solution : type_of% @Erdos214.erdos_214.variants.juhasz_twelve_points := fun hR => by
  have K_inj : Function.Injective K := fun i j h => by
    have h0 := congrArg (fun v : ℝ² => v 0) h; have h1 := congrArg (fun v : ℝ² => v 1) h
    simp [K] at h0 h1; exact (by decide : ∀ i j : Fin 12, X i = X j → Y i = Y j → i = j) i j h0 h1
  obtain ⟨p, hpS, hc⟩ := hR S S_avoid K K_inj
  have hd (i j : Fin 12) : (p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2 = ((X i : ℝ) / 50 - (X j : ℝ) / 50) ^ 2 + ((Y i : ℝ) / 50 - (Y j : ℝ) / 50) ^ 2 := by
    have := congrArg (· ^ 2) ((congruent_iff_dist_eq.mp hc) i j); rw [dsq, dsq] at this; simpa [K] using this
  let u0 := 5 / 3 * (p 1 0 - p 0 0); let u1 := 5 / 3 * (p 1 1 - p 0 1)
  let v0 := 50 / 39 * (p 4 0 - p 0 0); let v1 := 50 / 39 * (p 4 1 - p 0 1)
  have hu : u0 ^ 2 + u1 ^ 2 = 1 := by have h := hd 1 0; simp [X, Y] at h; dsimp [u0, u1]; linarith
  have hv : v0 ^ 2 + v1 ^ 2 = 1 := by have h := hd 4 0; simp [X, Y] at h; dsimp [v0, v1]; linarith
  have huv : u0 * v0 + u1 * v1 = 0 := by
    have h1 := hd 1 0; have h2 := hd 4 0; have h3 := hd 4 1; simp [X, Y] at h1 h2 h3
    dsimp [u0, u1, v0, v1]; linear_combination (250 / 117) * (h1 + h2 - h3) / 2
  have iso (a b : ℝ) : a ^ 2 + b ^ 2 = (a * u0 + b * u1) ^ 2 + (a * v0 + b * v1) ^ 2 := by
    have hdet : (u0 * v1 - u1 * v0) ^ 2 = 1 := by linear_combination (v0 ^ 2 + v1 ^ 2) * hu + hv - (u0 * v0 + u1 * v1) * huv
    linear_combination -(a ^ 2 + b ^ 2) * hdet + (a * u0 + b * u1) ^ 2 * hv + (a * v0 + b * v1) ^ 2 * hu - 2 * (a * u0 + b * u1) * (a * v0 + b * v1) * huv
  let m0 := (p 0 0 + p 1 0) / 2; let m1 := (p 0 1 + p 1 1) / 2
  obtain ⟨a, b, hab⟩ := lat_cov m0 m1
  let lx : ℝ := 2 * a + b; let ly : ℝ := 7 / 4 * b
  let zx := (lx - m0) * u0 + (ly - m1) * u1; let zy := (lx - m0) * v0 + (ly - m1) * v1
  have hzr : zx ^ 2 + zy ^ 2 ≤ 27 / 20 := by
    rw [← iso (lx - m0) (ly - m1), show (lx - m0) ^ 2 + (ly - m1) ^ 2 = (m0 - lx) ^ 2 + (m1 - ly) ^ 2 by ring]; exact hab
  obtain ⟨i, hi⟩ := cover zx zy hzr
  have hpu : (p i 0 - m0) * u0 + (p i 1 - m1) * u1 = (X i : ℝ) / 50 := by
    have h0 := hd i 0; have h1 := hd i 1
    simp only [show X 0 = -15 by decide, show Y 0 = 0 by decide, show X 1 = 15 by decide, show Y 1 = 0 by decide] at h0 h1
    push_cast at h0 h1; dsimp [m0, m1, u0, u1]; linear_combination (5 / 6) * (h0 - h1)
  have hpv : (p i 0 - m0) * v0 + (p i 1 - m1) * v1 = (Y i : ℝ) / 50 := by
    have h0 := hd i 0; have h4 := hd i 4; have h40 := hd 4 0
    simp only [show X 0 = -15 by decide, show Y 0 = 0 by decide, show X 4 = -15 by decide, show Y 4 = 39 by decide] at h0 h4 h40
    push_cast at h0 h4 h40
    have hm : (m0 - p 0 0) * v0 + (m1 - p 0 1) * v1 = 0 := by dsimp [m0, m1, u0, u1, v0, v1] at huv ⊢; linarith only [huv]
    dsimp [m0, m1, v0, v1]; linear_combination (25 / 39) * (h0 + h40 - h4) - hm
  have hdl : dist (p i) (L a b) ^ 2 < 1 / 4 := by
    rw [dsq]; simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have e := iso (lx - p i 0) (ly - p i 1)
    have e1 : (lx - p i 0) * u0 + (ly - p i 1) * u1 = zx - (X i : ℝ) / 50 := by dsimp [zx]; linarith only [hpu]
    have e2 : (lx - p i 0) * v0 + (ly - p i 1) * v1 = zy - (Y i : ℝ) / 50 := by dsimp [zy]; linarith only [hpv]
    rw [e1, e2] at e
    have e3 : (p i 0 - lx) ^ 2 + (p i 1 - ly) ^ 2 = (lx - p i 0) ^ 2 + (ly - p i 1) ^ 2 := by ring
    change (p i 0 - lx) ^ 2 + (p i 1 - ly) ^ 2 < 1 / 4; linarith only [e, e3, hi]
  exact hpS i ⟨a, b, by nlinarith only [hdl, dist_nonneg (x := p i) (y := L a b)]⟩
