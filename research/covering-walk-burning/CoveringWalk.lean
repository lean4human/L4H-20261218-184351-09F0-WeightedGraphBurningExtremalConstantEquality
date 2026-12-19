import Legalization
import WalkCapacity

namespace YuWeightedBurning

variable {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
variable {W : ℕ} {f : ℕ → V}

private theorem activeLater {S : Calendar V} {r d : ℕ} {v : V}
    (h : ActiveBy G w S r v) (hr : r ≤ d) : ActiveBy G w S d v := by
  cases h with
  | source h htime => exact .source h (htime.trans hr)
  | transmit h edge htime => exact .transmit h edge (htime.trans hr)

private theorem advanceForward (steps : ∀ i, f i = f (i + 1) ∨ G.Adj (f i) (f (i + 1)))
    (delay : ∀ v, w v ≤ W) {S : Calendar V} {r : ℕ} (i d : ℕ)
    (h : ActiveBy G w S r (f i)) : ActiveBy G w S (r + d * W) (f (i + d)) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [show i + (d + 1) = (i + d) + 1 by omega, Nat.succ_mul, ← Nat.add_assoc]
    rcases steps (i + d) with same | edge
    · rw [← same]
      exact activeLater ih (by omega)
    · exact .transmit ih edge (Nat.add_le_add_left (delay _) _)

private theorem advanceBackward (steps : ∀ i, f i = f (i + 1) ∨ G.Adj (f i) (f (i + 1)))
    (delay : ∀ v, w v ≤ W) {S : Calendar V} {r : ℕ} (i d : ℕ)
    (h : ActiveBy G w S r (f (i + d))) : ActiveBy G w S (r + d * W) (f i) := by
  induction d generalizing r with
  | zero => simpa using h
  | succ d ih =>
    have atPrevious : ActiveBy G w S (r + W) (f (i + d)) := by
      rw [show i + (d + 1) = (i + d) + 1 by omega] at h
      rcases steps (i + d) with same | edge
      · rw [same]
        exact activeLater h (by omega)
      · exact .transmit h edge.symm (Nat.add_le_add_left (delay _) _)
    have finish := ih atPrevious
    rwa [Nat.succ_mul, show r + (d * W + W) = r + W + d * W by omega]

/-- A walk with at most the available number of positions supplies a burning calendar. -/
theorem burningNumber_le_of_coveringWalk [Fintype V] (hG : G.Connected)
    (f : ℕ → V) (steps : ∀ i, f i = f (i + 1) ∨ G.Adj (f i) (f (i + 1)))
    (delay : ∀ v, w v ≤ W) {m k : ℕ} (covers : ∀ v, ∃ i < m, f i = v)
    (capacity : m ≤ walkCapacity W k) : burningNumber G w hG ≤ k := by
  let S : Calendar V := fun t =>
    some (f (walkCapacity W (k - 1 - t) + (k - 1 - t) / W))
  apply (burningNumber_isLeast G w hG).2
  apply (completes_iff_legal_completes G w k).mp
  refine ⟨S, fun v => ?_⟩
  obtain ⟨i, hi, rfl⟩ := covers v
  obtain ⟨j, hj, lower, upper⟩ := exists_covering_interval W k i (hi.trans_le capacity)
  let t := k - 1 - j
  let center := walkCapacity W j + j / W
  have flip : k - 1 - t = j := by dsimp [t]; omega
  have active : ActiveBy G w S (t + 1) (f center) := by
    apply ActiveBy.source (t := t)
    · simp [S, flip, center]
    · exact le_rfl
  have budget : t + 1 + j / W * W ≤ k := by
    have := Nat.div_mul_le_self j W
    dsimp [t]
    omega
  rw [walkCapacity_succ] at upper
  by_cases forward : center ≤ i
  · have within : i - center ≤ j / W := by dsimp [center] at *; omega
    have reach := advanceForward steps delay center (i - center) active
    rw [Nat.add_sub_of_le forward] at reach
    exact activeLater reach ((Nat.add_le_add_left (Nat.mul_le_mul_right _ within) _).trans budget)
  · have within : center - i ≤ j / W := by dsimp [center]; omega
    have same : i + (center - i) = center := Nat.add_sub_of_le (by omega)
    have reach := advanceBackward steps delay i (center - i) (same.symm ▸ active)
    exact activeLater reach ((Nat.add_le_add_left (Nat.mul_le_mul_right _ within) _).trans budget)

theorem burningNumber_le_ceil_sqrt_of_coveringWalk [Fintype V] (hG : G.Connected)
    (f : ℕ → V) (steps : ∀ i, f i = f (i + 1) ∨ G.Adj (f i) (f (i + 1)))
    (delay : ∀ v, w v ≤ W) (positive : 0 < W) {m : ℕ}
    (covers : ∀ v, ∃ i < m, f i = v) :
    burningNumber G w hG ≤ ⌈Real.sqrt ((m : ℝ) * W)⌉₊ := by
  let k := ⌈Real.sqrt ((m : ℝ) * W)⌉₊
  have ceilBound : Real.sqrt ((m : ℝ) * W) ≤ k := Nat.le_ceil _
  have square := Real.sq_sqrt (show 0 ≤ (m : ℝ) * W by positivity)
  have enough : m * W ≤ k^2 := by
    exact_mod_cast (show (m : ℝ) * W ≤ (k : ℝ)^2 by
      nlinarith [Real.sqrt_nonneg ((m : ℝ) * W)])
  have size : m ≤ walkCapacity W k := by
    have transfer : m * W ≤ walkCapacity W k * W := by
      simpa only [Nat.mul_comm (walkCapacity W k) W] using
        enough.trans (sq_le_weighted_walkCapacity positive k)
    exact Nat.le_of_mul_le_mul_right transfer positive
  exact burningNumber_le_of_coveringWalk hG f steps delay covers size

/-- A walk that visits every vertex gives a bound in terms of its number of positions. -/
theorem burningNumber_le_ceil_sqrt_of_walk_support [Fintype V] (hG : G.Connected)
    {u v : V} (p : G.Walk u v) (covers : ∀ x, x ∈ p.support)
    (delay : ∀ x, w x ≤ W) (positive : 0 < W) :
    burningNumber G w hG ≤ ⌈Real.sqrt (((p.length + 1 : ℕ) : ℝ) * W)⌉₊ := by
  classical
  refine burningNumber_le_ceil_sqrt_of_coveringWalk hG p.getVert ?_ delay positive ?_
  · intro i
    by_cases hi : i < p.length
    · exact Or.inr (p.adj_getVert_succ hi)
    · exact Or.inl ((p.getVert_of_length_le (i := i) (by omega)).trans
        (p.getVert_of_length_le (i := i + 1) (by omega)).symm)
  · intro x
    refine ⟨p.support.idxOf x, ?_, p.getVert_support_idxOf (covers x)⟩
    simpa only [SimpleGraph.Walk.length_support] using List.idxOf_lt_length_iff.mpr (covers x)

/-- Yu's constant applies if the number of walk positions is at most 16/15 times the order. -/
theorem burningRatio_le_proposed_of_short_walk [Fintype V] (hG : G.Connected)
    {u v : V} (p : G.Walk u v) (covers : ∀ x, x ∈ p.support)
    (positive : 0 < maximumDelay w)
    (short : 15 * (p.length + 1) ≤ 16 * Fintype.card V) :
    burningRatio G w hG ≤ 4 / Real.sqrt 15 +
      1 / Real.sqrt ((Fintype.card V : ℝ) * maximumDelay w) := by
  have : Nonempty V := ⟨u⟩
  have npos : 0 < Fintype.card V := Fintype.card_pos
  have hW : 0 < (maximumDelay w : ℝ) := by exact_mod_cast positive
  have nposR : 0 < (Fintype.card V : ℝ) := by exact_mod_cast npos
  let rad := Real.sqrt ((Fintype.card V : ℝ) * maximumDelay w)
  have radpos : 0 < rad := Real.sqrt_pos.2 (mul_pos nposR hW)
  have bound : (burningNumber G w hG : ℝ) ≤
      Real.sqrt (((p.length + 1 : ℕ) : ℝ) * maximumDelay w) + 1 :=
    (Nat.cast_le.mpr (burningNumber_le_ceil_sqrt_of_walk_support hG p covers
      (fun x => Finset.le_sup (f := w) (Finset.mem_univ x)) positive)).trans
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have rootbound : Real.sqrt (((p.length + 1 : ℕ) : ℝ) * maximumDelay w) ≤
      4 / Real.sqrt 15 * rad := by
    have hshort : 15 * ((p.length + 1 : ℕ) : ℝ) ≤ 16 * (Fintype.card V : ℝ) := by
      exact_mod_cast short
    have h15 : 0 < Real.sqrt 15 := by positivity
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, div_pow,
      Real.sq_sqrt (by norm_num : 0 ≤ (15 : ℝ))]
    dsimp [rad]
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hshort hW.le]
  change (burningNumber G w hG : ℝ) / rad ≤ 4 / Real.sqrt 15 + 1 / rad
  rw [div_le_iff₀ radpos, add_mul, div_mul_cancel₀ _ radpos.ne']
  exact bound.trans (add_le_add_left rootbound _)

end YuWeightedBurning

#print axioms YuWeightedBurning.burningNumber_le_of_coveringWalk
#print axioms YuWeightedBurning.burningNumber_le_ceil_sqrt_of_coveringWalk
#print axioms YuWeightedBurning.burningRatio_le_proposed_of_short_walk
