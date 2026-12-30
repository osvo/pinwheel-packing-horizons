import Packing.Cover

/-!
Combine certificates on adjacent, left-open and right-closed bands of
the penultimate demand. Each band uses the same scale and fixed prefix.
-/
namespace Packing.Rational

def scaled (U z : ℕ) : ℚ := (z:ℚ) / U
def Limits.prefix (g : Limits) : Jobs := g.fixed.map (scaled g.unit)
def Limits.bound (g : Limits) : ℚ := scaled g.unit g.top

def Covered (g : Limits) (n L R : ℕ) : Prop :=
  ∀ d, Shape g.prefix g.bound d → d.length = n+1 →
    (L:ℚ) < demand d (n-1) * g.unit →
    demand d (n-1) * g.unit ≤ R → Sched d

variable {g : Limits} {d : Jobs} {L M R n i fuel : ℕ} {tree : Plan n}

theorem scale_cancel (hu : 0 < g.unit) (z : ℕ) :
    scaled g.unit z * g.unit = z := by
  exact div_mul_cancel₀ _ (by exact_mod_cast hu.ne')

theorem pref_value (hu : 0 < g.unit) (h : Shape g.prefix g.bound d)
    (hi : i < g.fixed.length) : demand d i * g.unit = (per g.fixed i : ℚ) := by
  obtain ⟨t,rfl,_⟩ := h.form
  rw [demand_append _ (by simpa [Limits.prefix] : i < g.prefix.length)]
  unfold Limits.prefix
  rw [demand_get (by simpa),List.getElem_map,per_get hi,scale_cancel hu]

theorem tail_le (hu : 0 < g.unit) (h : Shape g.prefix g.bound d)
    (hd : i < d.length) (hi : g.fixed.length ≤ i) : demand d i * g.unit ≤ g.top := by
  obtain ⟨t,rfl,lim⟩ := h.form
  have l : g.prefix.length ≤ i := by simpa [Limits.prefix] using hi
  rw [demand_right _ l]
  rw [List.length_append] at hd
  have m := lim _ (demand_mem (show i-g.prefix.length < t.length by omega))
  exact (mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α:=ℚ) g.unit)).trans_eq
    (scale_cancel hu g.top)

theorem region_of_shape (hu : 0 < g.unit) (hn : 0 < n)
    (h : Shape g.prefix g.bound d) (len : d.length = n+1)
    (up : demand d (n-1) * g.unit ≤ R) : Region g n R d := by
  refine ⟨hu,hn,len,h.ord,h.budget,?_,?_⟩
  · intro i hi
    let z := if i < g.fixed.length then per g.fixed i else g.top
    have le : demand d i * g.unit ≤ z := by
      dsimp only [z]
      split
      · exact (pref_value hu h (by assumption)).le
      · exact tail_le hu h (by omega) (by omega)
    unfold Limits.high
    dsimp only
    split
    · rw [Nat.cast_min]
      exact le_min le (by rwa [show i=n-1 by omega])
    · exact le
  · intro i hi
    rcases h.old _ (demand_mem (show i < d.length by omega)) with org|small
    · exact .inl org
    have s := small _ (demand_mem (show n-1 < d.length by omega))
    have z := mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α:=ℚ) g.unit)
    exact .inr (by linarith)

theorem cover_band (hu : 0 < g.unit) (hn : 0 < n)
    (ok : verify g R fuel (g.low L) tree = true) : Covered g n L R := by
  intro d h len left right
  refine verify_sound (region_of_shape hu hn h len right) ?_ ok
  intro i hi
  unfold Limits.low
  split
  · exact above_even.mpr (pref_value hu h (by assumption)).ge
  · have m := h.ord.le (show i ≤ n-1 by omega) (by omega)
    exact above_odd.mpr (left.trans_le
      (mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α:=ℚ) g.unit)))

theorem Covered.join (a : Covered g n L M) (b : Covered g n M R) : Covered g n L R := by
  intro d h len left right
  rcases le_or_gt (demand d (n-1) * g.unit) (M:ℚ) with le|gt
  · exact a d h len left le
  · exact b d h len gt right

theorem complete_bands (hu : 0 < g.unit) (hn : 0 < n)
    (endR : 211*g.unit ≤ 252*n*R) (h : Covered g n 0 R) :
    BaseCase g.prefix g.bound (n+1) := by
  intro d shape len
  have low : ∀ y ∈ d.dropLast, demand d (n-1) ≤ y := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
    rw [List.getElem_dropLast,←demand_get]
    rw [List.length_dropLast,len] at hi
    exact shape.ord.le (by omega) (by omega)
  have le := (sum_lower low).trans shape.budget
  rw [List.length_dropLast,len,Nat.add_sub_cancel] at le
  have pos := shape.pos _ (demand_mem (show n-1 < d.length by omega))
  refine h d shape len ?_ ?_
  · push_cast
    exact mul_pos pos (by exact_mod_cast hu)
  · have lim : (211:ℚ)*g.unit ≤ 252*n*R := by exact_mod_cast endR
    have t := mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℚ) g.unit)
    unfold H at t
    apply (mul_le_mul_iff_right₀ (by exact_mod_cast hn : (0:ℚ) < n)).mp
    linarith only [lim,t]

end Packing.Rational
