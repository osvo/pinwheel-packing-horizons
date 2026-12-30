import Packing.Threshold
import Packing.Lifetime

/-! Exact sharp bounds on survival in terms of excess density. -/
namespace Packing

def excess (a : Team) := D a - 5/6

variable {a : Team} {L : ℕ}

theorem gap_small (h : L ≤ 6) : 31/30 ≤ beta (L+1) := by
  interval_cases L <;> norm_num [beta,row]

theorem gap_pos (L : ℕ) : 0 < beta (L+1) - 5/6 := by
  by_cases h : L ≤ 6
  · linarith [gap_small h]
  rw [beta_eq (by omega)]
  linarith [rate_pos (show 0 < L+1-2 by omega)]

theorem lifetime_cost (pos : Positive a)
    (life : Lifetime a L) :
    0 < excess a ∧ 1 / excess a ≤ 1 / (beta (L+1) - 5/6) := by
  have low := failure_bound (Nat.succ_pos _) pos life.2
  have t : beta (L+1)-5/6 ≤ excess a := by unfold excess; linarith
  exact ⟨(gap_pos L).trans_le t,one_div_le_one_div_of_le (gap_pos L) t⟩

theorem gap_large (h : 6 ≤ L) : 1 / (beta (L+1)-5/6) = (L:ℚ) - 1 := by
  rw [beta_eq (by omega),add_sub_cancel_left,rate,one_div_one_div,
      Nat.cast_sub (by omega : 2 ≤ L+1)]
  push_cast
  ring

theorem survival (pos : Positive a)
    (life : Lifetime a L) (near : excess a < 1/5) :
    0 < excess a ∧ 1 + 1 / excess a ≤ (L:ℚ) := by
  have h := lifetime_cost pos life
  have le : 7 ≤ L := by
    by_contra! lt
    have u := failure_bound (Nat.succ_pos _) pos life.2
    unfold excess at near
    linarith [gap_small (show L ≤ 6 by omega)]
  rw [gap_large (by omega)] at h
  exact ⟨h.1,by linarith [h.2]⟩

theorem universal_survival (pos : Positive a)
    (life : Lifetime a L) : 0 < excess a ∧ 1 / excess a - 6/7 ≤ (L:ℚ) := by
  obtain ⟨hp,hu⟩ := lifetime_cost pos life
  refine ⟨hp,?_⟩
  by_cases h : L < 6
  · interval_cases L <;> norm_num [beta,row] at hu ⊢ <;> linarith
  rw [gap_large (by omega)] at hu
  linarith

theorem sharp_near (h : 7 ≤ L) :
    Positive [2,3,L-1] ∧ Lifetime [2,3,L-1] L ∧
    excess [2,3,L-1] < 1/5 ∧ 1 + 1 / excess [2,3,L-1] = (L:ℚ) := by
  have d : excess [2,3,L-1] = 1 / ((L:ℚ)-1) := by
    simp only [excess,D_cons,D_nil,rate,Nat.cast_sub (by omega : 1 ≤ L)]
    push_cast
    ring
  have r : (7:ℚ) ≤ L := by exact_mod_cast h
  refine ⟨by simp [Positive]; omega,⟨Boundary.pack23 h le_rfl,?_⟩,?_,?_⟩
  · have z := no23 (L-1)
    rwa [show L-1+2 = L+1 by omega] at z
  · rw [d]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · rw [d,one_div_one_div]
    ring

theorem sharp_global :
    Lifetime [1,1] 0 ∧ 1 / excess [1,1] - 6/7 = 0 := by
  exact ⟨⟨pack_zero (by simp [Positive]),Boundary.other_failures.1⟩,by norm_num [excess,D,rate]⟩

#print axioms survival
#print axioms universal_survival
#print axioms sharp_near
#print axioms sharp_global

end Packing
