import Packing.Sufficient
import Packing.FiniteLives
import Packing.Center
import Mathlib.Tactic.IntervalCases

/-! The classification at P ≤ 211/252, with sharpness of the two cutoffs. -/
namespace Packing
open Dag Rims

variable {a : Team}

def tabulated (table : List (Team × ℕ)) (a : Team) : ℕ :=
  ((table.find? fun b => b.1 == a).map Prod.snd).getD 0

theorem extra_mem (ord : Sorted a) (extra : Extra a) :
    (a,tabulated extraTable a) ∈ extraTable := by
  obtain ⟨b,mem,z,le,rfl⟩ := extra
  simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change z ≤ 7 at le
    have low : 5 ≤ z := (snoc_sorted ord).2 _ (by decide +kernel)
    interval_cases z <;> decide +kernel
  · change z ≤ 15 at le
    have low : 10 ≤ z := (snoc_sorted ord).2 _ (by decide +kernel)
    interval_cases z <;> decide +kernel
  · change z ≤ 11 at le
    have low : 8 ≤ z := (snoc_sorted ord).2 _ (by decide +kernel)
    interval_cases z <;> decide +kernel
  · change z ≤ 8 at le
    have low : 7 ≤ z := (snoc_sorted ord).2 _ (by decide +kernel)
    interval_cases z <;> decide +kernel
  · change z ≤ 10 at le
    have low : 9 ≤ z := (snoc_sorted ord).2 _ (by decide +kernel)
    interval_cases z <;> decide +kernel
  · change z ≤ 9 at le
    have low : 6 ≤ z := (snoc_sorted ord).2 _ (by decide +kernel)
    interval_cases z <;> decide +kernel
  · change z ≤ 11 at le
    have low : 9 ≤ z := (snoc_sorted ord).2 _ (by decide +kernel)
    interval_cases z <;> decide +kernel
  · change z ≤ 9 at le
    have low : 8 ≤ z := (snoc_sorted ord).2 _ (by decide +kernel)
    interval_cases z <;> decide +kernel
  · change z ≤ 7 at le
    have low : 7 ≤ z := (snoc_sorted ord).2 _ (by decide +kernel)
    interval_cases z
    decide +kernel

theorem extra_lifetime (ord : Sorted a) (extra : Extra a) :
    Lifetime a (tabulated extraTable a) := extraTable_sound (extra_mem ord extra)

theorem rigid_impossible (rigid : Rigid a) : ¬ Forever a := by
  obtain ⟨b,mem,t,ne,rfl⟩ := rigid
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact rigid_fails central23 ne
  · exact rigid_fails central344 ne
  · exact rigid_fails central3479 ne

theorem classification (pos : Positive a) (ord : Sorted a) (mass : P a ≤ H) :
    ¬ Forever a ↔ Listed a := by
  refine ⟨fun bad => (sufficient pos ord mass).resolve_right bad,?_⟩
  rintro (rigid|extra)
  · exact rigid_impossible rigid
  · exact fun h => (extra_lifetime ord extra).2 (h _)

theorem rectangle_iff (pos : Positive a) (ord : Sorted a)
    (mass : P a < H) (low : D a < 25/28) : ¬ Forever a ↔ Primary a := by
  refine ⟨rectangle pos ord mass low,?_⟩
  rintro (⟨t,ne,rfl⟩|⟨t,ne,rfl⟩)
  · exact rigid_fails central23 ne
  · exact rigid_fails central344 ne

theorem critical_extra :
    P [3,4,7,10,15] < H ∧ D [3,4,7,10,15] = 25/28 ∧
      ¬ Primary [3,4,7,10,15] ∧ Lifetime [3,4,7,10,15] 33 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,life8⟩
  simp [Primary]

theorem critical_prefix (p : ℕ) :
    P [3,4,7,9,p] = H ∧ D [3,4,7,9,p] = H + rate p ∧
      ¬ Primary [3,4,7,9,p] ∧ ¬ Forever [3,4,7,9,p] := by
  refine ⟨?_,?_,by simp [Primary],rigid_fails (t:=[p]) central3479 (by simp)⟩
  · exact P_last [3,4,7,9] p |>.trans (by decide +kernel)
  · change D ([3,4,7,9]++[p]) = _
    rw [D_append,D_single,show D [3,4,7,9] = H by decide +kernel]

#print axioms classification
#print axioms rectangle_iff
#print axioms extra_lifetime

end Packing
