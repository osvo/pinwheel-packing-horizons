import Packing.Basic

/-! Exact finite lifetime. -/
namespace Packing

def Lifetime (a : Team) (L : ℕ) : Prop := Pack a L ∧ ¬ Pack a (L+1)

variable {a : Team} {L : ℕ}

theorem pack_zero (pos : Positive a) : Pack a 0 := by
  refine ⟨fun _ => 0,fun i hi s hs => ?_⟩
  have := pos _ (per_mem hi)
  omega

theorem lifetime_iff : Lifetime a L ↔ IsGreatest {n | Pack a n} L := by
  constructor
  · rintro ⟨yes,no⟩
    refine ⟨yes,?_⟩
    intro m hm
    by_contra! gt
    exact no (Pack.mono hm gt)
  · rintro ⟨yes,high⟩
    refine ⟨yes,fun no => ?_⟩
    have z : L+1 ≤ L := high no
    omega

theorem lifetime_exists (pos : Positive a) (bad : ¬ Forever a) : ∃ L, Lifetime a L := by
  classical
  have ex := not_forall.mp bad
  let n := Nat.find ex
  have no : ¬ Pack a n := Nat.find_spec ex
  have hn : 0 < n := by
    by_contra! z
    rw [show n = 0 by omega] at no
    exact no (pack_zero pos)
  refine ⟨n-1,not_not.mp (Nat.find_min ex (show n-1 < n by omega)),?_⟩
  rwa [Nat.sub_add_cancel hn]

end Packing
