import Packing.Words
import Mathlib.Tactic.IntervalCases

/-! Exact thresholds, all equality cases and a checker for partitions of sorted tuples. -/
namespace Packing

structure Row where
  num : ℕ
  den : ℕ
  cases : List Team

def row : ℕ → Row
  | 0 => ⟨0,1,[]⟩
  | 1 => ⟨2,1,[[1,1]]⟩
  | 2 => ⟨3,2,[[1,2],[2,2,2]]⟩
  | 3 => ⟨4,3,[[1,3],[2,2,3],[3,3,3,3]]⟩
  | 4 => ⟨7,6,[[2,3,3]]⟩
  | 5 => ⟨7,6,[[2,3,3],[3,3,4,4]]⟩
  | 6 => ⟨31,30,[[2,3,5]]⟩
  | n+7 => ⟨5*(n+5)+6, 6*(n+5),
     if n = 2 then [[2,3,n+5],[3,4,4,7]] else [[2,3,n+5]]⟩

def beta (n : ℕ) : ℚ := (row n).num / ((row n).den : ℚ)

theorem den_pos (n : ℕ) : 0 < (row n).den := by
  by_cases h : n < 7
  · interval_cases n <;> decide
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7 ≤ n)
    rw [Nat.add_comm,row]
    simp

theorem beta_eq {n : ℕ} (h : 7 ≤ n) : beta n = 5/6 + rate (n-2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm,beta,row]
  change (((5*(m+5)+6:ℕ) : ℚ) / ((6*(m+5):ℕ) : ℚ)) = 5/6 + rate (m+5)
  simp only [rate,Nat.cast_add,Nat.cast_mul]
  push_cast
  field_simp

theorem cases_big {n : ℕ} (h : 10 ≤ n) : (row n).cases = [[2,3,n-2]] := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7 ≤ n)
  rw [Nat.add_comm,row]
  have ne : m ≠ 2 := by omega
  simp [ne]

namespace FiniteCheck

inductive Tree where
  | high
  | word (c : ℕ)
  | exceptional (a : Team)
  | cut (i m : ℕ) (l r : Tree)

def up (hi : ℕ → ℕ) (i m j : ℕ) := if j ≤ i then min (hi j) m else hi j
def down (lo : ℕ → ℕ) (i m j : ℕ) := if i ≤ j then max (lo j) (m+1) else lo j

def check (target : Row) (n k : ℕ) (lo hi : ℕ → ℕ) : Tree → Bool
  | .high => decide (target.num * unit < ticks hi k * target.den)
  | .word c => certify c n k lo
  | .exceptional e => decide (e ∈ target.cases) && decide (k = e.length) &&
      all (fun i => decide (lo i = per e i ∧ hi i = per e i)) k
  | .cut i m l r => decide (i < k) && check target n k lo (up hi i m) l && check target n k (down lo i m) hi r

theorem check_sound {a : Team} {n : ℕ} {target : Row} (valid : 0 < target.den)
    (pos : Positive a) (ord : Sorted a)
    (bad : ¬ Pack a n) (mass : D a ≤ (target.num:ℚ) / target.den)
    (lo hi : ℕ → ℕ) (bot : ∀ i < a.length, lo i ≤ per a i)
    (top : ∀ i < a.length, per a i ≤ hi i) (t : Tree)
    (ok : check target n a.length lo hi t = true) : a ∈ target.cases := by
  induction t generalizing lo hi with
  | high =>
    have lt : target.num * unit < ticks hi a.length * target.den :=
      of_decide_eq_true ok
    have h : (target.num : ℚ) * unit < (ticks hi a.length : ℚ) * target.den := by
      exact_mod_cast lt
    have pd : (0:ℚ) < target.den := by exact_mod_cast valid
    have le := (le_div_iff₀ pd).mp mass
    have upper := mul_le_mul_of_nonneg_right (ticks_le pos top) pd.le
    have u : (0:ℚ) ≤ unit := by positivity
    nlinarith [mul_le_mul_of_nonneg_right le u]
  | word c => exact (bad (realize ok bot)).elim
  | exceptional e =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have eq : a = e := by
      apply List.ext_getElem ok.1.2
      intro i ha he
      have f : lo i = per e i ∧ hi i = per e i := of_decide_eq_true (all_spec ok.2 i ha)
      rw [←per_get ha,←per_get he]
      exact le_antisymm ((top _ ha).trans_eq f.2) (f.1 ▸ bot _ ha)
    exact eq.symm ▸ ok.1.1
  | cut i m l r il ir =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases split : per a i ≤ m
    · apply il lo (up hi i m) bot _ ok.1.2
      intro j hj
      unfold up
      split
      · exact le_min (top j hj) ((sorted_le ord (by assumption) ok.1.1).trans split)
      · exact top j hj
    · apply ir (down lo i m) hi _ top ok.2
      intro j hj
      unfold down
      split
      · exact max_le (bot j hj) (le_trans (by omega : m+1 ≤ per a i)
          (sorted_le ord (by assumption) hj))
      · exact bot j hj

def Verified (n k : ℕ) : Prop := ∃ t, check (row n) n k (fun _ => 1) (fun _ => n) t = true

def cap (n : ℕ) := n * (row n).num / (row n).den

theorem len_D {a : Team} {n : ℕ} (pos : Positive a) (top : Bounded a n) :
    (a.length : ℚ) ≤ D a * n := by
  induction a with
  | nil => simp
  | cons p a ih =>
    have pp := pos p (by simp)
    have hn := top p (by simp)
    have e := ih (fun x hx => pos x (by simp [hx])) (fun x hx => top x (by simp [hx]))
    have one : (1:ℚ) ≤ rate p * n := by
      rw [rate,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by exact_mod_cast pp),one_mul]
      exact_mod_cast hn
    simp only [List.length_cons,Nat.cast_succ,D_cons,add_mul]
    linarith

theorem len_cap {a : Team} {n : ℕ} (pos : Positive a) (top : Bounded a n)
    (mass : D a ≤ beta n) : a.length ≤ cap n := by
  have den : (0:ℚ) < (row n).den := by exact_mod_cast den_pos n
  have h := (len_D pos top).trans (mul_le_mul_of_nonneg_right mass (by positivity))
  rw [beta,div_mul_eq_mul_div,mul_comm ((row n).num : ℚ),le_div_iff₀ den] at h
  apply (Nat.le_div_iff_mul_le (den_pos n)).mpr
  exact_mod_cast h

theorem bounded_sound {a : Team} {n : ℕ} (pos : Positive a) (ord : Sorted a)
    (top : Bounded a n) (bad : ¬ Pack a n) (mass : D a ≤ beta n)
    (cert : ∀ k, 0 < k → k ≤ cap n → Verified n k) :
    a ∈ (row n).cases := by
  have ne : 0 < a.length := by
    cases a with
    | nil => exact (bad (pack_nil n)).elim
    | cons => simp
  obtain ⟨t,ok⟩ := cert _ ne (len_cap pos top mass)
  exact check_sound (target:=row n) (den_pos n) pos ord bad mass (fun _ => 1) (fun _ => n)
    (fun i hi => pos _ (per_mem hi)) (fun i hi => top _ (per_mem hi)) t ok

end FiniteCheck
end Packing

