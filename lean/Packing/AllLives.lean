import Packing.Classification
import Packing.Multi

/-!
Exact lifetimes for the entire classified region, including arbitrary
tails and all small exceptions. The value of lastDay is used only for
listed teams. For all other teams every finite window is feasible.
-/
namespace Packing
open Dag Rims

variable {a t : Team} {n b p q : ℕ}

def single (b p : ℕ) : ℕ :=
  if b = 1 then (if p = 3 ∨ p = 5 then p else p+1)
  else if b = 2 then (if p = 4 then 5 else if p = 6 ∨ p = 7 then 8 else p+3)
  else (if p = 9 then 14 else if 13 ≤ p ∧ p ≤ 15 then 21 else p+9)

def tailLife (b : ℕ) : Team → ℕ
  | [] => 0
  | [p] => single b p
  | p::q::t => multi b p q t

def lastDay : Team → ℕ
  | 2::3::t => tailLife 1 t
  | 3::4::4::t => tailLife 2 t
  | 3::4::7::9::t => tailLife 5 t
  | a => tabulated extraTable a

theorem single_long (core : Central a b) (hb : 0 < b) (hp : b ≤ p)
    (h : Anchors a b (p+2*b-1)) : Lifetime (a++[p]) (p+2*b-1) := by
  refine ⟨both h hp (by omega) hb (by omega),fun bad => ?_⟩
  have z := upper core bad
  omega

theorem single23 (hp : 3 ≤ p) : Lifetime [2,3,p] (single 1 p) := by
  by_cases sm : p ≤ 5
  · interval_cases p <;> apply shortTable_sound <;> decide +kernel
  rw [show single 1 p = p+2*1-1 by simp [single]; omega]
  exact single_long central23 (by decide) (by omega) (anchors23 (by omega))

theorem single344 (hp : 4 ≤ p) : Lifetime [3,4,4,p] (single 2 p) := by
  by_cases sm : p ≤ 7
  · interval_cases p <;> apply shortTable_sound <;> decide +kernel
  rw [show single 2 p = p+2*2-1 by simp [single]; split_ifs <;> omega]
  exact single_long central344 (by decide) (by omega) (anchors344 (by omega))

theorem single3479 (hp : 9 ≤ p) : Lifetime [3,4,7,9,p] (single 5 p) := by
  by_cases sm : p ≤ 15
  · interval_cases p <;> apply shortTable_sound <;> decide +kernel
  rw [show single 5 p = p+2*5-1 by simp [single]; split_ifs <;> omega]
  exact single_long central3479 (by decide) (by omega) (anchors3479 (by omega))

theorem multiple_cost (mass : P (a++p::q::t) ≤ H) : D a + rate p ≤ H := by
  simpa only [D_append,D_single] using
    (P_prefix (a++[p]) (by simp : q::t ≠ [])).trans
      (show P ((a++[p])++q::t) ≤ H by simpa using mass)

theorem multiple_size (base : D a = 5/6) (mass : P (a++p::q::t) ≤ H)
    (pos : 0 < p) : 252 ≤ p := by
  have le := multiple_cost mass
  rw [base,H,rate] at le
  have comp : (1:ℚ) / p ≤ 1/252 := by linarith
  by_contra! low
  have h : (1:ℚ) / 252 < 1 / p :=
    one_div_lt_one_div_of_lt (by exact_mod_cast pos) (by exact_mod_cast low)
  exact h.not_ge comp

theorem rigid_life (pos : Positive a) (ord : Sorted a) (mass : P a ≤ H)
    (rigid : Rigid a) : Lifetime a (lastDay a) := by
  obtain ⟨u,mem,t,ne,rfl⟩ := rigid
  have ot := (List.pairwise_append.mp ord).2
  obtain _|⟨p,t⟩ := t
  · contradiction
  have pp := pos p (by simp)
  have bound : ∀ x ∈ u, x ≤ p := fun x hx => ot.2 x hx p (by simp)
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · cases t with
    | nil => exact single23 (bound 3 (by simp))
    | cons q t =>
      have size := multiple_size (by norm_num [D,rate]) mass pp
      exact multi_lifetime central23 thin23 (fun _ h => anchors23 (by omega))
        (by decide) (by decide) (by omega) ot.1
  · cases t with
    | nil => exact single344 (bound 4 (by simp))
    | cons q t =>
      have size := multiple_size (by norm_num [D,rate]) mass pp
      exact multi_lifetime central344 thin344 (fun _ h => anchors344 h)
        (by decide) (by decide) (by omega) ot.1
  · cases t with
    | nil => exact single3479 (bound 9 (by simp))
    | cons q t =>
      have h := multiple_cost mass
      rw [show D [3,4,7,9] = H by decide +kernel] at h
      linarith [rate_pos pp]

theorem tabulated_eq (mem : (a,n) ∈ extraTable) : lastDay a = tabulated extraTable a := by
  simp only [extraTable,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  repeat' first | cases_type Or | cases_type And | subst a
  all_goals rfl

theorem classified_lifetime (pos : Positive a) (ord : Sorted a) (mass : P a ≤ H)
    (listed : Listed a) : Lifetime a (lastDay a) := by
  rcases listed with rigid|extra
  · exact rigid_life pos ord mass rigid
  · rw [tabulated_eq (extra_mem ord extra)]
    exact extra_lifetime ord extra

theorem every_window (pos : Positive a) (ord : Sorted a) (mass : P a ≤ H) (n : ℕ) :
    Pack a n ↔ ¬ Listed a ∨ n ≤ lastDay a := by
  by_cases listed : Listed a
  · have life := classified_lifetime pos ord mass listed
    rw [or_iff_right (not_not.mpr listed)]
    exact ⟨fun h => lifetime_iff.mp life |>.2 h,fun le => life.1.mono le⟩
  · have ok := (sufficient pos ord mass).resolve_left listed
    exact ⟨fun _ => .inl listed,fun _ => ok n⟩

#print axioms classified_lifetime
#print axioms every_window
end Packing
