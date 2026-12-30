import Packing.Basic

/-!
A proof checker for finite words. Each task owns a bit mask of the days
it occupies. Out-of-range labels represent idle slots.
-/
namespace Packing.FiniteCheck

def mask (c i : ℕ) := (c >>> (32*i)) &&& 4294967295
def union (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => mask c k ||| union c k
def disjoint (c : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (mask c k &&& union c k = 0) && disjoint c k

theorem in_union {c k i t : ℕ} (hi : i < k) (bit : (mask c i).testBit t = true) :
    (union c k).testBit t = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [union,Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le (show i ≤ k by omega) with h|rfl
    · exact .inr (ih h)
    · exact .inl bit

theorem unique {c k i j t : ℕ} (dis : disjoint c k = true) (hi : i < k) (hj : j < k)
    (first : (mask c i).testBit t = true) (second : (mask c j).testBit t = true) : i = j := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [disjoint,Bool.and_eq_true,decide_eq_true_eq] at dis
    have ex (b : (mask c k).testBit t = true) (u : (union c k).testBit t = true) : False := by
      have e := congrArg (fun v : ℕ => v.testBit t) dis.1
      simp [Nat.testBit_and,b,u] at e
    have ii : i < k ∨ i = k := by omega
    have jj : j < k ∨ j = k := by omega
    rcases ii with h | rfl <;> rcases jj with l | rfl
    · exact ih dis.2 h l
    · exact (ex second (in_union h first)).elim
    · exact (ex first (in_union l second)).elim
    · rfl

def spread (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => v ||| (spread v d >>> 1)

theorem spread_sound {v t p : ℕ} (h : (spread v p).testBit t = true) :
    ∃ u, t ≤ u ∧ u < t+p ∧ v.testBit u = true := by
  induction p generalizing t with
  | zero => simp [spread] at h
  | succ p ih =>
    rw [spread,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
    rcases h with yes|more
    · exact ⟨t,le_rfl,by omega,yes⟩
    · obtain ⟨u,l,r,z⟩ := ih more
      exact ⟨u,by omega,by omega,z⟩

def all (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => f k && all f k

theorem all_spec {f : ℕ → Bool} {k : ℕ} (h : all f k = true) : ∀ i < k, f i = true := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [all,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_or_eq_of_le (show i ≤ k by omega) with h'|rfl
    · exact ih h.2 i h'
    · exact h.1

def blockTest (c i p n : ℕ) : Bool :=
  let m := 2^(n+1-p)-1
  decide (spread (mask c i) p &&& m = m)

theorem block_sound {c i p n : ℕ} (h : blockTest c i p n = true) (s : ℕ) (hs : s+p ≤ n) :
    ∃ u, s ≤ u ∧ u < s+p ∧ (mask c i).testBit u = true := by
  apply spread_sound
  unfold blockTest at h
  simp only [decide_eq_true_eq] at h
  have e := congrArg (fun v : ℕ => v.testBit s) h
  have lt : s < n+1-p := by omega
  simpa [Nat.testBit_and,Nat.testBit_two_pow_sub_one,lt] using e

def certify (c n k : ℕ) (lo : ℕ → ℕ) : Bool :=
  disjoint c k && all (fun i => blockTest c i (lo i) n) k

theorem realize {a : Team} {c n : ℕ} {lo : ℕ → ℕ}
    (h : certify c n a.length lo = true) (low : ∀ i < a.length, lo i ≤ per a i) :
    Pack a n := by
  rw [certify,Bool.and_eq_true] at h
  let hit (t : ℕ) := ∃ j < a.length, (mask c j).testBit t = true
  classical
  let f (t : ℕ) := if yes : hit t then yes.choose else a.length
  refine ⟨f,fun i hi s hs => ?_⟩
  have le := low _ hi
  obtain ⟨t,ht,lt,b⟩ := block_sound (all_spec h.2 _ hi) s (by omega)
  have y : hit t := ⟨i,hi,b⟩
  refine ⟨t,ht,by omega,?_⟩
  simp only [f,dif_pos y]
  exact unique h.1 y.choose_spec.1 hi y.choose_spec.2 b

def unit : ℕ := 5354228880
def ticks (hi : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => ticks hi k + unit / hi k

theorem tick_le {p q : ℕ} (hp : 0 < p) (le : p ≤ q) :
    ((unit/q : ℕ) : ℚ) ≤ rate p * (unit : ℚ) := by
  calc
    _ ≤ rate q * (unit : ℚ) := by
      rw [rate,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by exact_mod_cast (show 0<q by omega))]
      exact_mod_cast Nat.div_mul_le_self unit q
    _ ≤ _ := mul_le_mul_of_nonneg_right (rate_anti hp le) (by positivity)

theorem ticks_le {a : Team} {hi : ℕ → ℕ}
    (pos : Positive a) (top : ∀ i < a.length, per a i ≤ hi i) :
    (ticks hi a.length : ℚ) ≤ D a * unit := by
  induction a using List.reverseRecOn with
  | nil => simp [ticks]
  | append_singleton a p ih =>
    have pp := snoc_positive pos
    have sub : ∀ i < a.length, per a i ≤ hi i := by
      intro i h
      simpa only [per_append _ h] using top i (by simp; omega)
    have last := top a.length (by simp)
    rw [per_last] at last
    simp only [List.length_append,List.length_singleton,ticks,Nat.cast_add,D_append,D_single,add_mul]
    exact add_le_add (ih pp.1 sub) (tick_le pp.2 last)

end Packing.FiniteCheck

