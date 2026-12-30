import Packing.Potential
import Packing.Calendar

/-!
Lower bounds on a descending vector of demands, in integer units U.
Even code 2m means at least m/U. Odd code 2m+1 means strictly more.
The code of a rejection is the first bound outside a calendar endpoint.
-/
namespace Packing.Rational

def Above (U z : ℕ) (x : ℚ) : Prop :=
  ((z/2:ℕ):ℚ) ≤ x*U ∧ (z%2 = 1 → ((z/2:ℕ):ℚ) < x*U)

variable {U z m n i j : ℕ} {x y : ℚ} {d : Jobs} {c : Calendar}

theorem above_even : Above U (2*m) x ↔ (m:ℚ) ≤ x*U := by
  simp [Above]
theorem above_odd : Above U (2*m+1) x ↔ (m:ℚ) < x*U := by
  rw [Above,show (2*m+1)/2=m by omega,show (2*m+1)%2=1 by omega]
  exact ⟨fun h => h.2 rfl,fun h => ⟨h.le,fun _ => h⟩⟩

theorem Above.mono (h : Above U z x) (xy : x ≤ y) : Above U z y := by
  have l := mul_le_mul_of_nonneg_right xy (Nat.cast_nonneg (α:=ℚ) U)
  exact ⟨h.1.trans l,fun e => (h.2 e).trans_le l⟩

theorem Above.max (h : Above U m x) (q : Above U n x) : Above U (max m n) x := by
  rcases le_total m n with a|a
  · rwa [max_eq_right a]
  · rwa [max_eq_left a]

theorem Above.min (h : Above U m x ∨ Above U n x) : Above U (min m n) x := by
  have weaken {a b : ℕ} (u : Above U a x) (le : b ≤ a) : Above U b x := by
    have l : ((b/2:ℕ):ℚ) ≤ ((a/2:ℕ):ℚ) := by exact_mod_cast (show b/2 ≤ a/2 by omega)
    refine ⟨l.trans u.1,?_⟩
    intro eq
    by_cases same : a/2 = b/2
    · rw [←same]; exact u.2 (by omega)
    · exact lt_of_lt_of_le (by exact_mod_cast (show b/2 < a/2 by omega)) u.1
  exact h.elim (fun u => weaken u (min_le_left _ _)) (fun u => weaken u (min_le_right _ _))

theorem Above.cut (h : Above U z x) (hi : x*U ≤ m) : z ≤ 2*m := by
  by_contra! lt
  have low : ((m:ℕ):ℚ) ≤ (z/2:ℕ) := by exact_mod_cast (show m ≤ z/2 by omega)
  have eq : z/2 = m := by exact_mod_cast le_antisymm (h.1.trans hi) low
  exact (h.2 (by omega)).not_ge (hi.trans low)

def edge (U : ℕ) (c : Calendar) (i : ℕ) :=
  2 * (c.num i * U / c.den i) + if c.flag i = 0 then 1 else 0

theorem outside (hu : 0 < U) (vp : 0 < c.den i)
    (no : ¬ c.admits i x) : Above U (edge U c i) x := by
  have eu : (0:ℚ) < U := by exact_mod_cast hu
  have ev : (0:ℚ) < c.den i := by exact_mod_cast vp
  have cost : ((c.num i*U/c.den i:ℕ):ℚ) * c.den i ≤ (c.num i:ℚ)*U := by
    exact_mod_cast Nat.div_mul_le_self (c.num i*U) (c.den i)
  unfold edge
  by_cases eq : c.flag i = 0
  · rw [if_pos eq,above_odd]
    have lt : (c.num i:ℚ) < x*c.den i := by
      by_contra! le
      exact no ⟨le,fun ne => (ne eq).elim⟩
    apply (mul_lt_mul_iff_left₀ ev).mp
    have up := mul_lt_mul_of_pos_right lt eu
    linarith only [cost,up]
  · rw [if_neg eq,Nat.add_zero,above_even]
    have le : (c.num i:ℚ) ≤ x*c.den i := by
      by_contra! lt
      exact no ⟨lt.le,fun _ => lt⟩
    apply (mul_le_mul_iff_left₀ ev).mp
    have up := mul_le_mul_of_nonneg_right le eu.le
    linarith only [cost,up]

/-- Above twice the band ceiling, an original reciprocal can be rounded
up. The division by a zero tick is avoided by the branch condition. -/
def roundUp (U R z : ℕ) :=
  if 4*R < z ∧ 0 < z/2 then
    let p := (U - z%2) / (z/2)
    2 * (U / p)
  else z

theorem round_sound {R : ℕ} (h : Above U z x)
    (orig : Original x ∨ x*U ≤ 2*(R:ℚ)) : Above U (roundUp U R z) x := by
  unfold roundUp
  split
  · rename_i hz
    have org : Original x := orig.resolve_right (by
      intro hi
      have cc := h.cut (m:=2*R) (by push_cast; exact hi)
      omega)
    obtain ⟨p,hp,rfl⟩ := org
    let q := (U-z%2)/(z/2)
    have pq : p ≤ q := by
      apply (Nat.le_div_iff_mul_le hz.2).mpr
      have pr : (0:ℚ) < p := by exact_mod_cast hp
      have le : (p:ℚ)*(z/2:ℕ) ≤ (U:ℚ) := by
        have u := h.1
        rw [rate,div_mul_eq_mul_div,one_mul,le_div_iff₀ pr] at u
        rwa [mul_comm]
      have le' : p*(z/2) ≤ U := by exact_mod_cast le
      by_cases eq : z%2 = 1
      · have u := h.2 eq
        rw [rate,div_mul_eq_mul_div,one_mul,lt_div_iff₀ pr] at u
        have lt : z/2*p < U := by exact_mod_cast u
        rw [Nat.mul_comm]
        omega
      · omega
    change Above U (2*(U/q)) (rate p)
    rw [above_even,rate,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by exact_mod_cast hp)]
    exact_mod_cast (Nat.mul_le_mul_left (U/q) pq).trans (Nat.div_mul_le_self U q)
  · exact h

def ticks (lo : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => ticks lo j + lo j / 2

def openTick (lo : ℕ → ℕ) : ℕ → Bool
  | 0 => false
  | j+1 => openTick lo j || decide (lo j % 2 = 1)

def heavy (U : ℕ) (lo : ℕ → ℕ) (n : ℕ) : Bool :=
  decide (211*U < 252*ticks lo n) ||
    (decide (211*U = 252*ticks lo n) && openTick lo n)

def price (d : Jobs) : ℕ → ℚ
  | 0 => 0
  | j+1 => price d j + demand d j

theorem price_all (d : Jobs) : price d d.length = d.sum := by
  induction d using List.reverseRecOn with
  | nil => simp [price]
  | append_singleton d x ih =>
    have aux (j : ℕ) (hj : j ≤ d.length) : price (d++[x]) j = price d j := by
      induction j with
      | zero => rfl
      | succ j ih' => rw [price,price,ih' (by omega),demand_append _ (by omega)]
    rw [List.length_append,List.length_singleton,price,aux _ le_rfl,demand_last,ih]
    simp

theorem price_potential (d : Jobs) : price d (d.length-1) = potential d := by
  induction d using List.reverseRecOn with
  | nil => simp [price,potential]
  | append_singleton d x _ =>
    have aux (j : ℕ) (hj : j ≤ d.length) : price (d++[x]) j = price d j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [price,price,ih (by omega),demand_append _ (by omega)]
    rw [potential,List.dropLast_concat,List.length_append,List.length_singleton,
        Nat.add_sub_cancel,aux _ le_rfl,price_all]

def Lower (U : ℕ) (lo : ℕ → ℕ) (d : Jobs) (n : ℕ) :=
  ∀ i < n, Above U (lo i) (demand d i)

theorem price_bound {lo : ℕ → ℕ} (h : Lower U lo d n) :
    (ticks lo n : ℚ) ≤ price d n * U ∧
      (openTick lo n = true → (ticks lo n : ℚ) < price d n * U) := by
  induction n with
  | zero => simp [ticks,price,openTick]
  | succ n ih =>
    have l := h n (by omega)
    obtain ⟨a,b⟩ := ih (fun i hi => h i (by omega))
    rw [ticks,price,add_mul,Nat.cast_add,openTick,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨add_le_add a l.1,?_⟩
    rintro (p|q)
    · exact add_lt_add_of_lt_of_le (b p) l.1
    · exact add_lt_add_of_le_of_lt a (l.2 q)

theorem light {lo : ℕ → ℕ} (cost : potential d ≤ H) (len : d.length-1 = n)
    (h : Lower U lo d n) : heavy U lo n = false := by
  obtain ⟨u,v⟩ := price_bound h
  have bound : price d n * U ≤ H*U := by
    rw [←len,price_potential]
    exact mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg _)
  unfold H at bound
  have l : 252*ticks lo n ≤ 211*U := by
    exact_mod_cast (by linarith : 252*(ticks lo n:ℚ) ≤ 211*(U:ℚ))
  have s : openTick lo n = true → 252*ticks lo n < 211*U := by
    intro ho
    have := v ho
    exact_mod_cast (by linarith : 252*(ticks lo n:ℚ) < 211*(U:ℚ))
  cases e : openTick lo n with
  | false => simp [heavy,e,not_lt.mpr l]
  | true =>
    have ne : 211*U ≠ 252*ticks lo n := (s e).ne'
    simp [heavy,e,not_lt.mpr l,ne]

end Packing.Rational
