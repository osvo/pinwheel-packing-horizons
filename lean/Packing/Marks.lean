import Packing.Basic

/-!
There are a-1 new tasks of period a. Tail labels are 0,...,c.length-1.
The other slots can be filled cyclically as soon as the tail slots are
spaced a days apart. A mark at time u+1 denotes day u in a Good word.
-/
namespace Packing.Compression

def sat (a : ℕ) (c : Team) : Team := c ++ List.replicate (a-1) a
def quotient (a : ℕ) (c : Team) : Team := c.map (· / a)

def Sparse (a : ℕ) (c : Team) (n : ℕ) (f : ℕ → ℕ) : Prop :=
  Good c n f ∧ ∀ x y, x < y → y < n → f x < c.length → f y < c.length → x+a ≤ y

variable {a n i j k u s e r : ℕ} {c : Team} {f : ℕ → ℕ}

@[simp] theorem length_sat (a : ℕ) (c : Team) :
    (sat a c).length = c.length + (a-1) := by simp [sat]

@[simp] theorem length_quotient (a : ℕ) (c : Team) :
    (quotient a c).length = c.length := by simp [quotient]

theorem per_quotient (a : ℕ) (hi : i < c.length) :
    per (quotient a c) i = per c i / a := per_map _ hi

theorem per_tail (a : ℕ) (hi : i < c.length) : per (sat a c) i = per c i :=
  per_append _ hi

theorem per_new (hi : c.length ≤ i) (hi' : i < (sat a c).length) :
    per (sat a c) i = a := by
  rw [length_sat] at hi'
  unfold sat
  rw [per_right _ hi,per_get (by simp; omega),List.getElem_replicate]

theorem tail_good (h : Good (sat a c) n f) : Good c n f := by
  intro i hi s hs
  have z := h i (by simp; omega) s
  rw [per_tail a hi] at z
  exact z hs

theorem short_iff (hn : n < a) : Pack (sat a c) n ↔ Pack c n := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,tail_good h⟩
  · rintro ⟨f,h⟩
    refine ⟨f,fun i hi s hs => ?_⟩
    by_cases low : i < c.length
    · rw [per_tail _ low] at hs ⊢
      exact h i low s hs
    rw [per_new (by omega) hi] at hs
    omega

open Finset in
theorem sparse_of_good (ha : 2 ≤ a) (hn : a ≤ n) (h : Good (sat a c) n f) :
    Sparse a c n f := by
  refine ⟨tail_good h,?_⟩
  intro x y xy yn fx fy
  by_contra! bad
  let s := min x (n-a)
  have sx : s ≤ x := min_le_left _ _
  have sn : s+a ≤ n := by dsimp [s]; omega
  have sy : y < s+a := by dsimp [s]; omega
  let small := ((range a).erase (x-s)).erase (y-s)
  have hx : x-s ∈ range a := mem_range.mpr (by omega)
  have hy : y-s ∈ (range a).erase (x-s) :=
    mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
  have bound : small.card = a-1-1 := by
    unfold small
    rw [card_erase_of_mem hy,card_erase_of_mem hx,card_range]
  have incl : range (a-1) ⊆ small.image (fun v => f (s+v) - c.length) := by
    intro j hj
    have lo := mem_range.mp hj
    have hi : c.length+j < (sat a c).length := by rw [length_sat]; omega
    have hit := h (c.length+j) hi s
    rw [per_new (by omega) hi] at hit
    obtain ⟨t,l,r,eq⟩ := hit sn
    have tx : t ≠ x := by rintro rfl; omega
    have ty : t ≠ y := by rintro rfl; omega
    refine mem_image.mpr ⟨t-s,?_,?_⟩
    · exact mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩⟩
    · rw [Nat.add_sub_of_le l,eq]; omega
  have contra := (card_le_card incl).trans card_image_le
  rw [card_range,bound] at contra
  omega

/-- Number of selected days in the half-open interval [0,t). -/
def count (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => count P t + if P t then 1 else 0

variable {P : ℕ → Bool}

theorem count_mono (P : ℕ → Bool) (h : s ≤ e) : count P s ≤ count P e := by
  induction e, h using Nat.le_induction with
  | base => exact le_rfl
  | succ e he ih => rw [count]; omega

theorem count_strict (h : s < e) (hs : P s = true) : count P s < count P e := by
  have z := count_mono P (show s+1 ≤ e by omega)
  rw [count,if_pos hs] at z
  omega

theorem count_hit (l : count P s ≤ r) (u : r < count P e) :
    ∃ t, s ≤ t ∧ t < e ∧ P t = true ∧ count P t = r := by
  induction e with
  | zero => simp [count] at u
  | succ e ih =>
    by_cases hr : r < count P e
    · obtain ⟨t,h1,h2,h3,h4⟩ := ih hr
      exact ⟨t,h1,by omega,h3,h4⟩
    have se : s ≤ e := by
      by_contra! he
      have := count_mono P (show e+1 ≤ s by omega)
      omega
    rw [count] at u
    split at u
    · exact ⟨e,se,by omega,by assumption,by omega⟩
    · omega

theorem count_full (se : s ≤ e) (h : ∀ t, s ≤ t → t < e → P t = true) :
    count P e + s = count P s + e := by
  induction e, se using Nat.le_induction with
  | base => rfl
  | succ e he ih =>
    have z := ih (fun t l r => h t l (by omega))
    rw [count,if_pos (h e he (by omega))]
    omega

def free (c : Team) (f : ℕ → ℕ) (x : ℕ) : Bool := decide (c.length ≤ f x)

theorem free_bound (h : Sparse a c n f) (se : s ≤ e) (en : e ≤ n) (win : e ≤ s+a) :
    count (free c f) s + e ≤ count (free c f) e + s + 1 := by
  induction e, se using Nat.le_induction with
  | base => omega
  | succ e he ih =>
    have z := ih (by omega) (by omega)
    rw [count]
    split
    · omega
    · rename_i busy
      simp [free] at busy
      have allfree : ∀ t, s ≤ t → t < e → free c f t = true := by
        intro t lt rt
        simp only [free,decide_eq_true_eq]
        by_contra! b
        have := h.2 t e rt (by omega) b busy
        omega
      have := count_full he allfree
      omega

theorem residue (start : ℕ) (hj : j < k) :
    ∃ r, start ≤ r ∧ r < start+k ∧ r % k = j := by
  have m := Nat.mod_add_div start k
  have l := Nat.mod_lt start (show 0 < k by omega)
  by_cases h : start % k ≤ j
  · exact ⟨k*(start/k)+j,by omega,by omega,by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hj]⟩
  · refine ⟨k*(start/k+1)+j,?_,?_,by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hj]⟩ <;>
      rw [Nat.mul_add,Nat.mul_one] <;> omega

def complete (a : ℕ) (c : Team) (f : ℕ → ℕ) (t : ℕ) :=
  if free c f t then c.length + count (free c f) t % (a-1) else f t

theorem Sparse.pack (h : Sparse a c n f) : Pack (sat a c) n := by
  refine ⟨complete a c f,fun i hi s hs => ?_⟩
  by_cases low : i < c.length
  · rw [per_tail _ low] at hs ⊢
    obtain ⟨u,l,r,eq⟩ := h.1 i low s hs
    refine ⟨u,l,r,?_⟩
    have b : ¬free c f u = true := by simp [free,eq,low]
    rw [complete,if_neg b,eq]
  · rw [per_new (by omega) hi] at hs ⊢
    rw [length_sat] at hi
    obtain ⟨r,lr,hr,rem⟩ := residue (count (free c f) s) (show i-c.length < a-1 by omega)
    have z := free_bound h (Nat.le_add_right s a) hs le_rfl
    obtain ⟨u,l,r',fr,eq⟩ := count_hit lr (show r < count (free c f) (s+a) by omega)
    exact ⟨u,l,r',by rw [complete,if_pos fr,eq,rem]; omega⟩

theorem long_iff (ha : 2 ≤ a) (hn : a ≤ n) :
    Pack (sat a c) n ↔ ∃ f, Sparse a c n f := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,sparse_of_good ha hn h⟩
  · rintro ⟨f,h⟩
    exact h.pack

end Packing.Compression
