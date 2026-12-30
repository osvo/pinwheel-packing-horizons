import Packing.Layout

/-!
Integer offsets above the earliest possible positions. Consecutive
occurrences give upper bounds on offset differences. For an admissible
word every capacity is nonnegative, so the zero vector is feasible.
-/
namespace Packing.Compression

variable {a n i j k l r : ℕ} {c : Team} {w t x d : Seq}

def step (a k j : ℕ) := if j = 0 ∨ k ≤ j then 1 else a
def base (a k : ℕ) : Seq
  | 0 => 0
  | j+1 => base a k j + step a k j

theorem base_inner (a : ℕ) (lo : 1 ≤ j) (hi : j ≤ k) :
    base a k j = 1 + a*(j-1) := by
  induction j, lo using Nat.le_induction with
  | base => simp [base,step]
  | succ j pos ih =>
    rw [base,ih (by omega),step,if_neg (by omega : ¬(j = 0 ∨ k ≤ j))]
    rw [show j+1-1 = (j-1)+1 by omega,Nat.mul_add,Nat.mul_one]
    omega

theorem base_last (a k : ℕ) :
    base a k (k+1) = if k = 0 then 1 else 2 + a*(k-1) := by
  rw [base,step,if_pos (Or.inr le_rfl)]
  split
  · subst k; rfl
  · rw [base_inner _ (by omega) le_rfl]; omega

theorem base_lt (ha : 2 ≤ a) (k : ℕ) (lt : i < j) : base a k i < base a k j := by
  have up : ∀ i, base a k i < base a k (i+1) := by
    intro i
    rw [base,step]
    split <;> omega
  exact strictMono_nat_of_lt_succ up lt

theorem base_le (a k : ℕ) (le : i ≤ j) : base a k i ≤ base a k j := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [base]; omega

theorem base_positive (a k : ℕ) : 1 ≤ base a k (k+1) := by
  rw [base_last]
  split <;> omega

def width (a k l r : ℕ) := base a k r - base a k l
def cap (a : ℕ) (c : Team) (k i l r : ℕ) := per c i - width a k l r
def extent (a k : ℕ) (x : Seq) := base a k (k+1) - 1 + x (k+1)

def Valid (a : ℕ) (c : Team) (k : ℕ) (w : Seq) : Prop :=
  Letters c k w ∧ ∀ i < c.length, ∀ l r, Arc k w i l r → width a k l r ≤ per c i

structure Feasible (a : ℕ) (c : Team) (k : ℕ) (w x : Seq) : Prop where
  zero : x 0 = 0
  mono : ∀ i j, i ≤ j → j ≤ k+1 → x i ≤ x j
  fits : ∀ i < c.length, ∀ l r, Arc k w i l r → x r ≤ x l + cap a c k i l r

theorem Layout.increment (h : Layout a c n k w t) (ij : i ≤ j) (jk : j ≤ k+1) :
    t i + base a k j ≤ t j + base a k i := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j ij ih =>
    have u := ih (by omega)
    have inc := h.inc j (j+1) (by omega) jk
    rw [base,step]
    split
    · omega
    · have := h.apart j (j+1) (by omega) (by omega) (by omega)
      omega

theorem Layout.lower (h : Layout a c n k w t) (jk : j ≤ k+1) : base a k j ≤ t j := by
  simpa [h.zero,base] using h.increment (Nat.zero_le j) jk

theorem Layout.valid (h : Layout a c n k w t) : Valid a c k w := by
  refine ⟨h.labels,?_⟩
  intro i hi l r ar
  have x1 := h.increment ar.1.le ar.2.1
  have x2 := h.gap i hi l r ar
  unfold width
  omega

def offsets (a k : ℕ) (t : Seq) : Seq := fun j => t j - base a k j

theorem Layout.feasible (h : Layout a c n k w t) :
    Feasible a c k w (offsets a k t) := by
  refine ⟨by simp [offsets,h.zero],?_,?_⟩
  · intro i j ij jk
    have z := h.increment ij jk
    dsimp only [offsets]
    omega
  · intro i hi l r ar
    have t1 := h.gap i hi l r ar
    have t2 := h.lower ar.2.1
    have t3 := h.lower (show l ≤ k+1 from ar.1.le.trans ar.2.1)
    have t4 := base_le a k ar.1.le
    dsimp only [offsets,cap,width]
    omega

theorem Layout.extent_eq (h : Layout a c n k w t) : extent a k (offsets a k t) = n := by
  have t1 := h.lower le_rfl
  have t2 := base_positive a k
  dsimp [extent,offsets]
  rw [h.last] at t1 ⊢
  omega

theorem Feasible.layout (ha : 2 ≤ a) (v : Valid a c k w) (f : Feasible a c k w x) :
    Layout a c (extent a k x) k w (fun j => base a k j + x j) := by
  refine ⟨by simp [f.zero,base],?_,?_,?_,v.1,?_⟩
  · have z := base_positive a k
    dsimp only [extent]
    omega
  · intro i j ij jk
    have u := f.mono _ _ ij.le jk
    have u' := base_lt ha k ij
    omega
  · intro i j low ij jk
    have b : base a k (i+1) = base a k i + a := by
      rw [base,step,if_neg (by omega : ¬ (i = 0 ∨ k ≤ i))]
    have z : base a k (i+1) ≤ base a k j := by
      rcases (show i+1 ≤ j by omega).eq_or_lt with rfl|lt
      · exact le_rfl
      · exact (base_lt ha k lt).le
    have u := f.mono _ _ ij.le (by omega)
    omega
  · intro i hi l r ar
    have u := f.fits i hi l r ar
    have u' := v.2 i hi l r ar
    dsimp only [cap,width] at u u' ⊢
    omega

theorem Valid.nonempty (v : Valid a c k w) (ha : 2 ≤ a) :
    ∃ n t, Layout a c n k w t := by
  have z : Feasible a c k w (fun _ => 0) :=
    ⟨rfl,fun _ _ _ _ => le_rfl,fun _ _ _ _ _ => Nat.zero_le _⟩
  exact ⟨_,_,z.layout ha v⟩

end Packing.Compression
