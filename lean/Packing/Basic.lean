import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
A complete-block packing on n days. Days and labels are zero-based.
A value outside the task list is an idle day. Equal periods still have
different labels. A zero period is used only for the auxiliary quotient.
-/
namespace Packing

abbrev Team := List ℕ
def per (a : Team) (i : ℕ) := (a[i]?).getD 0
def Positive (a : Team) : Prop := ∀ p ∈ a, 0 < p
def Sorted (a : Team) : Prop := a.Pairwise (· ≤ ·)
def Bounded (a : Team) (m : ℕ) : Prop := ∀ p ∈ a, p ≤ m

def Good (a : Team) (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i < a.length, ∀ s : ℕ, s + per a i ≤ n →
    ∃ u : ℕ, s ≤ u ∧ u < s + per a i ∧ f u = i

def Pack (a : Team) (n : ℕ) : Prop := ∃ f, Good a n f
def Forever (a : Team) : Prop := ∀ n, Pack a n

def rate (p : ℕ) : ℚ := 1 / (p : ℚ)
def D (a : Team) : ℚ := (a.map rate).sum

variable {a b c : Team} {i j p q n m : ℕ}

theorem per_get (h : i < a.length) : per a i = a[i] := by
  simp [per,List.getElem?_eq_getElem h]

theorem per_mem (h : i < a.length) : per a i ∈ a := by
  rw [per_get h]
  exact List.getElem_mem h

@[simp] theorem per_cons0 (a : Team) (p : ℕ) : per (p :: a) 0 = p := rfl
@[simp] theorem per_consS (a : Team) (p i : ℕ) : per (p :: a) (i+1) = per a i := rfl
@[simp] theorem per_append (b : Team) (h : i < a.length) : per (a ++ b) i = per a i := by
  rw [per_get (by simp; omega : i < (a ++ b).length),List.getElem_append_left h,per_get h]

theorem per_right (b : Team) (h : a.length ≤ i) : per (a ++ b) i = per b (i-a.length) := by
  simp [per,List.getElem?_append_right h]

@[simp] theorem per_last (a : Team) (p : ℕ) : per (a ++ [p]) a.length = p := by
  rw [per_right _ le_rfl,Nat.sub_self,per_cons0]

theorem per_map (f : ℕ → ℕ) (h : i < a.length) : per (a.map f) i = f (per a i) := by
  rw [per_get (by simpa : i < (a.map f).length),List.getElem_map,per_get h]

theorem sorted_le (s : Sorted a) (ij : i ≤ j) (hj : j < a.length) :
    per a i ≤ per a j := by
  rcases Nat.eq_or_lt_of_le ij with rfl|lt
  · exact le_rfl
  have hi : i < a.length := by omega
  rw [per_get hi,per_get hj]
  exact List.pairwise_iff_getElem.mp s i j hi hj lt

theorem rate_pos (hp : 0 < p) : 0 < rate p := by unfold rate; positivity
theorem rate_nonneg (p : ℕ) : 0 ≤ rate p := by unfold rate; positivity
theorem rate_anti (hp : 0 < p) (le : p ≤ q) : rate q ≤ rate p := by
  exact one_div_le_one_div_of_le (by exact_mod_cast hp) (by exact_mod_cast le)

@[simp] theorem D_nil : D [] = 0 := rfl
@[simp] theorem D_cons (p : ℕ) (a : Team) : D (p::a) = rate p + D a := by
  simp [D]
@[simp] theorem D_append (a b : Team) : D (a ++ b) = D a + D b := by
  simp [D]
@[simp] theorem D_single (p : ℕ) : D [p] = rate p := by simp
theorem D_nonneg (a : Team) : 0 ≤ D a := by
  induction a with
  | nil => simp
  | cons p a ih => rw [D_cons]; exact add_nonneg (rate_nonneg p) ih

theorem D_mem (h : p ∈ a) : rate p ≤ D a := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem h
  rw [D_append,D_cons]
  linarith [D_nonneg l,D_nonneg r]

theorem D_perm (h : a.Perm b) : D a = D b := (h.map rate).sum_eq

theorem snoc_sorted (o : Sorted (a ++ [p])) : Sorted a ∧ Bounded a p := by
  obtain ⟨l,_,r⟩ := List.pairwise_append.mp o
  exact ⟨l,fun q h => r q h _ (by simp)⟩

theorem snoc_positive (h : Positive (a ++ [p])) : Positive a ∧ 0 < p :=
  ⟨fun x hx => h x (by simp [hx]),h p (by simp)⟩

theorem pack_nil (n : ℕ) : Pack [] n := ⟨fun _ => 0,by simp [Good]⟩
theorem Pack.mono (h : Pack a n) (le : m ≤ n) : Pack a m := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun i hi s hs => hf i hi s (le_trans hs le)⟩

theorem Pack.relax (h : Pack a n) (len : b.length ≤ a.length)
    (le : ∀ i < b.length, per a i ≤ per b i) : Pack b n := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,fun i hi s hs => ?_⟩
  have t := le i hi
  obtain ⟨u,hu,lt,eq⟩ := hf i (by omega) s (by omega)
  exact ⟨u,hu,by omega,eq⟩

theorem Pack.inactive (h : Pack a n) (lt : n < p) : Pack (a ++ [p]) n := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,fun i hi s hs => ?_⟩
  simp only [List.length_append,List.length_cons,List.length_nil] at hi
  by_cases low : i < a.length
  · rw [per_append _ low] at hs ⊢
    exact hf i low s hs
  · have eq : i = a.length := by omega
    rw [eq,per_last] at hs
    omega

/-- A permutation supplies a relabeling that hits every new label. -/
theorem relabel (h : a.Perm b) :
    ∃ r : ℕ → ℕ, ∀ j < b.length, ∃ i < a.length, r i = j ∧ per a i = per b j := by
  induction h with
  | nil => exact ⟨id, by simp⟩
  | @cons p a b _ ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨fun i => if i = 0 then 0 else r (i-1)+1,fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨0,by simp,by simp⟩
    | succ j =>
      obtain ⟨i,hi,rfl,e⟩ := hr j (by simpa using hj)
      exact ⟨i+1,by simpa,by simp [e]⟩
  | swap x y t =>
    refine ⟨fun i => if i = 0 then 1 else if i = 1 then 0 else i,fun j hj => ?_⟩
    match j with
    | 0 => exact ⟨1,by simp,by simp⟩
    | 1 => exact ⟨0,by simp,by simp⟩
    | j+2 => exact ⟨j+2,by simpa using hj,by simp⟩
  | trans _ _ ih ij =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := ij
    refine ⟨s ∘ r,fun k hk => ?_⟩
    obtain ⟨j,hj,rfl,e⟩ := hs k hk
    obtain ⟨i,hi,rfl,d⟩ := hr j hj
    exact ⟨i,hi,rfl,d.trans e⟩

theorem Pack.perm (ha : Pack a n) (h : a.Perm b) : Pack b n := by
  obtain ⟨f,hf⟩ := ha
  obtain ⟨r,hr⟩ := relabel h
  refine ⟨r ∘ f,fun j hj s hs => ?_⟩
  obtain ⟨i,hi,rfl,e⟩ := hr j hj
  obtain ⟨u,hu,lt,eq⟩ := hf i hi s (by omega)
  exact ⟨u,hu,by omega,by simp [eq]⟩

def sort (a : Team) : Team := a.mergeSort (fun p q => decide (p ≤ q))

theorem sort_perm (a : Team) : (sort a).Perm a := List.mergeSort_perm _ _
theorem sorted_sort (a : Team) : Sorted (sort a) := by
  unfold sort Sorted
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun p q : ℕ => decide (p ≤ q))
    (by simp; omega) (by simp; omega) a

end Packing

