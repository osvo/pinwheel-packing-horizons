import Packing.Cover

/-!
The three rigid prefixes and nine finite rows. At a leaf of the partition
proof an upper bound equal to zero means no upper bound. A row constrains
only the last coordinate by an inequality, with the prefix exact.
-/
namespace Packing

def roots : List Team := [[2,3],[3,4,4],[3,4,7,9]]
def ends : List Team :=
  [[3,4,5,7],[3,4,7,10,15],[3,5,6,8,11],[3,5,7,7,8],[3,7,8,8,9,10],
    [4,5,5,6,9],[4,5,7,8,9,11],[5,5,6,7,8,9],[5,6,6,7,7,7]]

def Rigid (a : Team) : Prop := ∃ b ∈ roots, ∃ t : Team, t ≠ [] ∧ a = b ++ t
def Extra (a : Team) : Prop :=
  ∃ b ∈ ends, ∃ z, z ≤ per b (b.length-1) ∧ a = b.dropLast ++ [z]
def Listed (a : Team) : Prop := Rigid a ∨ Extra a

namespace Small
open Rational

variable {a b : Team} {i j k m : ℕ} {lo hi : ℕ → ℕ}

def scale : ℕ := 718766754945489455304472257065075294400

def weight (hi : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => weight hi k + scale / hi k

def Upper (a : Team) (hi : ℕ → ℕ) : Prop :=
  ∀ i < a.length, hi i ≠ 0 → per a i ≤ hi i
def Base (a : Team) (lo : ℕ → ℕ) : Prop :=
  ∀ i < a.length, lo i ≤ per a i

theorem weight_le (pos : Positive a) (h : Upper a hi) :
    (weight hi a.length:ℚ) ≤ D a * scale := by
  induction a using List.reverseRecOn with
  | nil => simp [weight]
  | append_singleton a p ih =>
    have pp := snoc_positive pos
    have pre : Upper a hi := by
      intro j hj ne
      simpa only [per_append _ hj] using h j (by simp; omega) ne
    have top := h a.length (by simp)
    rw [per_last] at top
    have last : ((scale/hi a.length:ℕ):ℚ) ≤ rate p * scale := by
      by_cases zero : hi a.length = 0
      · rw [zero,Nat.div_zero,Nat.cast_zero]
        exact mul_nonneg (rate_nonneg p) (Nat.cast_nonneg _)
      have hp := top zero
      have hq : 0 < hi a.length := by omega
      calc
        _ ≤ rate (hi a.length)*scale := by
          rw [rate,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by exact_mod_cast hq)]
          exact_mod_cast Nat.div_mul_le_self scale (hi a.length)
        _ ≤ _ := mul_le_mul_of_nonneg_right (rate_anti pp.2 hp) (Nat.cast_nonneg _)
    rw [List.length_append,List.length_singleton,weight,Nat.cast_add,D_append,D_single,add_mul]
    exact add_le_add (ih pp.1 pre) last

theorem per_dropLast (hi : i < a.dropLast.length) : per a.dropLast i = per a i := by
  rw [per_get hi,List.getElem_dropLast,per_get]

theorem low_weight (pos : Positive a) (h : Upper a hi) (mass : P a ≤ H) :
    252*weight hi (a.length-1) ≤ 211*scale := by
  have s : Positive a.dropLast := fun p hp => pos p (List.mem_of_mem_dropLast hp)
  have u : Upper a.dropLast hi := by
    intro j hj ne
    rw [per_dropLast hj]
    rw [List.length_dropLast] at hj
    exact h _ (by omega) ne
  have le := weight_le s u
  rw [List.length_dropLast] at le
  have z := le.trans (mul_le_mul_of_nonneg_right mass (Nat.cast_nonneg (α:=ℚ) scale))
  unfold H at z
  exact_mod_cast (by linarith : 252*(weight hi (a.length-1) : ℚ) ≤ 211*(scale:ℚ))

def same (lo hi : ℕ → ℕ) (b : Team) :=
  FiniteCheck.all (fun i => decide (hi i ≠ 0 ∧ lo i = per b i ∧ hi i = per b i)) b.length

theorem match_prefix (base : Base a lo) (upper : Upper a hi) (le : b.length ≤ a.length)
    (eq : same lo hi b = true) : a.take b.length = b := by
  apply List.ext_getElem (by simp [le])
  intro i ha hb
  have z : hi i ≠ 0 ∧ lo i = per b i ∧ hi i = per b i :=
    of_decide_eq_true (FiniteCheck.all_spec eq i hb)
  have ia := hb.trans_le le
  rw [List.getElem_take,←per_get ia,←per_get hb]
  have u := upper _ ia z.1
  have l := base _ ia
  omega

theorem rigid_of_same (base : Base a lo) (upper : Upper a hi)
    (hb : b ∈ roots) (lt : b.length < a.length) (eq : same lo hi b = true) :
    Rigid a := by
  refine ⟨b,hb,a.drop b.length,?_,?_⟩
  · intro z
    have l := List.length_drop (l:=a) (i:=b.length)
    rw [z,List.length_nil] at l
    omega
  · have z := List.take_append_drop b.length a
    rwa [match_prefix base upper lt.le eq,eq_comm] at z

theorem extra_of_same (base : Base a lo) (upper : Upper a hi)
    (hb : b ∈ ends) (len : b.length = a.length) (pos : 0 < a.length)
    (eq : same lo hi b.dropLast = true)
    (ne : hi (a.length-1) ≠ 0) (top : hi (a.length-1) ≤ per b (a.length-1)) :
    Extra a := by
  have bound := (upper _ (by omega : a.length-1 < a.length) ne).trans top
  refine ⟨b,hb,per a (a.length-1),by rw [len]; exact bound,?_⟩
  have matched := match_prefix base upper (b:=b.dropLast)
    (by rw [List.length_dropLast]; omega) eq
  rw [List.length_dropLast,len] at matched
  have ne' : a ≠ [] := by rintro rfl; simp at pos
  rw [←matched,←List.dropLast_eq_take,per_get (by omega),←List.getLast_eq_getElem ne',
    List.dropLast_append_getLast]

def goodWord (c : Calendar) (lo : ℕ → ℕ) (k : ℕ) : Bool :=
  FiniteCheck.all (fun i => decide (c.num i = 1 ∧ c.flag i = 0 ∧ c.den i ≤ lo i)) k

theorem goodWord_sound (pos : Positive a) (base : Base a lo) (w : Witness a.length)
    (ok : goodWord w.cal lo a.length = true) : Forever a := by
  refine Sched.forever pos (Calendar.sched (c:=w.cal) (by simpa using w.checked) ?_)
  intro i hi
  rw [List.length_map] at hi
  rw [demand_rate hi]
  obtain ⟨u,z,l⟩ : w.cal.num i = 1 ∧ w.cal.flag i = 0 ∧ w.cal.den i ≤ lo i :=
    of_decide_eq_true (FiniteCheck.all_spec ok i hi)
  have high := l.trans (base _ hi)
  have pp := pos _ (per_mem hi)
  refine ⟨?_,fun ne => (ne z).elim⟩
  rw [u,rate,div_mul_eq_mul_div,one_mul,Nat.cast_one,div_le_iff₀
      (by exact_mod_cast pp : (0:ℚ)<per a i),one_mul]
  exact_mod_cast high

def descend (hi : ℕ → ℕ) (i m j : ℕ) : ℕ :=
  if j ≤ i then if hi j = 0 then m else min (hi j) m else hi j

def ascend (lo : ℕ → ℕ) (i m j : ℕ) : ℕ :=
  if i ≤ j then max (lo j) (m+1) else lo j

inductive Tree (k : ℕ) where
  | mass
  | root (b : Team)
  | row (b : Team)
  | word (w : Witness k)
  | cut (i m : ℕ) (left right : Tree k)

def verify {k : ℕ} (lo hi : ℕ → ℕ) : Tree k → Bool
  | .mass => decide (211*scale < 252*weight hi (k-1))
  | .root b => decide (b ∈ roots ∧ b.length < k) && same lo hi b
  | .row b => decide (b ∈ ends ∧ b.length = k ∧ 0 < k ∧
      hi (k-1) ≠ 0 ∧ hi (k-1) ≤ per b (k-1)) && same lo hi b.dropLast
  | .word w => goodWord w.cal lo k
  | .cut i m left right => decide (i < k) && verify lo (descend hi i m) left &&
      verify (ascend lo i m) hi right

theorem sound (pos : Positive a) (ord : Sorted a) (mass : P a ≤ H)
    (base : Base a lo) (upper : Upper a hi) (tree : Tree a.length)
    (ok : verify lo hi tree = true) : Listed a ∨ Forever a := by
  induction tree generalizing lo hi with
  | mass =>
    exact (not_lt_of_ge (low_weight pos upper mass) (of_decide_eq_true ok)).elim
  | root b =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact Or.inl (Or.inl (rigid_of_same base upper ok.1.1 ok.1.2 ok.2))
  | row b =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hb,len,p,ne,top⟩,eq⟩ := ok
    exact Or.inl (Or.inr (extra_of_same base upper hb len p eq ne top))
  | word w => exact Or.inr (goodWord_sound pos base w ok)
  | cut i m l r il ir =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    have ia := ok.1.1
    by_cases le : per a i ≤ m
    · refine il base ?_ ok.1.2
      intro j hj ne
      unfold descend
      split
      · have jm := (sorted_le ord (by assumption) ia).trans le
        split
        · exact jm
        · exact le_min (upper _ hj (by assumption)) jm
      · apply upper _ hj
        simpa [descend,show ¬ j ≤ i by assumption] using ne
    · refine ir ?_ upper ok.2
      intro j hj
      unfold ascend
      split
      · have := sorted_le ord (by assumption : i ≤ j) hj
        exact max_le (base _ hj) (by omega)
      · exact base j hj

def Verified (k : ℕ) : Prop := ∃ t : Tree k, verify (fun _ => 2) (fun _ => 0) t = true

end Small
end Packing
