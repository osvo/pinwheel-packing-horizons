import Packing.Ages

/-!
Finite central obstructions. Only the middle day of a length 2b+1
test is required to be outside the prefix.
-/
namespace Packing.Rims
open Ages

variable {a t : Team} {b n p q u v z : ℕ} {f : ℕ → ℕ}

def forced (a : Team) (b : ℕ) : ℕ → State → Bool
  | 0, _ => true
  | m+1, r => (List.range (a.length+1)).any fun c =>
      (decide (m ≠ b ∨ c = a.length) && safe a (step r c)) && forced a b m (step r c)

def Central (a : Team) (b : ℕ) := forced a b (2*b+1) zero = false

theorem forced_of_good (g : Good a n f) (out : a.length ≤ f u)
    (left : b ≤ u) (right : u+b < n) : forced a b (2*b+1) zero = true := by
  have aux (m s : ℕ) (count : s+m = u+b+1)
      (r : State) (le : Le a r (age f s)) : forced a b m r = true := by
    induction m generalizing s r with
    | zero => rfl
    | succ m ih =>
      let c := min (f s) a.length
      have next : Le a (step r c) (age f (s+1)) := by
        intro i hi
        have d := le _ hi
        have eq : c = i ↔ f s = i := by unfold c; omega
        simp only [age,step,eq]
        split <;> omega
      rw [forced,List.any_eq_true]
      refine ⟨c,List.mem_range.mpr (by unfold c; omega),?_⟩
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨⟨?_,safe_iff.mpr (fun i hi => lt_of_le_of_lt (next _ hi)
        (safe_iff.mp (good_safe.mp g (s+1) (by omega)) i hi))⟩,
        ih _ (by omega) _ next⟩
      by_cases e : m = b
      · right
        have es : s = u := by omega
        unfold c
        rw [es,min_eq_right out]
      · exact .inl e
  exact aux _ (u-b) (by omega) zero (fun _ _ => Nat.zero_le _)

theorem edges (core : Central a b) (g : Good a n f) (out : a.length ≤ f u) :
    u < b ∨ n ≤ u+b := by
  by_contra! neg
  have h := forced_of_good g out neg.1 neg.2
  rw [show forced a b (2*b+1) zero = false from core] at h
  contradiction

theorem prefix_good (g : Good (a++t) n f) : Good a n f := by
  intro i hi s hs
  have h := g i (by simp; omega) s
  rw [per_append _ hi] at h
  exact h hs

theorem tail_hit (g : Good (a++t) n f) {i s : ℕ}
    (hi : i < t.length) (dur : s + per t i ≤ n) :
    ∃ v, s ≤ v ∧ v < s + per t i ∧ f v = a.length+i := by
  have h := g (a.length+i) (by simp [hi]) s
  rw [per_right _ (by omega),Nat.add_sub_cancel_left] at h
  exact h dur

theorem upper (core : Central a b) (good : Pack (a++p::t) n) : n < p+2*b := by
  obtain ⟨f,hf⟩ := good
  by_contra! bound
  obtain ⟨v,l,r,h⟩ := tail_hit hf (i:=0) (s:=b) (by simp) (by simp; omega)
  rw [per_cons0] at r
  have := edges core (prefix_good hf) (u:=v) (by omega)
  omega

set_option maxRecDepth 30000
set_option maxHeartbeats 64000000

theorem central23 : Central [2,3] 1 := by unfold Central; decide +kernel
theorem central344 : Central [3,4,4] 2 := by unfold Central; decide +kernel
theorem central3479 : Central [3,4,7,9] 5 := by unfold Central; decide +kernel

theorem rigid_fails (core : Central a b) (ne : t ≠ []) : ¬ Forever (a++t) := by
  obtain _|⟨p,t⟩ := t
  · contradiction
  intro good
  exact (Nat.lt_irrefl _ (upper core (good (p+2*b))))

#print axioms central3479
end Packing.Rims
