import Packing.Survival
import Packing.Seven

/-!
Minimum failure density at a prescribed finite lifetime. The plateau of
the window threshold between days six and seven requires a distinct row.
-/
namespace Packing

variable {a b : Team} {L : ℕ}

def gamma (L : ℕ) : ℚ := if L = 6 then 16/15 else beta (L+1)

def atLife (L : ℕ) : List Team :=
  if L = 6 then [[3,3,5,5]] else if L = 4 then [[3,3,4,4]] else (row (L+1)).cases

def ExactWinner (L : ℕ) (a : Team) : Prop := ∃ b ∈ atLife L, a.Perm b

theorem Lifetime.perm (life : Lifetime a L) (p : a.Perm b) : Lifetime b L :=
  ⟨life.1.perm p,fun h => life.2 (h.perm p.symm)⟩

theorem life4 : Lifetime [3,3,4,4] 4 := by
  refine ⟨?_,Boundary.other_failures.2.2.2.2.2.2.2.1⟩
  exact ⟨_,Ages.run_good (a:=[3,3,4,4]) (e:=per [3,3,4,4]) (w:=[2,0,1,3])
    (by decide +kernel) (by simp [Positive])⟩

theorem life6 : Lifetime [3,3,5,5] 6 := by
  refine ⟨?_,Ages.failure (by decide +kernel)⟩
  exact ⟨_,Ages.run_good (a:=[3,3,5,5]) (e:=per [3,3,5,5]) (w:=[0,2,1,0,3,1])
    (by decide +kernel) (by simp [Positive])⟩

open FiniteCheck in
theorem six_sorted (pos : Positive a) (ord : Sorted a) (life : Lifetime a 6)
    (mass : D a ≤ 16/15) : a = [3,3,5,5] := by
  induction a using List.reverseRecOn with
  | nil => exact (life.2 (pack_nil _)).elim
  | append_singleton c m ih =>
    have ps := snoc_positive pos
    have os := snoc_sorted ord
    by_cases small : m ≤ 7
    · have top : Bounded (c++[m]) 7 := by
        intro i hi
        simp only [List.mem_append,List.mem_singleton] at hi
        exact hi.elim (fun h => (os.2 _ h).trans small) (fun e => e.symm ▸ small)
      have lim := len_D pos top
      have bound : ((c++[m]).length:ℚ) < 8 := by push_cast at lim; linarith
      have len : (c++[m]).length < 8 := by exact_mod_cast bound
      obtain ⟨t,ok⟩ := seven_verified _ (by simp) (by omega : (c++[m]).length ≤ 7)
      have x := check_sound (target:=seven) (n:=7) (by decide) pos ord life.2
        (by simpa [seven] using mass) (fun _ => 1) (fun _ => 7)
        (fun i hi => pos _ (per_mem hi)) (fun i hi => top _ (per_mem hi)) t ok
      simp only [seven,List.mem_cons,List.not_mem_nil,or_false] at x
      rcases x with e|e
      · rw [e] at life
        exact (Boundary.other_failures.2.2.2.2.2.2.2.2.1 life.1).elim
      · exact e
    · have short : Lifetime c 6 := by
        refine ⟨life.1.relax (by simp) ?_,fun h => life.2 (h.inactive (by omega))⟩
        intro i hi
        rw [per_append _ hi]
      rw [D_append,D_single] at mass
      have pp := rate_pos ps.2
      have eq := ih ps.1 os.1 short (by linarith)
      rw [eq,show D [3,3,5,5] = 16/15 by decide +kernel] at mass
      linarith

theorem jump (hl : 0 < L) (h4 : L ≠ 4) (h6 : L ≠ 6) : beta (L+1) < beta L := by
  by_cases sm : L < 7
  · interval_cases L <;> first | contradiction | decide +kernel
  rw [beta_eq (by omega),beta_eq (by omega)]
  exact add_lt_add_right (one_div_lt_one_div_of_lt
    (by exact_mod_cast (show 0 < L-2 by omega))
    (by exact_mod_cast (show L-2 < L+1-2 by omega))) _

theorem exact_sound (win : ExactWinner L a) :
    Positive a ∧ D a = gamma L ∧ Lifetime a L := by
  obtain ⟨b,h,p⟩ := win
  by_cases e6 : L = 6
  · subst L
    simp [atLife] at h
    subst b
    exact ⟨fun i hi => (show Positive [3,3,5,5] by simp [Positive]) i (p.mem_iff.mp hi),
      (D_perm p).trans (by decide +kernel),life6.perm p.symm⟩
  by_cases e4 : L = 4
  · subst L
    simp [atLife] at h
    subst b
    exact ⟨fun i hi => (show Positive [3,3,4,4] by simp [Positive]) i (p.mem_iff.mp hi),
      (D_perm p).trans (by decide +kernel),life4.perm p.symm⟩
  rw [atLife,if_neg e6,if_neg e4] at h
  obtain ⟨pos,cost,bad⟩ := winner_sound (Nat.succ_pos L) (a:=a) ⟨b,h,p⟩
  refine ⟨pos,by rwa [gamma,if_neg e6],?_,bad⟩
  by_cases hl : L = 0
  · subst L; exact pack_zero pos
  by_contra no
  exact (jump (by omega) e4 e6).not_ge ((failure_bound (by omega) pos no).trans_eq cost)

theorem exact_cases (pos : Positive a) :
    (Lifetime a L ∧ D a ≤ gamma L) ↔ ExactWinner L a := by
  constructor
  · rintro ⟨life,mass⟩
    by_cases e6 : L = 6
    · subst L
      rw [gamma,if_pos rfl] at mass
      have p := sort_perm a
      have ps : Positive (sort a) := fun i hi => pos i (p.mem_iff.mp hi)
      exact ⟨sort a,by rw [six_sorted ps (sorted_sort a) (life.perm p.symm)
        (by rwa [D_perm p])]; simp [atLife],p.symm⟩
    rw [gamma,if_neg e6] at mass
    obtain ⟨b,h,p⟩ := (window_cases (Nat.succ_pos L) pos).mp ⟨life.2,mass⟩
    by_cases e4 : L = 4
    · subst L
      simp only [row,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact (Boundary.other_failures.2.2.2.2.2.2.1 (life.1.perm p)).elim
      · exact ⟨_,by simp [atLife],p⟩
    · exact ⟨b,by rwa [atLife,if_neg e6,if_neg e4],p⟩
  · intro win
    have h := exact_sound win
    exact ⟨h.2.2,h.2.1.le⟩

theorem exact_threshold (L : ℕ) :
    IsLeast {d : ℚ | ∃ a, Positive a ∧ Lifetime a L ∧ D a = d} (gamma L) := by
  have ex : ∃ b, b ∈ atLife L := by
    unfold atLife
    split
    · exact ⟨_,List.mem_singleton_self _⟩
    split
    · exact ⟨_,List.mem_singleton_self _⟩
    exact row_exists (Nat.succ_pos L)
  obtain ⟨b,hb⟩ := ex
  obtain ⟨bp,cost,life⟩ := exact_sound (L:=L) (a:=b) ⟨b,hb,List.Perm.refl _⟩
  refine ⟨⟨b,bp,life,cost⟩,?_⟩
  rintro d ⟨a,pos,h,rfl⟩
  by_contra! lt
  exact lt.ne (exact_sound ((exact_cases pos).mp ⟨h,lt.le⟩)).2.1

#print axioms exact_threshold
#print axioms exact_cases
end Packing
