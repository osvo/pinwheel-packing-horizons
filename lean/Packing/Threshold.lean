import Packing.Data
import Packing.Boundary
import Packing.Sufficient

/-!
Every finite horizon and every equality case, including permutations and
inactive periods. The only long-window inputs are proved in this development.
-/
namespace Packing

variable {a b : Team} {n : ℕ}

theorem row_sound (hn : 0 < n) (mem : a ∈ (row n).cases) :
    Positive a ∧ D a = beta n ∧ ¬ Pack a n := by
  obtain ⟨h1,h21,h22,h31,h32,h33,h4,h5,h6,h9⟩ := Boundary.other_failures
  have h53 : ¬ Pack [2,3,3] 5 := no23 3
  by_cases low : n < 7
  · interval_cases n <;> simp only [row,List.mem_cons,List.not_mem_nil,or_false] at mem
    all_goals
      repeat' first | cases_type Or | subst a
    all_goals
      norm_num [Positive,D,rate,beta,row]
      assumption
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7 ≤ n)
  rw [Nat.add_comm] at mem ⊢
  rw [row] at mem
  by_cases e : m = 2
  · subst m
    simp only [if_true,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · refine ⟨by simp [Positive],by norm_num [D,rate,beta,row],no23 7⟩
    · exact ⟨by simp [Positive],by norm_num [D,rate,beta,row],h9⟩
  · simp only [if_neg e,List.mem_singleton] at mem
    subst a
    refine ⟨by simp [Positive],?_,no23 (m+5)⟩
    rw [beta_eq (by omega)]
    change D [2,3,m+5] = 5/6 + rate (m+5)
    norm_num [D,rate]
    ring

theorem row_exists (hn : 0 < n) : ∃ a, a ∈ (row n).cases := by
  by_cases low : n < 7
  · interval_cases n <;> simp [row]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7 ≤ n)
  rw [Nat.add_comm,row]
  exact ⟨[2,3,m+5],by split <;> simp⟩

theorem remaining {m n : ℕ} {a : Team} (hn : 25 ≤ n) (hp : 0 < m) (top : m ≤ n)
    (mass : D (a ++ [m]) ≤ beta n) :
    D a ≤ 5/6 + 2/((n:ℚ)*(n-2)) := by
  have dn : (25:ℚ) ≤ n := by exact_mod_cast hn
  have nz : (n:ℚ) ≠ 0 := by linarith
  have nz' : (n:ℚ)-2 ≠ 0 := by linarith
  have eq : rate (n-2) - rate n = 2/((n:ℚ)*(n-2)) := by
    rw [rate,rate,Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    field_simp
    ring
  rw [D_append,D_single,beta_eq (by omega)] at mass
  linarith [rate_anti hp top]

theorem no_tail {n : ℕ} {a : Team} (hn : 25 ≤ n) (pos : Positive a) (top : Bounded a n)
    (sm : D a ≤ 2/((n:ℚ)*(n-2))) : a = [] := by
  by_contra ne
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil a ne
  have low := (rate_anti (pos p hp) (top p hp)).trans (D_mem hp)
  have dn : (25:ℚ) ≤ n := by exact_mod_cast hn
  have lt : 2/((n:ℚ)*(n-2)) < rate n := by
    rw [rate,div_lt_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith
  linarith

theorem one_remaining {b t : Team} (hn : 25 ≤ n) (pos : Positive (b++t))
    (top : Bounded (b++t) n) (mass : D (b++t) ≤ beta n) (hb : D b = 5/6)
    (ne : t ≠ []) : ∃ m, t = [m] ∧ n-2 ≤ m := by
  induction t using List.reverseRecOn with
  | nil => contradiction
  | append_singleton t m _ =>
    rw [←List.append_assoc] at pos top mass
    have hp := snoc_positive pos
    have s := remaining hn hp.2 (top _ (by simp)) mass
    rw [D_append,hb] at s
    have nil := no_tail hn (a:=t) (fun i hi => hp.1 _ (by simp [hi]))
      (fun i hi => top _ (by simp [hi])) (by linarith)
    subst t
    refine ⟨m,rfl,?_⟩
    rw [List.append_nil,D_append,D_single,hb,beta_eq (by omega)] at mass
    by_contra! lt
    have h : rate (n-2) < rate m :=
      one_div_lt_one_div_of_lt (by exact_mod_cast hp.2) (by exact_mod_cast lt)
    linarith

theorem window_potential (hn : 25 ≤ n) (pos : Positive a) (top : Bounded a n)
    (mass : D a ≤ beta n) : P a < H ∧ D a < 25/28 := by
  constructor
  · induction a using List.reverseRecOn with
    | nil => norm_num [P,H]
    | append_singleton t m _ =>
      have s := remaining hn (snoc_positive pos).2 (top _ (by simp)) mass
      rw [P_last]
      have dn : (25:ℚ) ≤ n := by exact_mod_cast hn
      have sq : (575:ℚ) ≤ (n:ℚ)*(n-2) := by nlinarith only [dn]
      have loss : 2 / ((n:ℚ)*(n-2)) ≤ 2/575 := by gcongr
      unfold H
      linarith only [loss,s]
  · rw [beta_eq (by omega)] at mass
    have maxrate := rate_anti (show 0 < 23 by decide) (show 23 ≤ n-2 by omega)
    norm_num [rate] at mass maxrate
    linarith

theorem active_cases
    (hn : 0 < n) (pos : Positive a) (ord : Sorted a) (top : Bounded a n)
    (bad : ¬ Pack a n) (mass : D a ≤ beta n) :
    a ∈ (row n).cases := by
  by_cases h : n ≤ 24
  · exact FiniteCheck.bounded_sound pos ord top bad mass (FiniteCheck.data _ hn h)
  have ln : 25 ≤ n := by omega
  obtain ⟨hc,hd⟩ := window_potential ln pos top mass
  have core := rectangle pos ord hc hd (fun h => bad (h n))
  rw [cases_big (by omega),List.mem_singleton]
  rcases core with ⟨t,ne,rfl⟩|⟨t,ne,rfl⟩
  · obtain ⟨m,rfl,lo⟩ := one_remaining ln pos top mass (by norm_num [D,rate]) ne
    by_cases me : m = n-2
    · subst m; rfl
    · exact (bad (Boundary.pack23 (by omega) (by omega))).elim
  · obtain ⟨m,rfl,lo⟩ := one_remaining ln pos top mass (by norm_num [D,rate]) ne
    exact (bad (Boundary.pack344 (by omega) (by omega))).elim

theorem sorted_cases
    (hn : 0 < n) (pos : Positive a) (ord : Sorted a)
    (bad : ¬ Pack a n) (mass : D a ≤ beta n) :
    a ∈ (row n).cases := by
  induction a using List.reverseRecOn with
  | nil => exact (bad (pack_nil n)).elim
  | append_singleton c m ih =>
    have ps := snoc_positive pos
    have os := snoc_sorted ord
    by_cases sm : m ≤ n
    · refine active_cases hn pos ord ?_ bad mass
      intro i hi
      simp only [List.mem_append,List.mem_singleton] at hi
      exact hi.elim (fun h => (os.2 i h).trans sm) (fun e => e.symm ▸ sm)
    · have bc : ¬ Pack c n := fun h => bad (h.inactive (by omega))
      rw [D_append,D_single] at mass
      have low : D c < beta n := by linarith [rate_pos ps.2]
      have win := ih ps.1 os.1 bc low.le
      have eq := (row_sound hn win).2.1
      exact (low.ne eq).elim

/-- Every optimal list, with the original labels unrestricted. -/
def Winner (n : ℕ) (a : Team) := ∃ b ∈ (row n).cases, a.Perm b

theorem winner_sound (hn : 0 < n) (win : Winner n a) :
    Positive a ∧ D a = beta n ∧ ¬ Pack a n := by
  obtain ⟨b,hb,perm⟩ := win
  have h := row_sound hn hb
  exact ⟨fun p hp => h.1 p (perm.mem_iff.mp hp), (D_perm perm).trans h.2.1,
    fun ha => h.2.2 (ha.perm perm)⟩

theorem window_cases (hn : 0 < n) (pos : Positive a) :
    (¬ Pack a n ∧ D a ≤ beta n) ↔ Winner n a := by
  constructor
  · rintro ⟨bad,le⟩
    have p := sort_perm a
    refine ⟨sort a,sorted_cases hn (fun j hj => pos j (p.mem_iff.mp hj))
      (sorted_sort _) (fun h => bad (h.perm p)) ?_,p.symm⟩
    rwa [D_perm p]
  · intro win
    have h := winner_sound hn win
    exact ⟨h.2.2,h.2.1.le⟩

theorem failure_bound (hn : 0 < n) (pos : Positive a)
    (bad : ¬ Pack a n) : beta n ≤ D a := by
  by_contra! lt
  have h := (window_cases hn pos).mp ⟨bad,lt.le⟩
  exact lt.ne (winner_sound hn h).2.1

theorem threshold (n : ℕ) (hn : 0 < n) :
    IsLeast {d : ℚ | ∃ a, Positive a ∧ ¬ Pack a n ∧ D a = d} (beta n) := by
  obtain ⟨a,ha⟩ := row_exists hn
  obtain ⟨pos,d,bad⟩ := row_sound hn ha
  refine ⟨⟨a,pos,bad,d⟩,?_⟩
  rintro d ⟨b,p,f,rfl⟩
  exact failure_bound hn p f

#print axioms Packing.threshold
#print axioms Packing.window_cases

end Packing

