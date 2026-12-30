import Packing.AllLives

/-!
A closed-window rule requiring no search for all active lists of
density at most H + 1/N, N ≥ 19.
-/
namespace Packing
open Rims

variable {a t : Team} {n p b : ℕ}

def misses (n b : ℕ) : Team → Prop
  | [] => False
  | [p] => p+2*b ≤ n
  | [p,_] => p+b ≤ n
  | _::_::_::_ => True

def Pattern (n : ℕ) (a : Team) : Prop :=
  (∃ t : Team, a = [2,3]++t ∧ misses n 1 t) ∨
  (∃ t : Team, a = [3,4,4]++t ∧ misses n 2 t)

theorem within (pos : Positive a) (top : Bounded a n) (mass : D a ≤ H+rate n) :
    P a ≤ H := by
  induction a using List.reverseRecOn with
  | nil => norm_num [P,H]
  | append_singleton a p _ =>
    rw [P_last]
    have h := rate_anti (snoc_positive pos).2 (top _ (by simp))
    rw [D_append,D_single] at mass
    linarith

theorem lose_iff (hn : 19 ≤ n) (hb : b = 1 ∨ b = 2)
    (hp : 0 < p) (top : Bounded (p::t) n)
    (mass : 5/6 + D (p::t) ≤ H+rate n) :
    tailLife b (p::t) < n ↔ misses n b (p::t) := by
  have large : 18 ≤ p := by
    by_contra! lt
    have low := rate_anti hp (show p ≤ 17 by omega)
    have hi := rate_anti (by decide : 0<19) hn
    rw [D_cons,H] at mass
    norm_num [rate] at low hi mass
    linarith [D_nonneg t]
  cases t with
  | nil =>
    rcases hb with rfl|rfl <;> simp [misses,tailLife,single] <;> split_ifs <;> omega
  | cons q t =>
    have qn := top q (by simp)
    cases t with
    | nil =>
      simp only [tailLife,misses,multi,capped]
      omega
    | cons r t =>
      have rn := top r (by simp)
      simp only [tailLife,misses,multi,capped,iff_true]
      exact max_lt (lt_of_le_of_lt (min_le_right _ _) (by omega : r-1 < n))
        (lt_of_le_of_lt (min_le_right _ _) (by omega : q-1 < n))

theorem band_rule (hn : 19 ≤ n) (pos : Positive a) (ord : Sorted a)
    (top : Bounded a n) (mass : D a ≤ H+rate n) :
    ¬ Pack a n ↔ Pattern n a := by
  have pot := within pos top mass
  have joint {c : Team} {b : ℕ} {t : Team} {p : ℕ}
      (e : a = c++p::t) (dc : D c = 5/6) (hb : b = 1 ∨ b = 2) :
      tailLife b (p::t) < n ↔ misses n b (p::t) := by
    subst a
    rw [D_append,dc] at mass
    exact lose_iff hn hb (pos p (by simp)) (fun r hr => top _ (by simp [hr])) mass
  rw [every_window pos ord pot]
  constructor
  · intro no
    push Not at no
    rcases no.1 with rigid|extra
    · obtain ⟨c,mem,t,ne,rfl⟩ := rigid
      obtain _|⟨p,t⟩ := t
      · contradiction
      simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl
      · exact .inl ⟨p::t,rfl,(joint (c:=[2,3]) (p:=p) (t:=t) rfl
          (by decide +kernel) (.inl rfl)).mp no.2⟩
      · exact .inr ⟨p::t,rfl,(joint (c:=[3,4,4]) (p:=p) (t:=t) rfl
          (by decide +kernel) (.inr rfl)).mp no.2⟩
      · rw [D_append,show D [3,4,7,9] = H by decide +kernel,D_cons] at mass
        have pp := pos p (by simp)
        have np : n ≤ p := by
          by_contra! lt
          have strict : rate n < rate p :=
            one_div_lt_one_div_of_lt (by exact_mod_cast pp) (by exact_mod_cast lt)
          linarith [D_nonneg t]
        have empty : t = [] := by
          by_contra ne'
          obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil t ne'
          have hp := (rate_pos (pos z (by simp [hz]))).trans_le (D_mem hz)
          linarith [rate_anti pp (top p (by simp))]
        subst t
        have low : single 5 p < n := no.2
        simp [single] at low
        split_ifs at low <;> omega
    · have cost := extra_cost pos extra
      have hi := rate_anti (by decide : 0<19) hn
      norm_num [H,rate] at mass hi
      linarith
  · rintro (⟨t,rfl,loss⟩|⟨t,rfl,loss⟩)
    · obtain _|⟨p,t⟩ := t
      · exact loss.elim
      have lo := (joint (c:=[2,3]) (p:=p) (t:=t) rfl (by decide +kernel) (.inl rfl)).mpr loss
      exact not_or.mpr ⟨not_not.mpr (.inl ⟨[2,3],by decide,p::t,by simp,rfl⟩),lo.not_ge⟩
    · obtain _|⟨p,t⟩ := t
      · exact loss.elim
      have lo := (joint (c:=[3,4,4]) (p:=p) (t:=t) rfl (by decide +kernel) (.inr rfl)).mpr loss
      exact not_or.mpr ⟨not_not.mpr (.inl ⟨[3,4,4],by decide,p::t,by simp,rfl⟩),lo.not_ge⟩

#print axioms band_rule
end Packing
