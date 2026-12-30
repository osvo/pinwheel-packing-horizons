import Packing.Large
import Packing.Integers

/-!
The sufficient direction of the classification, including a sharp open
rectangle in the two parameters P and D. The converse is in Classification.
-/
namespace Packing

variable {a t : Team} {p q n : ℕ}

theorem sole (p : ℕ) (pos : 0 < p) : Forever [p] := by
  intro n
  refine ⟨fun _ => 0,fun i hi s hs => ?_⟩
  have e : i = 0 := by simp at hi; omega
  subst i
  exact ⟨s,le_rfl,by simp [pos],rfl⟩

theorem sufficient (pos : Positive a) (ord : Sorted a) (mass : P a ≤ H) :
    Listed a ∨ Forever a := by
  by_cases big : 9 ≤ a.length
  · exact large pos ord mass big
  by_cases two : 2 ≤ a.length
  · obtain ⟨tree,ok⟩ := Small.verified two (by omega : a.length ≤ 8)
    refine Small.sound pos ord mass ?_ (fun _ _ ne => (ne rfl).elim) tree ok
    intro i hi
    have le := sorted_le ord (Nat.zero_le i) hi
    suffices 2 ≤ per a 0 from this.trans le
    obtain _|⟨p,_|⟨q,t⟩⟩ := a <;> try simp at two
    exact from_two pos mass
  obtain _|⟨p,_|⟨q,t⟩⟩ := a
  · exact .inr pack_nil
  · exact .inr (sole _ (pos p (by simp)))
  · simp at two

theorem extra_cost (pos : Positive a) (extra : Extra a) : 25/28 ≤ D a := by
  obtain ⟨b,mem,z,le,rfl⟩ := extra
  have comp := rate_anti (snoc_positive pos).2 le
  rw [D_append,D_single]
  refine le_trans ?_ (add_le_add le_rfl comp)
  simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def Primary (a : Team) : Prop :=
  (∃ t : Team, t ≠ [] ∧ a = [2,3] ++ t) ∨ (∃ t : Team, t ≠ [] ∧ a = [3,4,4] ++ t)

theorem rectangle (pos : Positive a) (ord : Sorted a) (mass : P a < H)
    (low : D a < 25/28) (bad : ¬ Forever a) : Primary a := by
  rcases (sufficient pos ord mass.le).resolve_right bad with rigid|extra
  · obtain ⟨b,mem,t,ne,rfl⟩ := rigid
    simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact .inl ⟨t,ne,rfl⟩
    · exact .inr ⟨t,ne,rfl⟩
    · have l := (P_prefix [3,4,7,9] ne).trans_lt mass
      norm_num [H,D,rate] at l
  · exact (low.not_ge (extra_cost pos extra)).elim

#print axioms sufficient
#print axioms rectangle

end Packing
