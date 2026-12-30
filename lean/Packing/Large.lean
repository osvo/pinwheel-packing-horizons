import Packing.Small
import Packing.Dimension8
import Packing.Dimension9

/-!
Reduction to the four eight-coordinate certificates and the
nine-coordinate certificate. All tasks start at integer periods.
-/
namespace Packing
open Rational

variable {a b t : Team} {p q r m k : ℕ} {top : ℚ}

theorem P_prefix (a : Team) (ht : t ≠ []) : D a ≤ P (a++t) := by
  induction t using List.reverseRecOn with
  | nil => contradiction
  | append_singleton t x _ =>
    rw [←List.append_assoc,P_last,D_append]
    exact le_add_of_nonneg_right (D_nonneg t)

theorem from_two (pos : Positive (p::q::t)) (mass : P (p::q::t) ≤ H) : 2 ≤ p := by
  have le := (P_prefix [p] (by simp : q::t ≠ [])).trans mass
  have pp := pos p (by simp)
  by_contra low
  have e : p = 1 := by omega
  norm_num [e,H,rate] at le

theorem head_bound (ord : Sorted (p::t)) : ∀ x ∈ p::t, p ≤ x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact le_rfl
  · exact (List.pairwise_cons.mp ord).1 _ hx

theorem with_prefix (pos : Positive (b++t)) (ord : Sorted (b++t))
    (mass : P (b++t) ≤ H) (hk : 8 ≤ k) (long : k ≤ (b++t).length)
    (short : b.length < k) (small : 21/100 ≤ top) (big : ∀ z ∈ b.map rate, top ≤ z)
    (first : 0 < m) (lim : rate m ≤ top) (floor : ∀ z ∈ t, m ≤ z)
    (cert : BaseCase (b.map rate) top k) : Forever (b++t) := by
  refine Sched.forever pos (by_dimension small big hk (by simpa) cert _
    (shape_rates pos ord mass ⟨t.map rate,List.map_append,?_⟩) (by simpa only [List.length_map] using long))
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  exact (rate_anti first (floor _ hz)).trans lim

theorem large (pos : Positive a) (ord : Sorted a)
    (mass : P a ≤ H) (len : 9 ≤ a.length) : Listed a ∨ Forever a := by
  obtain _|⟨p,_|⟨q,_|⟨r,t⟩⟩⟩ := a <;> try simp at len
  have pp := from_two pos mass
  have ordq : Sorted (q::r::t) := (List.pairwise_cons.mp ord).2
  have ordr : Sorted (r::t) := (List.pairwise_cons.mp ordq).2
  have pq := head_bound ord q (by simp)
  have qr := head_bound ordq r (by simp)
  by_cases p4 : 4 ≤ p
  · right
    refine with_prefix (b:=[]) (t:=p::q::r::t) (m:=4) (top:=1/4)
      (k:=9) pos ord mass (by decide) (by simpa) (by decide) (by norm_num)
      (by simp) (by decide) (by norm_num [rate]) ?_ Cert.four
    exact fun z hz => p4.trans (head_bound ord z hz)
  rcases (by omega : p=2 ∨ p=3) with rfl|rfl
  · have nq : q ≠ 2 := by
      rintro rfl
      have h := (P_prefix [2,2] (by simp : r::t ≠ [])).trans mass
      norm_num [H,rate] at h
    by_cases e : q = 3
    · subst q
      exact .inl (.inl ⟨[2,3],by decide,r::t,by simp,rfl⟩)
    right
    refine with_prefix (b:=[2]) (t:=q::r::t) (m:=4) (top:=1/4)
      (k:=8) pos ord mass (by decide) (by simp; omega) (by decide) (by norm_num)
      (by norm_num [rate]) (by decide) (by norm_num [rate]) ?_ ?_
    · exact fun z hz => (show 4 ≤ q by omega).trans (head_bound ordq z hz)
    · simpa [rate] using Cert.two
  · by_cases e : q = 3
    · subst q
      right
      refine with_prefix (b:=[3,3]) (t:=r::t) (m:=3) (top:=1/3)
        (k:=8) pos ord mass (by decide) (by simp; omega) (by decide) (by norm_num)
        (by norm_num [rate]) (by decide) (by norm_num [rate]) ?_ ?_
      · exact fun z hz => qr.trans (head_bound ordr z hz)
      · simpa [rate] using Cert.threes
    by_cases e4 : q = 4
    · subst q
      by_cases e : r = 4
      · subst r
        exact .inl (.inl ⟨[3,4,4],by decide,t,by intro z; simp [z] at len,rfl⟩)
      right
      refine with_prefix (b:=[3,4]) (t:=r::t) (m:=5) (top:=21/100)
        (k:=8) pos ord mass (by decide) (by simp; omega) (by decide) le_rfl
        (by norm_num [rate]) (by decide) (by norm_num [rate]) ?_ ?_
      · exact fun z hz => (show 5 ≤ r by omega).trans (head_bound ordr z hz)
      · simpa [rate] using Cert.threeFour
    right
    refine with_prefix (b:=[3]) (t:=q::r::t) (m:=5) (top:=21/100)
      (k:=8) pos ord mass (by decide) (by simp; omega) (by decide) le_rfl
      (by norm_num [rate]) (by decide) (by norm_num [rate]) ?_ ?_
    · exact fun z hz => (show 5 ≤ q by omega).trans (head_bound ordq z hz)
    · simpa [rate] using Cert.three

#print axioms large
end Packing
