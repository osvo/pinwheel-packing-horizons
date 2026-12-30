import Packing.Offsets

/-!
The forward minimum recurrence. Every step depends only on the earlier
entries. The resulting offsets are feasible and dominate all feasible
offsets, including at the right sentinel. No scheduling input is assumed.
-/
namespace Packing.Compression

variable {a n i j k l r u : ℕ} {c : Team} {w t x d d' : Seq}

def costs (a : ℕ) (c : Team) (k : ℕ) (w d : Seq) (j : ℕ) : Set ℕ :=
  {z | ∃ i < c.length, ∃ l r, Arc k w i l r ∧ l < j ∧ j ≤ r ∧ z = d l + cap a c k i l r}

def Through (a : ℕ) (c : Team) (k : ℕ) (w d : Seq) (u : ℕ) : Prop :=
  d 0 = 0 ∧ ∀ j, 1 ≤ j → j ≤ u → IsLeast (costs a c k w d j) (d j)

def Recursion (a : ℕ) (c : Team) (k : ℕ) (w d : Seq) : Prop :=
  Through a c k w d (k+1)

theorem costs_eq (eq : ∀ l, l < j → d' l = d l) :
    costs a c k w d' j = costs a c k w d j := by
  ext z
  constructor <;> rintro ⟨i,hi,l,r,ar,lj,jr,rfl⟩
  · exact ⟨i,hi,l,r,ar,lj,jr,by rw [eq l lj]⟩
  · exact ⟨i,hi,l,r,ar,lj,jr,by rw [eq l lj]⟩

theorem through_exists (a : ℕ) (w : Seq) (hc : 0 < c.length) (hu : u ≤ k+1) :
    ∃ d, Through a c k w d u := by
  classical
  induction u with
  | zero => exact ⟨fun _ => 0,rfl,by intros; omega⟩
  | succ u ih =>
    obtain ⟨d,h0,h⟩ := ih (by omega)
    obtain ⟨l,r,ar,lo,hi⟩ := cross w 0 (show 1 ≤ u+1 by omega) hu
    have ex : ∃ z, z ∈ costs a c k w d (u+1) :=
      ⟨_,0,hc,l,r,ar,lo,hi,rfl⟩
    let m := Nat.find ex
    have least : IsLeast (costs a c k w d (u+1)) m :=
      ⟨Nat.find_spec ex,fun _ hz => Nat.find_min' ex hz⟩
    let d' := fun j => if j = u+1 then m else d j
    refine ⟨d',by simp [d',h0],?_⟩
    intro j lj uj
    rw [costs_eq (d:=d) (by intro l hl; simp [d',show l ≠ u+1 by omega])]
    rcases uj.eq_or_lt with eq|lt
    · subst j
      simpa only [d',if_true] using least
    · simpa only [d',if_neg lt.ne] using h j lj (by omega)

theorem recursion_exists (a k : ℕ) (w : Seq) (hc : 0 < c.length) :
    ∃ d, Recursion a c k w d := through_exists a w hc le_rfl

theorem Recursion.monoStep (h : Recursion a c k w d) (hj : j+1 ≤ k+1) :
    d j ≤ d (j+1) := by
  obtain ⟨i,hi,l,r,ar,lj,jr,eq⟩ := (h.2 (j+1) (by omega) hj).1
  by_cases e : l = j
  · subst l; omega
  · have p := h.2 j (by omega) (by omega)
    exact p.2 ⟨i,hi,l,r,ar,by omega,by omega,eq⟩

theorem Recursion.feasible (h : Recursion a c k w d) : Feasible a c k w d := by
  refine ⟨h.1,?_,?_⟩
  · intro i j ij jk
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (h.monoStep jk)
  · intro i hi l r ar
    have lr := ar.1
    exact (h.2 r (by omega) ar.2.1).2 ⟨i,hi,l,r,ar,lr,le_rfl,rfl⟩

theorem Recursion.maximal (h : Recursion a c k w d) (f : Feasible a c k w x)
    (hj : j ≤ k+1) : x j ≤ d j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases eq : j = 0
    · rw [eq,f.zero,h.1]
    obtain ⟨i,hi,l,r,ar,lj,jr,e⟩ := (h.2 j (by omega) hj).1
    have a1 := f.mono j r jr ar.2.1
    have a2 := f.fits i hi l r ar
    have a3 := ih l lj (by omega)
    omega

theorem Recursion.unique (h : Recursion a c k w d) (h' : Recursion a c k w d')
    (hj : j ≤ k+1) : d j = d' j :=
  le_antisymm (h'.maximal h.feasible hj) (h.maximal h'.feasible hj)

theorem Recursion.bounds (h : Recursion a c k w d) (layout : Layout a c n k w t) :
    n ≤ extent a k d := by
  have u := h.maximal layout.feasible (j:=k+1) le_rfl
  have e := layout.extent_eq
  unfold extent at e ⊢
  omega

theorem word_maximum (ha : 2 ≤ a) (v : Valid a c k w) (h : Recursion a c k w d) :
    IsGreatest {n | ∃ t, Layout a c n k w t} (extent a k d) := by
  refine ⟨⟨_,h.feasible.layout ha v⟩,?_⟩
  rintro n ⟨t,layout⟩
  exact h.bounds layout

theorem tail_nonempty (bad : ¬ Pack (quotient a c) u) : 0 < c.length := by
  cases c with
  | nil => exact (bad (pack_nil u)).elim
  | cons p c => simp

/-- Candidate lengths in the compression identity. For the short term the
set contains all lengths below a that the tail itself can pack. -/
def candidates (a : ℕ) (c : Team) (u : ℕ) : Set ℕ :=
  {n | (n < a ∧ Pack c n) ∨
        ∃ k ≤ u+1, ∃ w d, Valid a c k w ∧ Recursion a c k w d ∧ n = extent a k d}

/-- Exact finite-horizon identity. The bound u may be *any* failing
horizon of the floor quotient, in particular its first failing horizon. -/
theorem compression (ha : 2 ≤ a) (bad : ¬ Pack (quotient a c) u) (n : ℕ) :
    Pack (sat a c) n ↔ ∃ m ∈ candidates a c u, n ≤ m := by
  constructor
  · intro h
    by_cases lt : n < a
    · exact ⟨n,Or.inl ⟨lt,(short_iff lt).mp h⟩,le_rfl⟩
    obtain ⟨f,hf⟩ := (long_iff ha (by omega)).mp h
    obtain ⟨k,w,t,l⟩ := hf.layout
    obtain ⟨d,hd⟩ := recursion_exists a k w (tail_nonempty bad)
    exact ⟨extent a k d,Or.inr ⟨k,l.limit ha bad,w,d,l.valid,hd,rfl⟩,hd.bounds l⟩
  · rintro ⟨m,hm,le⟩
    apply Pack.mono _ le
    rcases hm with ⟨lt,h⟩|⟨k,_,w,d,v,hd,eq⟩
    · exact (short_iff lt).mpr h
    · rw [eq]
      exact (hd.feasible.layout ha v).pack

theorem compression_max (ha : 2 ≤ a) (bad : ¬ Pack (quotient a c) u) (n : ℕ) :
    IsGreatest {m | Pack (sat a c) m} n ↔ IsGreatest (candidates a c u) n := by
  constructor
  · intro best
    obtain ⟨m,hm,le⟩ := (compression ha bad n).mp best.1
    have bound : ∀ z ∈ candidates a c u, z ≤ n :=
      fun z hz => best.2 ((compression ha bad z).mpr ⟨z,hz,le_rfl⟩)
    have eq : n = m := le_antisymm le (bound m hm)
    exact ⟨eq.symm ▸ hm,fun z hz => bound z hz⟩
  · intro best
    refine ⟨(compression ha bad n).mpr ⟨n,best.1,le_rfl⟩,?_⟩
    intro m hm
    obtain ⟨z,hz,le⟩ := (compression ha bad m).mp hm
    exact le.trans (best.2 hz)

#print axioms word_maximum
#print axioms compression
#print axioms compression_max

end Packing.Compression
