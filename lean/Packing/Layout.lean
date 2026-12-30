import Packing.Marks
import Mathlib.Data.Finset.Max

/-!
The open runs with no copy of a letter are bounded by consecutive real
or sentinel occurrences. Positions of letters in the marked word are
1,...,k. The endpoints 0 and k+1 belong to every letter.
-/
namespace Packing.Compression

abbrev Seq := ℕ → ℕ

def Arc (k : ℕ) (w : Seq) (i l r : ℕ) : Prop :=
  l < r ∧ r ≤ k+1 ∧ (l = 0 ∨ w l = i) ∧ (r = k+1 ∨ w r = i) ∧
  ∀ j, l < j → j < r → w j ≠ i

def Letters (c : Team) (k : ℕ) (w : Seq) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → w j < c.length

structure Layout (a : ℕ) (c : Team) (n k : ℕ) (w t : Seq) : Prop where
  zero : t 0 = 0
  last : t (k+1) = n+1
  inc : ∀ i j, i < j → j ≤ k+1 → t i < t j
  apart : ∀ i j, 1 ≤ i → i < j → j ≤ k → t i+a ≤ t j
  labels : Letters c k w
  gap : ∀ i < c.length, ∀ l r, Arc k w i l r → t r ≤ t l + per c i

variable {a n i j k l r s u v : ℕ} {c : Team} {f w t : Seq}

open Finset in
theorem cross (w : Seq) (i : ℕ) (lj : 1 ≤ j) (hj : j ≤ k+1) :
    ∃ l r, Arc k w i l r ∧ l < j ∧ j ≤ r := by
  let L := (range j).filter (fun x => x = 0 ∨ w x = i)
  let R := (range (k+2)).filter (fun x => j ≤ x ∧ (x = k+1 ∨ w x = i))
  have hL : L.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr lj,Or.inl rfl⟩⟩
  have hR : R.Nonempty :=
    ⟨k+1,mem_filter.mpr ⟨mem_range.mpr (by omega),hj,Or.inl rfl⟩⟩
  let l := L.max' hL
  let r := R.min' hR
  have left : l < j ∧ (l = 0 ∨ w l = i) := by
    simpa only [L,mem_filter,mem_range] using (show l ∈ L from L.max'_mem hL)
  have right : r < k+2 ∧ j ≤ r ∧ (r = k+1 ∨ w r = i) := by
    simpa only [R,mem_filter,mem_range] using (show r ∈ R from R.min'_mem hR)
  refine ⟨l,r,⟨by omega,by omega,left.2,right.2.2,?_⟩,left.1,right.2.1⟩
  intro x xl xr eq
  by_cases h : x < j
  · have z : x ≤ l := le_max' L x (mem_filter.mpr ⟨mem_range.mpr h,Or.inr eq⟩)
    omega
  · have z : r ≤ x :=
      min'_le R x (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,Or.inr eq⟩)
    omega

theorem Layout.mono (h : Layout a c n k w t) (le : i ≤ j) (hj : j ≤ k+1) :
    t i ≤ t j := by
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  · exact (h.inc _ _ lt hj).le

theorem Layout.index (h : Layout a c n k w t) (hi : i ≤ k+1) (lt : t i < t j) :
    i < j := by
  by_contra! le
  exact (not_lt_of_ge (h.mono le hi)) lt

theorem Layout.blank (h : Layout a c n k w t) (hi : i < c.length) (lr : l < r)
    (rk : r ≤ k+1) (no : ∀ j, l < j → j < r → w j ≠ i) :
    t r ≤ t l + per c i := by
  obtain ⟨x,y,ar,lx,ly⟩ := cross w i (show 1 ≤ l+1 by omega) (show l+1 ≤ k+1 by omega)
  have ry : r ≤ y := by
    by_contra! lt
    have h' := ar.2.2.2.1
    exact no y (by omega) lt (h'.resolve_left (by omega))
  have m1 := h.mono (show x ≤ l by omega) (by omega)
  have m2 := h.mono ry ar.2.1
  have m3 := h.gap i hi x y ar
  omega

theorem Layout.interior (h : Layout a c n k w t) (low : 1 ≤ i) (le : i ≤ j)
    (high : j ≤ k) : t i + a*(j-i) ≤ t j := by
  induction j, le using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have a1 := ih (by omega)
    have a2 := h.apart j (j+1) (by omega) (by omega) high
    rw [show j+1-i = (j-i)+1 by omega,Nat.mul_add,Nat.mul_one]
    omega

theorem Layout.hit (h : Layout a c n k w t) (hi : i < c.length)
    (hs : s + per c i ≤ n) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ s < t j ∧ t j ≤ s + per c i ∧ w j = i := by
  have ex : ∃ j, s < t j := ⟨k+1,by rw [h.last]; omega⟩
  let j := Nat.find ex
  have lt : s < t j := Nat.find_spec ex
  have pos : 1 ≤ j := by
    by_contra! z
    rw [show j=0 by omega,h.zero] at lt
    omega
  have le : j ≤ k+1 := Nat.find_min' ex (by rw [h.last]; omega)
  obtain ⟨l,r,ar,hl,hr⟩ := cross w i pos le
  have tl : t l ≤ s := le_of_not_gt (Nat.find_min ex hl)
  have tr := h.gap i hi l r ar
  have high := ar.2.1
  have rne : r ≠ k+1 := by
    intro e
    rw [e,h.last] at tr
    omega
  have tj := h.mono hr high
  exact ⟨r,by omega,by omega,by omega,by omega,ar.2.2.2.1.resolve_left rne⟩

theorem Layout.toSparse (h : Layout a c n k w t) : ∃ f, Sparse a c n f := by
  classical
  let P := fun u j => 1 ≤ j ∧ j ≤ k ∧ t j = u+1
  let g := fun u => if z : ∃ j, P u j then w (Classical.choose z) else c.length
  have spec : ∀ u j, P u j → g u = w j := by
    intro u j hj
    have z : ∃ j, P u j := ⟨j,hj⟩
    dsimp only [g]
    rw [dif_pos z]
    have pick := Classical.choose_spec z
    have eq : Classical.choose z = j := by
      dsimp [P] at pick hj
      rcases lt_trichotomy (Classical.choose z) j with lt|eq|gt
      · have := h.inc _ _ lt (by omega); omega
      · exact eq
      · have := h.inc _ _ gt (by omega); omega
    rw [eq]
  have fromg : ∀ u, g u < c.length → ∃ j, P u j := by
    intro u lt
    by_contra z
    simp [g,z] at lt
  refine ⟨g,?_,?_⟩
  · intro i hi s hs
    obtain ⟨j,l,r,lt,le,eq⟩ := h.hit hi hs
    exact ⟨t j-1,by omega,by omega,(spec _ j ⟨l,r,by omega⟩).trans eq⟩
  · intro x y xy _ fx fy
    obtain ⟨i,li,ri,ex⟩ := fromg x fx
    obtain ⟨j,lj,rj,ey⟩ := fromg y fy
    have ij := h.index (i:=i) (j:=j) (by omega) (by omega)
    have := h.apart i j li ij rj
    omega

theorem Layout.pack (h : Layout a c n k w t) : Pack (sat a c) n := by
  obtain ⟨f,hf⟩ := h.toSparse
  exact hf.pack

/-- Selection by rank enumerates all the marked days, with no omissions. -/
theorem Sparse.layout (h : Sparse a c n f) :
    ∃ k w t, Layout a c n k w t := by
  classical
  let P := fun u => decide (f u < c.length)
  let k := count P n
  have pick : ∀ j : ℕ, ∃ u : ℕ, 1 ≤ j → j ≤ k →
      u < n ∧ P u = true ∧ count P u + 1 = j := by
    intro j
    by_cases hv : 1 ≤ j ∧ j ≤ k
    · have z : count P 0 ≤ j-1 := by simp [count]
      obtain ⟨u,_,un,pu,eq⟩ := count_hit z (show j-1 < count P n by change j-1 < k; omega)
      exact ⟨u,fun _ _ => ⟨un,pu,by omega⟩⟩
    · exact ⟨0,by intros; omega⟩
  choose b hb using pick
  let w := fun j => f (b j)
  let t := fun j => if j = 0 then 0 else if j ≤ k then b j + 1 else n+1
  have tz : t 0 = 0 := by simp [t]
  have tk : t (k+1) = n+1 := by simp [t]
  have value : ∀ j, 1 ≤ j → j ≤ k → t j = b j + 1 := by
    intro j lj hj
    simp [t,show j ≠ 0 by omega,hj]
  have labels : Letters c k w := fun j lj hj => of_decide_eq_true (hb j lj hj).2.1
  have ord : ∀ i j, 1 ≤ i → i < j → j ≤ k → b i < b j := by
    intro i j li ij jk
    have zi := hb i li (by omega)
    have zj := hb j (by omega) jk
    by_contra! le
    have := count_mono P le
    omega
  have inc : ∀ i j, i < j → j ≤ k+1 → t i < t j := by
    intro i j ij jk
    by_cases e : i = 0
    · rw [e,tz]
      dsimp [t]
      split_ifs <;> omega
    rw [value i (by omega) (by omega)]
    by_cases r : j = k+1
    · rw [r,tk]; have := hb i (by omega) (by omega); omega
    rw [value j (by omega) (by omega)]
    have := ord i j (by omega) ij (by omega)
    omega
  have allmarks : ∀ u, u < n → f u < c.length →
      ∃ j, 1 ≤ j ∧ j ≤ k ∧ t j = u+1 ∧ w j = f u := by
    intro u un low
    have pu : P u = true := decide_eq_true low
    let j := count P u + 1
    have lj : 1 ≤ j := Nat.succ_pos _
    have hj : j ≤ k := count_strict un pu
    have hit := hb j lj hj
    have cnt : count P (b j) = count P u := Nat.succ.inj hit.2.2
    have eq : b j = u := by
      rcases lt_trichotomy (b j) u with lt|eq|gt
      · have := count_strict lt hit.2.1; omega
      · exact eq
      · have := count_strict gt pu; omega
    exact ⟨j,lj,hj,by rw [value j lj hj,eq],by simp [w,eq]⟩
  refine ⟨k,w,t,tz,tk,inc,?_,labels,?_⟩
  · intro i j li ij hj
    rw [value i li (by omega),value j (by omega) hj]
    have z := h.2 _ _ (ord i j li ij hj) (hb j (by omega) hj).1
      (labels i li (by omega)) (labels j (by omega) hj)
    omega
  · intro i hi l r arc
    have rk := arc.2.1
    have tr : t r ≤ n+1 := by
      rcases rk.eq_or_lt with eq|lt
      · rw [eq,tk]
      · have := inc r (k+1) lt le_rfl; omega
    by_contra! bad
    obtain ⟨u,lw,rw',eq⟩ := h.1 i hi (t l) (by omega)
    obtain ⟨j,jl,jr,tj,wj⟩ := allmarks u (by omega) (by omega)
    have a1 : l < j := by
      by_contra! le
      rcases le.eq_or_lt with rfl|lt
      · omega
      · have := inc j l lt (by have := arc.1; omega); omega
    have a2 : j < r := by
      by_contra! le
      rcases le.eq_or_lt with rfl|lt
      · omega
      · have := inc r j lt (by omega); omega
    exact arc.2.2.2.2 j a1 a2 (wj.trans eq)

/-- Drop both exterior marks. Even a zero quotient is covered by this argument. -/
theorem Layout.trim (h : Layout a c n k w t) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    Pack (quotient a c) (k-2) := by
  refine ⟨fun j => w (j+2),fun i hi s hs => ?_⟩
  rw [length_quotient] at hi
  rw [per_quotient _ hi] at hs ⊢
  let q := per c i / a
  have q0 : 0 ≤ q := Nat.zero_le _
  have sq : s+q ≤ k-2 := hs
  by_contra! bad
  have empty : ∀ j, s+1 < j → j < s+q+2 → w j ≠ i := by
    intro j lj hj
    have z := bad (j-2) (by omega) (by change j-2 < s+q; omega)
    simpa only [show j-2+2 = j by omega] using z
  have a1 := h.blank hi (show s+1 < s+q+2 by omega) (by omega) empty
  have a2 := h.interior (show 1 ≤ s+1 by omega) (show s+1 ≤ s+q+2 by omega) (by omega)
  rw [show s+q+2-(s+1) = q+1 by omega] at a2
  have a3 : per c i < a*(q+1) := Nat.lt_mul_div_succ _ (by omega)
  omega

theorem Layout.limit (h : Layout a c n k w t) (ha : 2 ≤ a)
    (bad : ¬ Pack (quotient a c) u) : k ≤ u+1 := by
  by_contra! no
  exact bad ((h.trim ha (by omega)).mono (by omega))

theorem Layout.span (h : Layout a c n k w t) (hi : i < c.length) :
    n+1 ≤ (k+1)*per c i := by
  have aux : ∀ j, j ≤ k+1 → t j ≤ j*per c i := by
    intro j
    induction j with
    | zero => simp [h.zero]
    | succ j ih =>
      intro hj
      have z := h.blank hi (Nat.lt_succ_self j) hj (by intros; omega)
      rw [Nat.succ_mul]
      exact z.trans (Nat.add_le_add_right (ih (by omega)) _)
  rw [←h.last]
  exact aux _ le_rfl

end Packing.Compression
