import Packing.Anchors
import Packing.Lifetime

/-!
More than one additional task after a (2,3) or (3,4,4) prefix.
There are at most two usable positions and at most one per end.
-/
namespace Packing.Rims

variable {a t : Team} {b n p q r u v w : ℕ} {f : ℕ → ℕ}

def Thin (a : Team) (b : ℕ) := ∀ {n : ℕ} {f : ℕ → ℕ}, 4 ≤ n → Good a n f →
  ∀ u v, u < v → v < n → a.length ≤ f u → a.length ≤ f v → u+b ≤ v

theorem thin23 : Thin [2,3] 1 := by
  intro n f min g u v lt _ _ _
  exact lt

open Finset in
theorem thin344 : Thin [3,4,4] 2 := by
  intro n f hn g u v lt vn lu lv
  by_contra! adj
  let s := min u (n-4)
  have su : s ≤ u := min_le_left _ _
  have sn : s+4 ≤ n := by unfold s; omega
  have sv : v < s+4 := by unfold s; omega
  let avail := ((range 4).erase (u-s)).erase (v-s)
  have hu : u-s ∈ range 4 := mem_range.mpr (by omega)
  have hv : v-s ∈ (range 4).erase (u-s) :=
    mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
  have count : avail.card = 2 := by
    unfold avail
    rw [card_erase_of_mem hv,card_erase_of_mem hu,card_range]
  have incl : range 3 ⊆ avail.image (fun j => f (s+j)) := by
    intro i hi
    have it := mem_range.mp hi
    have bound : per [3,4,4] i ≤ 4 :=
      (show Bounded [3,4,4] 4 by simp [Bounded]) _ (per_mem it)
    obtain ⟨j,sj,js,eq⟩ := g i it s (by omega)
    change 3 ≤ f u at lu
    change 3 ≤ f v at lv
    have ju : j ≠ u := by rintro rfl; omega
    have jv : j ≠ v := by rintro rfl; omega
    refine mem_image.mpr ⟨j-s,?_,by rwa [Nat.add_sub_of_le sj]⟩
    exact mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩⟩
  have impossible := (card_le_card incl).trans card_image_le
  rw [card_range,count] at impossible
  omega

theorem at_most_two (core : Central a b) (thin : Thin a b) (hn : 4 ≤ n) (g : Good a n f)
    (un : u < n) (vn : v < n) (wn : w < n)
    (lu : a.length ≤ f u) (lv : a.length ≤ f v) (lw : a.length ≤ f w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) : False := by
  have pair {x y : ℕ} (xn : x < n) (yn : y < n) (lx : a.length ≤ f x)
      (ly : a.length ≤ f y) (ne : x ≠ y) : x+b ≤ y ∨ y+b ≤ x := by
    rcases Nat.lt_or_gt_of_ne ne with lt|gt
    · exact .inl (thin hn g _ _ lt yn lx ly)
    · exact .inr (thin hn g _ _ gt xn ly lx)
  have h1 := pair un vn lu lv uv
  have h2 := pair un wn lu lw uw
  have h3 := pair vn wn lv lw vw
  have h4 := edges core g lu
  have h5 := edges core g lv
  have h6 := edges core g lw
  omega

theorem two_active (core : Central a b) (thin : Thin a b) (hn : 4 ≤ n)
    (g : Good (a++p::q::t) n f) (qn : q ≤ n) : n < p+b := by
  by_contra! large
  obtain ⟨u,_,ul,ue⟩ := tail_hit g (i:=0) (s:=0) (by simp) (by simp; omega)
  obtain ⟨v,vr,vl,ve⟩ := tail_hit g (i:=0) (s:=n-p) (by simp) (by simp; omega)
  obtain ⟨w,_,wl,we⟩ := tail_hit g (i:=1) (s:=0) (by simp) (by simp; omega)
  simp only [per_cons0,per_consS,Nat.zero_add,Nat.add_zero] at ul ue vl ve wl we
  have side := edges core (prefix_good g) (u:=u) (by omega)
  refine at_most_two core thin hn (prefix_good g)
    (u:=u) (v:=v) (w:=w) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_ <;> rintro rfl <;> omega

theorem third_inactive (core : Central a b) (thin : Thin a b) (hn : 4 ≤ n)
    (g : Good (a++p::q::r::t) n f) (pn : p ≤ n) (qn : q ≤ n) : n < r := by
  by_contra! small
  obtain ⟨u,_,ul,ue⟩ := tail_hit g (i:=0) (s:=0) (by simp) (by simp; omega)
  obtain ⟨v,_,vl,ve⟩ := tail_hit g (i:=1) (s:=0) (by simp) (by simp; omega)
  obtain ⟨w,_,wl,we⟩ := tail_hit g (i:=2) (s:=0) (by simp) (by simp; omega)
  simp only [per_cons0,per_consS,Nat.zero_add,Nat.add_zero] at ul ue vl ve wl we
  refine at_most_two core thin hn (prefix_good g)
    (u:=u) (v:=v) (w:=w) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) ?_ ?_ ?_ <;> rintro rfl <;> omega

theorem append_inactive (good : Pack a n) (late : ∀ r ∈ t, n < r) : Pack (a++t) n := by
  obtain ⟨f,g⟩ := good
  refine ⟨f,fun i hi s hs => ?_⟩
  by_cases lt : i < a.length
  · rw [per_append _ lt] at hs ⊢
    exact g _ lt _ hs
  rw [per_right _ (by omega)] at hs
  rw [List.length_append] at hi
  have := late _ (per_mem (by omega : i-a.length < t.length))
  omega

def capped (m : ℕ) : Team → ℕ
  | [] => m
  | r::_ => min m (r-1)

def multi (b p q : ℕ) (t : Team) : ℕ :=
  max (capped (p+b-1) t) (min (p+2*b-1) (q-1))

theorem multi_high (core : Central a b) (thin : Thin a b) (hn : 4 ≤ n)
    (good : Pack (a++p::q::t) n) (pq : p ≤ q) : n ≤ multi b p q t := by
  have last := upper core good
  by_cases qn : q ≤ n
  · obtain ⟨f,g⟩ := good
    have h := two_active core thin hn g qn
    refine le_trans ?_ (le_max_left _ _)
    cases t with
    | nil => simp [capped]; omega
    | cons r t =>
      have hi := third_inactive core thin hn g (by omega) qn
      simp only [capped]
      omega
  · exact le_trans (by omega) (le_max_right _ _)

theorem multi_lifetime (core : Central a b) (thin : Thin a b)
    (anchors : ∀ n, 11 ≤ n → Anchors a b n) (hb : 0 < b) (hb' : b ≤ 2)
    (hp : 12 ≤ p) (ord : Sorted (p::q::t)) :
    Lifetime (a++p::q::t) (multi b p q t) := by
  have pq := (List.pairwise_cons.mp ord).1 q (by simp)
  have qt := (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).1
  let m := multi b p q t
  have l : 11 ≤ m := by unfold m multi; omega
  have h := anchors m l
  refine ⟨?_,fun bad => ?_⟩
  · change Pack (a++p::q::t) m
    by_cases qn : q ≤ m
    · have e : m ≤ capped (p+b-1) t := by
        unfold m multi at *
        omega
      have split : m < p+b ∧ ∀ r ∈ t, m < r := by
        cases t with
        | nil => simp [capped] at e; simp; omega
        | cons r t =>
          simp only [capped] at e
          have := qt r (by simp)
          have lo := (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).2
          refine ⟨by omega,fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl|hz
          · omega
          · have := (List.pairwise_cons.mp lo).1 z hz
            omega
      have good := separate h (by omega : b ≤ p) (by omega) hb pq split.1
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        append_inactive good split.2
    · have cap : capped (p+b-1) t ≤ p+b-1 := by cases t <;> simp [capped]
      have bound : m < p+2*b := by unfold m multi; omega
      have good := both h (by omega : b ≤ p) (by omega) hb bound
      have late : ∀ z ∈ q::t, m < z := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · omega
        · have := qt z hz; omega
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        append_inactive good late
  · have := multi_high core thin (by omega : 4 ≤ m+1) bad pq
    exact Nat.not_succ_le_self m this

#print axioms multi_lifetime
end Packing.Rims
