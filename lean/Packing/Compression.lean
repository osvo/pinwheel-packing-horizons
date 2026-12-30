import Packing.Recursion

/-!
Lifting on a regular grid, the perpetual equivalence, existence of the
finite maximum, and the exact scalar identity in the divisible case.
-/
namespace Packing.Compression

variable {a n i j h u v : ℕ} {c : Team} {f : Seq}

def grid (a : ℕ) (c : Team) (f : Seq) (u : ℕ) :=
  if (u+1)%a = 0 then f (u/a) else c.length

theorem grid_steps (l : u < v) (hu : (u+1)%a = 0) (hv : (v+1)%a = 0) :
    u+a ≤ v := by
  have z1 := Nat.div_add_mod (u+1) a
  have z2 := Nat.div_add_mod (v+1) a
  rw [hu,Nat.add_zero] at z1
  rw [hv,Nat.add_zero] at z2
  have z3 : (u+1)/a < (v+1)/a := by
    by_contra! le
    have := Nat.mul_le_mul_left a le
    omega
  have z4 := Nat.mul_le_mul_left a (show (u+1)/a+1 ≤ (v+1)/a from z3)
  rw [Nat.mul_add,Nat.mul_one] at z4
  omega

theorem grid_index (ha : 0 < a) (j : ℕ) :
    ((j+1)*a-1)/a = j ∧ ((j+1)*a-1+1)%a = 0 := by
  have hm : (j+1)*a = j*a+a := Nat.succ_mul j a
  constructor
  · apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ha).mpr (by change (j+1)*a-1 < (j+1)*a; omega))
    · exact (Nat.le_div_iff_mul_le ha).mpr (by omega)
  · rw [show (j+1)*a-1+1 = (j+1)*a by omega,Nat.mul_mod_left]

theorem grid_lift (ha : 2 ≤ a) (hpack : Pack (quotient a c) h) :
    Pack (sat a c) ((h+1)*a-1) := by
  obtain ⟨f,hf⟩ := hpack
  have pa : 0 < a := by omega
  suffices Sparse a c ((h+1)*a-1) (grid a c f) from this.pack
  constructor
  · intro i hi s hs
    let p := per c i
    have hs' : s + p < (h+1)*a := by
      have mul : (h+1)*a = h*a+a := Nat.succ_mul h a
      unfold p; omega
    have b : s/a + p/a ≤ h := by
      have lt : (s/a+p/a)*a < (h+1)*a := by
        rw [Nat.add_mul]
        exact lt_of_le_of_lt (Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)) hs'
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right lt)
    have hit := hf i (by simpa) (s/a)
    rw [per_quotient a hi] at hit
    obtain ⟨j,l,r,e⟩ := hit b
    have sl := (Nat.div_lt_iff_lt_mul pa).mp (show s/a < j+1 by omega)
    have jr := Nat.mul_le_mul_right a (show j+1 ≤ s/a+p/a by exact r)
    rw [Nat.add_mul (s/a) (p/a)] at jr
    have su := jr.trans (Nat.add_le_add (Nat.div_mul_le_self s a) (Nat.div_mul_le_self p a))
    obtain ⟨ind,m⟩ := grid_index pa j
    exact ⟨(j+1)*a-1,by omega,by unfold p at su; omega,by rw [grid,if_pos m,ind,e]⟩
  · intro x y xy _ fx fy
    apply grid_steps xy
    · by_contra bad; simp [grid,bad] at fx
    · by_contra bad; simp [grid,bad] at fy

theorem perpetual (ha : 2 ≤ a) :
    Forever (sat a c) ↔ Forever (quotient a c) := by
  constructor
  · intro h u
    by_contra bad
    have low := tail_nonempty bad
    let n := (u+2)*per c 0+a
    obtain ⟨f,hf⟩ := (long_iff (c:=c) ha (show a ≤ n by unfold n; omega)).mp (h n)
    obtain ⟨k,w,t,l⟩ := hf.layout
    have limit := l.limit ha bad
    have span := (l.span low).trans
      (Nat.mul_le_mul_right _ (show k+1 ≤ u+2 by omega))
    unfold n at span
    omega
  · intro h n
    have h1 := Nat.mul_le_mul_left (n+1) (show 1 ≤ a by omega)
    rw [Nat.mul_one] at h1
    exact (grid_lift ha (h n)).mono (by omega)

theorem finite_max (ha : 2 ≤ a) (hc : Positive c)
    (bad : ¬ Pack (quotient a c) u) :
    ∃ m, IsGreatest {n | Pack (sat a c) n} m ∧ IsGreatest (candidates a c u) m := by
  classical
  have no : ¬ Forever (sat a c) := fun h => bad ((perpetual ha).mp h u)
  have ex : ∃ n, ¬ Pack (sat a c) n := not_forall.mp no
  let t := Nat.find ex
  have ht : ¬ Pack (sat a c) t := Nat.find_spec ex
  have pos : 0 < t := by
    by_contra! z
    apply ht
    apply (short_iff (by omega : t < a)).mpr
    refine ⟨fun _ => 0,fun i hi s hs => ?_⟩
    have := hc _ (per_mem hi)
    omega
  have best : IsGreatest {n | Pack (sat a c) n} (t-1) := by
    refine ⟨not_not.mp (Nat.find_min ex (show t-1 < t by omega)),?_⟩
    intro n hn
    by_contra! gt
    exact ht (Pack.mono hn (by omega))
  exact ⟨t-1,best,(compression_max ha bad _).mp best⟩

theorem block_eq (ha : 2 ≤ a) (h : Sparse a c n f) (hu : u < n) (hv : v < n)
    (fu : f u < c.length) (fv : f v < c.length) (eq : u/a = v/a) : u = v := by
  have pa : 0 < a := by omega
  have a1 := Nat.div_mul_le_self u a
  have a2 := Nat.div_mul_le_self v a
  have a3 := (Nat.div_lt_iff_lt_mul pa).mp (Nat.lt_succ_self (u/a))
  have a4 := (Nat.div_lt_iff_lt_mul pa).mp (Nat.lt_succ_self (v/a))
  rw [Nat.succ_mul] at a3 a4
  rw [eq] at a1 a3
  rcases lt_trichotomy u v with lt|rfl|gt
  · have := h.2 _ _ lt hv fu fv; omega
  · rfl
  · have := h.2 _ _ gt hu fv fu; omega

theorem grid_project (ha : 2 ≤ a) (div : ∀ p ∈ c, a ∣ p)
    (hh : 1 ≤ h) (pack : Pack (sat a c) (h*a)) : Pack (quotient a c) h := by
  have pa : 0 < a := by omega
  have long : a ≤ h*a := by simpa using Nat.mul_le_mul_right a hh
  obtain ⟨f,hf⟩ := (long_iff ha long).mp pack
  have chooseBlock : ∀ j, ∃ z, ∀ u, u < h*a → f u < c.length → u/a = j → z = f u := by
    intro j
    by_cases occupied : ∃ v, v < h*a ∧ f v < c.length ∧ v/a = j
    · obtain ⟨v,hv,fv,vj⟩ := occupied
      refine ⟨f v,fun u hu fu uj => ?_⟩
      rw [block_eq ha hf hu hv fu fv (uj.trans vj.symm)]
    · exact ⟨c.length,fun u hu fu uj => (occupied ⟨u,hu,fu,uj⟩).elim⟩
  choose g hg using chooseBlock
  refine ⟨g,fun i hi s hs => ?_⟩
  rw [length_quotient] at hi
  rw [per_quotient _ hi] at hs ⊢
  have eq := Nat.div_mul_cancel (div _ (per_mem hi))
  have lim := Nat.mul_le_mul_right a hs
  rw [Nat.add_mul,eq] at lim
  obtain ⟨u,l,r,e⟩ := hf.1 i hi (s*a) lim
  refine ⟨u/a,(Nat.le_div_iff_mul_le pa).mpr l,(Nat.div_lt_iff_lt_mul pa).mpr ?_,?_⟩
  · rwa [Nat.add_mul,eq]
  · exact (hg _ u (by omega) (by omega) rfl).trans e

theorem divisible_lifetime (ha : 2 ≤ a) (div : ∀ p ∈ c, a ∣ p)
    (last : Pack (quotient a c) h) (bad : ¬ Pack (quotient a c) (h+1)) :
    IsGreatest {n | Pack (sat a c) n} ((h+1)*a-1) := by
  refine ⟨grid_lift ha last,?_⟩
  intro n hn
  by_contra! gt
  exact bad (grid_project ha div (by omega) (Pack.mono hn (by omega)))

#print axioms perpetual
#print axioms finite_max
#print axioms divisible_lifetime

end Packing.Compression
