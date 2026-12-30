import Packing.Demand

/-!
The potential removes the last (smallest) demand. Rational folding
preserves an extra restriction: a demand greater than twice the minimum
must still be a reciprocal integer. Only the last two tasks are folded.
-/
namespace Packing

def H : ℚ := 211/252
def P (a : Team) : ℚ := D a.dropLast

@[simp] theorem P_last (a : Team) (p : ℕ) : P (a++[p]) = D a := by
  simp [P]

namespace Rational

def potential (d : Jobs) : ℚ := d.dropLast.sum
def Ordered (d : Jobs) : Prop := d.Pairwise (· ≥ ·)
def Original (x : ℚ) : Prop := ∃ p : ℕ, 0 < p ∧ x = rate p
def Restricted (d : Jobs) : Prop := ∀ x ∈ d, Original x ∨ ∀ y ∈ d, x ≤ 2*y

structure Shape (b : Jobs) (top : ℚ) (d : Jobs) : Prop where
  pos : ∀ x ∈ d, 0 < x
  ord : Ordered d
  budget : potential d ≤ H
  old : Restricted d
  form : ∃ t, d = b ++ t ∧ ∀ x ∈ t, x ≤ top

def BaseCase (b : Jobs) (top : ℚ) (k : ℕ) : Prop :=
  ∀ d, Shape b top d → d.length = k → Sched d

variable {a : Team} {b d t : Jobs} {x y top : ℚ} {i j k : ℕ}

theorem Ordered.le (ord : Ordered d) (ij : i ≤ j) (hj : j < d.length) :
    demand d j ≤ demand d i := by
  rcases ij.eq_or_lt with rfl|lt
  · exact le_rfl
  have hi : i < d.length := by omega
  rw [demand_get hi,demand_get hj]
  exact List.pairwise_iff_getElem.mp ord i j hi hj lt

theorem ordered_rates (pos : Positive a) (ord : Sorted a) : Ordered (a.map rate) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  simp only [List.length_map] at hi hj
  rw [←demand_get (by simpa : i < (a.map rate).length),
      ←demand_get (by simpa : j < (a.map rate).length),demand_rate hi,demand_rate hj]
  exact rate_anti (pos _ (per_mem hi)) (sorted_le ord ij.le hj)

theorem shape_rates (pos : Positive a) (ord : Sorted a) (cost : P a ≤ H)
    (frm : ∃ t, a.map rate = b ++ t ∧ ∀ x ∈ t, x ≤ top) : Shape b top (a.map rate) := by
  refine ⟨?_,ordered_rates pos ord,?_,?_,frm⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact rate_pos (pos p hp)
  · simpa only [P,D,potential,List.map_dropLast] using cost
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact Or.inl ⟨p,pos p hp,rfl⟩

theorem sum_lower (low : ∀ z ∈ d, x ≤ z) : (d.length:ℚ) * x ≤ d.sum := by
  induction d with
  | nil => simp
  | cons z t ih =>
    have l := low z (by simp)
    have q := ih (fun v hv => low v (List.mem_cons_of_mem _ hv))
    simp only [List.length_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
    linarith

theorem minus_lower (ne : d ≠ []) (low : ∀ z ∈ d, x ≤ z) :
    potential d + x ≤ d.sum := by
  have add : d.dropLast.sum + d.getLast ne = d.sum := by
    simpa using congrArg List.sum (List.dropLast_append_getLast ne)
  unfold potential
  linarith [low _ (List.getLast_mem ne)]

def reorder (d : Jobs) := d.mergeSort (fun a b => decide (a ≥ b))

theorem reorder_perm (d : Jobs) : (reorder d).Perm d := List.mergeSort_perm _ _
theorem ordered_reorder (d : Jobs) : Ordered (reorder d) := by
  unfold reorder Ordered
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
    (le:=fun a b : ℚ => decide (a ≥ b))
    (by simp; intros; exact le_trans (by assumption) (by assumption))
    (by simp; intros; exact le_total _ _) d

theorem two_last (h : 2 ≤ t.length) : ∃ u x y, t = (u ++ [x]) ++ [y] := by
  have ht : t ≠ [] := by rintro rfl; simp at h
  have hn : t.dropLast ≠ [] := by
    intro z
    have l := List.length_dropLast (xs:=t)
    rw [z,List.length_nil] at l
    omega
  exact ⟨t.dropLast.dropLast,t.dropLast.getLast hn,t.getLast ht,
    by rw [List.dropLast_append_getLast,List.dropLast_append_getLast]⟩

theorem fold_step (small : 21/100 ≤ top) (big : ∀ z ∈ b, top ≤ z)
    (h : Shape b top d) (many : 8 < d.length) (extra : b.length+2 ≤ d.length) :
    ∃ e, Shape b top e ∧ e.length + 1 = d.length ∧ (Sched e → Sched d) := by
  obtain ⟨t,rfl,topT⟩ := h.form
  obtain ⟨u,x,y,rfl⟩ := two_last (t:=t) (by simp only [List.length_append] at extra; omega)
  let v := b ++ u
  have h' : Shape b top ((v++[x])++[y]) := by simpa only [v,List.append_assoc] using h
  have xx : x ∈ (v++[x])++[y] := by simp
  have xp := h'.pos x xx
  have vx : ∀ z ∈ v, x ≤ z := by
    have pair := List.pairwise_append.mp (List.pairwise_append.mp h'.ord).1
    exact fun z hz => pair.2.2 z hz x (by simp)
  have xy : y ≤ x := (List.pairwise_append.mp h'.ord).2.2 x (by simp) y (by simp)
  have budget : v.sum+x ≤ H := by
    simpa [potential,List.dropLast_concat] using h'.budget
  have bound : 2*x ≤ top := by
    have l : (8:ℚ) ≤ (v++[x]).length := by
      have m : 8 ≤ (v++[x]).length := by
        simp only [v,List.length_append,List.length_singleton] at many ⊢
        omega
      exact_mod_cast m
    have each : ∀ z ∈ v++[x], x ≤ z := by
      intro z hz
      simp only [List.mem_append,List.mem_singleton] at hz
      exact hz.elim (vx z) (fun e => e.ge)
    have s := (mul_le_mul_of_nonneg_right l xp.le).trans (sum_lower each)
    simp only [List.sum_append,List.sum_singleton] at s
    unfold H at budget
    linarith
  let w := reorder (u++[2*x])
  let e := b ++ w
  have perm : e.Perm (v++[2*x]) := by
    simpa only [v,e,w,List.append_assoc] using (reorder_perm (u++[2*x])).append_left b
  have shape : ∀ z ∈ e, z ∈ v ∨ z=2*x := by
    intro z hz
    simpa only [List.mem_append,List.mem_singleton] using perm.mem_iff.mp hz
  have low : ∀ z ∈ e, x ≤ z := by
    intro z hz
    rcases shape z hz with h1|rfl
    · exact vx z h1
    · linarith
  have lim : ∀ z ∈ w, z ≤ top := by
    intro z hz
    have hu := (reorder_perm (u++[2*x])).mem_iff.mp hz
    simp only [List.mem_append,List.mem_singleton] at hu
    exact hu.elim (fun hu => topT z (by simp [hu])) (fun h2 => h2.symm ▸ bound)
  have length : e.length+1 = (b++((u++[x])++[y])).length := by
    rw [perm.length_eq]
    simp only [v,List.length_append,List.length_singleton]
    omega
  refine ⟨e,⟨fun z hz => xp.trans_le (low z hz),?_,?_,?_,⟨w,rfl,lim⟩⟩,length,?_⟩
  · have bo := (List.pairwise_append.mp h.ord).1
    exact List.pairwise_append.mpr ⟨bo,ordered_reorder _,
      fun z hz p hp => (lim p hp).trans (big z hz)⟩
  · have ne : e ≠ [] := by intro nil; rw [nil,List.length_nil] at length; omega
    have le := minus_lower ne low
    rw [perm.sum_eq,List.sum_append,List.sum_singleton] at le
    linarith
  · intro z hz
    rcases shape z hz with h1|h2
    · rcases h'.old z (by simp [h1]) with old|new
      · exact .inl old
      · exact .inr (fun p hp => (new x xx).trans
          (mul_le_mul_of_nonneg_left (low p hp) (by norm_num)))
    · exact .inr (fun p hp => h2.trans_le
        (mul_le_mul_of_nonneg_left (low p hp) (by norm_num)))
  · intro sched
    have z := (sched.perm perm).split xy
    simpa only [v,List.append_assoc,List.cons_append,List.nil_append] using z

theorem by_dimension (small : 21/100 ≤ top) (big : ∀ z ∈ b, top ≤ z)
    (hk : 8 ≤ k) (hb : b.length < k) (base : BaseCase b top k)
    (d : Jobs) (h : Shape b top d) (len : k ≤ d.length) : Sched d := by
  induction m : d.length using Nat.strong_induction_on generalizing d with
  | h m ih =>
    by_cases eq : d.length = k
    · exact base d h eq
    obtain ⟨e,he,liftLen,lift⟩ := fold_step small big h (by omega) (by omega)
    exact lift (ih _ (by omega) e he (by omega) rfl)

end Rational
end Packing
