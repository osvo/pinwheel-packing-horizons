import Packing.Compression
import Packing.Lifetime

/-!
Change the common period a while keeping all floor quotients and
remainders fixed. The baseline is a*span + ends. The span counts
the unit gaps between real marks. The two edge gaps have slope zero.
-/
namespace Packing.Compression.Scale

variable {a b k i j l r h n ρ : ℕ} {q : Team} {w x d R : Seq}

def periods (q : Team) (R : Seq) (a : ℕ) : Team :=
  List.ofFn (fun i : Fin q.length => a * per q i.val + R i.val)

def team (q : Team) (R : Seq) (a : ℕ) := sat a (periods q R a)

structure Admissible (q : Team) (R : Seq) (ρ a : ℕ) : Prop where
  scale : 2 ≤ a
  digits : ∀ i < q.length, R i ≤ ρ
  small : ρ < a

@[simp] theorem len (q : Team) (R : Seq) (a : ℕ) :
    (periods q R a).length = q.length := by simp [periods]

theorem at_entry (a : ℕ) (R : Seq) (hi : i < q.length) :
    per (periods q R a) i = a * per q i + R i := by
  rw [per_get (by simpa using hi : i < (periods q R a).length)]
  simp [periods]

theorem quot (u : Admissible q R ρ a) : quotient a (periods q R a) = q := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have h : i < (periods q R a).length := by simpa
  have pos := u.scale
  have digit := (u.digits i hj).trans_lt u.small
  rw [←per_get hi,←per_get hj,per_quotient _ h,at_entry _ _ hj,
      Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt digit,zero_add]

theorem positive (u : Admissible q R ρ a) (pos : Positive q) :
    Positive (periods q R a) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
  have iq : i < q.length := by simpa using hi
  rw [←per_get hi,at_entry _ _ iq]
  have hp := pos _ (per_mem iq)
  have ha := u.scale
  exact Nat.add_pos_left (Nat.mul_pos (by omega) hp) _

def span (k j : ℕ) : ℕ := min j k - 1
def ends (k j : ℕ) := base 0 k j
def dist (k l r : ℕ) := span k r - span k l
def edgeGap (k l r : ℕ) := ends k r - ends k l
def coeff (q : Team) (k i l r : ℕ) := per q i - dist k l r
def y (k : ℕ) (x : Seq) (j : ℕ) := ends k j + x j

theorem span_mono (k : ℕ) (h : l ≤ r) : span k l ≤ span k r := by unfold span; omega
theorem ends_mono (k : ℕ) (h : l ≤ r) : ends k l ≤ ends k r := base_le 0 k h

theorem ends_inside (lj : 1 ≤ j) (jk : j ≤ k) : ends k j = 1 := by
  simp [ends,base_inner 0 lj jk]

theorem ends_last (k : ℕ) : ends k (k+1) ≤ 2 := by
  rw [ends,base_last]; split <;> simp

theorem decompose (a k : ℕ) (hj : j ≤ k+1) : base a k j = a * span k j + ends k j := by
  by_cases z : j = 0
  · subst j; simp [base,span,ends]
  by_cases inn : j ≤ k
  · rw [base_inner _ (by omega) inn,ends_inside (by omega) inn]
    simp [span,min_eq_left inn,Nat.add_comm]
  rw [show j=k+1 by omega,ends,base_last,base_last]
  by_cases e : k=0
  · simp [e,span]
  · simp [e,span,Nat.add_comm]

theorem width_eq (a : ℕ) (lr : l ≤ r) (rk : r ≤ k+1) :
    width a k l r = a * dist k l r + edgeGap k l r := by
  rw [width,decompose _ _ rk,decompose _ _ (lr.trans rk),dist,edgeGap,Nat.mul_sub]
  have h := Nat.mul_le_mul_left a (span_mono k lr)
  have p := ends_mono k lr
  omega

theorem valid_entry (u : Admissible q R ρ a)
    (v : Valid a (periods q R a) k w) (hi : i < q.length) (ar : Arc k w i l r) :
    dist k l r ≤ per q i ∧ (dist k l r = per q i → edgeGap k l r ≤ R i) := by
  have h := v.2 i (by simpa) l r ar
  rw [width_eq _ ar.1.le ar.2.1,at_entry _ _ hi] at h
  constructor
  · by_contra! lt
    have b := Nat.mul_le_mul_left a (show per q i + 1 ≤ dist k l r from lt)
    rw [Nat.mul_succ] at b
    have c := (u.digits _ hi).trans_lt u.small
    omega
  · intro e; rw [e] at h; omega

theorem transfer (u : Admissible q R ρ a) (u' : Admissible q R ρ b)
    (v : Valid a (periods q R a) k w) : Valid b (periods q R b) k w := by
  refine ⟨by simpa only [Letters,len] using v.1,?_⟩
  intro i hi l r ar
  rw [len] at hi
  obtain ⟨le,same⟩ := valid_entry u v hi ar
  rw [width_eq _ ar.1.le ar.2.1,at_entry _ _ hi]
  rcases le.eq_or_lt with e|lt
  · rw [e]; exact Nat.add_le_add_left (same e) _
  · have h := Nat.mul_le_mul_left b (show dist k l r + 1 ≤ per q i from lt)
    rw [Nat.mul_succ] at h
    have bd := (ends_mono k ar.2.1).trans (ends_last k)
    have l := u'.scale
    unfold edgeGap
    omega

theorem capacity (u : Admissible q R ρ a) (v : Valid a (periods q R a) k w)
    (hi : i < q.length) (ar : Arc k w i l r) :
    cap a (periods q R a) k i l r + ends k r =
      ends k l + a * coeff q k i l r + R i := by
  have le := (valid_entry u v hi ar).1
  have h := v.2 i (by simpa) l r ar
  rw [cap,at_entry _ _ hi,width_eq _ ar.1.le ar.2.1,coeff,Nat.mul_sub]
  rw [at_entry _ _ hi,width_eq _ ar.1.le ar.2.1] at h
  have diff := Nat.mul_le_mul_left a le
  have e := ends_mono k ar.1.le
  unfold edgeGap at *
  omega

theorem y_mono (f : Feasible a (periods q R a) k w x) (lr : l ≤ r) (rk : r ≤ k+1) :
    y k x l ≤ y k x r :=
  Nat.add_le_add (ends_mono k lr) (f.mono l r lr rk)

theorem y_bound (u : Admissible q R ρ a) (v : Valid a (periods q R a) k w)
    (f : Feasible a (periods q R a) k w x) (hi : i < q.length) (ar : Arc k w i l r) :
    y k x r ≤ y k x l + a * coeff q k i l r + R i := by
  have h := f.fits i (by simpa) l r ar
  have e := capacity u v hi ar
  unfold y
  omega

theorem extent_eq (a k : ℕ) (x : Seq) :
    extent a k x + 1 = a * span k (k+1) + y k x (k+1) := by
  have u := base_positive a k
  have e := decompose a k (le_refl (k+1))
  unfold extent y
  omega

/-! Rounded upper bound with the largest remainder. -/

def rounded (a ρ k : ℕ) (d : Seq) : Seq
  | 0 => 0
  | j+1 => max (rounded a ρ k d j)
      ((y k d (j+1) + a - 1 - (j+1)*ρ) / a)

theorem round_test {m z : ℕ} (ha : 2 ≤ a) :
    (m + a - 1 - j*ρ) / a ≤ z ↔ m ≤ a*z + j*ρ := by
  rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (by omega : 0 < a),Nat.succ_mul,mul_comm z a]
  omega

theorem round_major (ha : 2 ≤ a) (z : d 0 = 0) (j ρ k : ℕ) :
    y k d j ≤ a * rounded a ρ k d j + j*ρ := by
  cases j with
  | zero => simp [y,ends,base,z]
  | succ j =>
    rw [rounded]
    exact (round_test ha).mp (le_max_right _ _)

theorem round_mono (a ρ k : ℕ) (d : Seq) (le : l ≤ r) :
    rounded a ρ k d l ≤ rounded a ρ k d r := by
  induction r, le using Nat.le_induction with
  | base => exact le_rfl
  | succ r _ ih => rw [rounded]; exact ih.trans (le_max_left _ _)

theorem round_bound (u : Admissible q R ρ a) (v : Valid a (periods q R a) k w)
    (f : Feasible a (periods q R a) k w d) (hi : i < q.length) (ar : Arc k w i l r) :
    rounded a ρ k d r ≤ rounded a ρ k d l + coeff q k i l r := by
  have yb := y_bound u v f hi ar
  have start := round_major u.scale f.zero l ρ k
  suffices aux : ∀ j, l ≤ j → j ≤ r →
      rounded a ρ k d j ≤ rounded a ρ k d l + coeff q k i l r from aux _ ar.1.le le_rfl
  intro j lj
  induction j, lj using Nat.le_induction with
  | base => intro; omega
  | succ j lj ih =>
    intro jr
    rw [rounded]
    refine max_le (ih (by omega)) ((round_test u.scale).mpr ?_)
    have m := y_mono f jr ar.2.1
    have ge := Nat.mul_le_mul_right ρ lj
    have le := u.digits i hi
    rw [Nat.mul_add,Nat.succ_mul]
    omega

def reduced (a ρ k : ℕ) (d : Seq) (j : ℕ) := span k j + rounded a ρ k d j

theorem reduced_gap (u : Admissible q R ρ a) (v : Valid a (periods q R a) k w)
    (f : Feasible a (periods q R a) k w d) (hi : i < q.length) (ar : Arc k w i l r) :
    reduced a ρ k d r ≤ reduced a ρ k d l + per q i := by
  have bound := round_bound u v f hi ar
  have le := (valid_entry u v hi ar).1
  have m := span_mono k ar.1.le
  unfold reduced
  unfold coeff dist at bound
  unfold dist at le
  omega

/-- The end gaps can collapse. Only marks strictly between the two
sentinels are recorded in the projected word. -/
theorem project {t : Seq} (start : t 0 = 0) (stop : h < t (k+1))
    (ord : ∀ l r, l ≤ r → r ≤ k+1 → t l ≤ t r)
    (strict : ∀ l r, 1 ≤ l → l < r → r ≤ k → t l < t r)
    (gap : ∀ i < q.length, ∀ l r, Arc k w i l r → t r ≤ t l + per q i) : Pack q h := by
  classical
  let P := fun u j => 1 ≤ j ∧ j ≤ k ∧ t j = u+1
  let g := fun u => if z : ∃ j, P u j then w (Classical.choose z) else q.length
  have spec : ∀ u j, P u j → g u = w j := by
    intro u j hj
    have z : ∃ j, P u j := ⟨j,hj⟩
    dsimp only [g]
    rw [dif_pos z]
    have pick := Classical.choose_spec z
    have eq : Classical.choose z = j := by
      dsimp [P] at pick hj
      rcases lt_trichotomy (Classical.choose z) j with lt|eq|gt
      · have := strict _ _ pick.1 lt hj.2.1; omega
      · exact eq
      · have := strict _ _ hj.1 gt pick.2.1; omega
    rw [eq]
  refine ⟨g,fun i hi s hs => ?_⟩
  have ex : ∃ j, s < t j := ⟨k+1,by omega⟩
  let j := Nat.find ex
  have lt : s < t j := Nat.find_spec ex
  have pos : 1 ≤ j := by
    by_contra! z
    rw [show j=0 by omega,start] at lt
    omega
  have le : j ≤ k+1 := Nat.find_min' ex (show s < t (k+1) by omega)
  obtain ⟨l,r,ar,hl,hr⟩ := cross w i pos le
  have tl : t l ≤ s := le_of_not_gt (Nat.find_min ex hl)
  have tr := gap i hi l r ar
  have endr := ar.2.1
  have tr' := ord _ _ hr endr
  have rne : r ≠ k+1 := by intro e; rw [e] at tr; omega
  exact ⟨t r-1,by omega,by omega,(spec _ r ⟨by omega,by omega,by omega⟩).trans
    (ar.2.2.2.1.resolve_left rne)⟩

theorem remainder_bound (u : Admissible q R ρ a) (bad : ¬ Pack q h)
    (v : Valid a (periods q R a) k w) (f : Feasible a (periods q R a) k w d) :
    extent a k d + 1 ≤ a * h + (k+1)*ρ := by
  let t := reduced a ρ k d
  have le : t (k+1) ≤ h := by
    by_contra! large
    refine bad (project (t:=t) (k:=k) (w:=w) rfl large ?_ ?_
      (fun i hi l r ar => reduced_gap u v f hi ar))
    · intro l r lr _
      exact Nat.add_le_add (span_mono k lr) (round_mono _ _ _ _ lr)
    · intro l r low lr rk
      have z := round_mono a ρ k d lr.le
      unfold t reduced span
      omega
  have mul := Nat.mul_le_mul_left a le
  unfold t reduced at mul
  rw [Nat.mul_add] at mul
  rw [extent_eq]
  have := round_major u.scale f.zero (k+1) ρ k
  omega


/-! At each scale a, choose a supporting affine upper bound by following
tight arcs backwards. In a plateau, an arc reaching the right endpoint
can be used directly, discarding the remaining redundant arcs. -/

def Support (q : Team) (R w : Seq) (ρ k j s e : ℕ) : Prop :=
  ∀ b, Admissible q R ρ b → ∀ x, Feasible b (periods q R b) k w x →
    y k x j ≤ b*s + e

theorem tight (u : Admissible q R ρ a) (v : Valid a (periods q R a) k w)
    (rec : Recursion a (periods q R a) k w d) (jk : j ≤ k+1) :
    ∃ t s e, (t = j ∨ t = k+1) ∧ d t = d j ∧ e ≤ j*ρ ∧
      y k d t = a*s+e ∧ Support q R w ρ k t s e := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases jz : j = 0
    · subst j
      refine ⟨0,0,0,.inl rfl,rfl,by simp,by simp [y,ends,base,rec.1],?_⟩
      intro b ub x f
      simp [y,ends,base,f.zero]
    obtain ⟨i,hi,l,r,ar,lj,jr,ev⟩ := (rec.2 j (by omega) jk).1
    have rk := ar.2.1
    obtain ⟨t,s,e,st,de,be,eq,sup⟩ := ih l lj (by omega)
    have bd := (Nat.mul_le_mul_right ρ (show l+1 ≤ j by omega))
    rw [Nat.succ_mul] at bd
    rcases st with st|st <;> subst t
    · have iq : i < q.length := by simpa using hi
      have cap := capacity u v iq ar
      have dig := u.digits i iq
      have mon := rec.feasible.mono j r jr rk
      have fit := rec.feasible.fits i hi l r ar
      have dr : d r = d j := by omega
      have yr : y k d r = a*(s+coeff q k i l r)+(e+R i) := by
        rw [Nat.mul_add]
        unfold y at eq ⊢
        omega
      have bound : Support q R w ρ k r (s+coeff q k i l r) (e+R i) := by
        intro b ub x f
        have lt := sup b ub x f
        have edge := y_bound ub (transfer u ub v) f iq ar
        rw [Nat.mul_add]
        omega
      by_cases endr : r = k+1
      · exact ⟨r,_,_,.inr endr,dr,by omega,yr,bound⟩
      have same : y k d j = y k d r := by
        rw [y,y,ends_inside (by omega) (by omega),ends_inside (by omega) (by omega),dr]
      refine ⟨j,_,_,.inl rfl,rfl,by omega,same.trans yr,?_⟩
      exact fun b ub x f => (y_mono f jr rk).trans (bound b ub x f)
    · have low := rec.feasible.mono l j lj.le jk
      have high := rec.feasible.mono j (k+1) jk le_rfl
      exact ⟨k+1,s,e,.inr rfl,by omega,by omega,eq,sup⟩

theorem supporting_line (u : Admissible q R ρ a) (v : Valid a (periods q R a) k w)
    (rec : Recursion a (periods q R a) k w d) :
    ∃ s e, e ≤ (k+1)*ρ ∧ extent a k d + 1 = a*s+e ∧
      ∀ b, Admissible q R ρ b → ∀ x, Feasible b (periods q R b) k w x →
        extent b k x + 1 ≤ b*s+e := by
  obtain ⟨t,s,e,loc,_,bd,atA,sup⟩ := tight u v rec (le_refl (k+1))
  have ht : t = k+1 := loc.elim id id
  subst t
  refine ⟨span k (k+1)+s,e,bd,?_,?_⟩
  · rw [extent_eq,atA,Nat.mul_add,Nat.add_assoc]
  · intro b ub x f
    rw [extent_eq,Nat.mul_add,Nat.add_assoc]
    exact Nat.add_le_add_left (sup b ub x f) _


/-! The complete profile under dilation. A compatible quotient is positive
and fails first at h. The extremum is over all admissible marked words. -/

structure First (q : Team) (h : ℕ) : Prop where
  pos : Positive q
  hp : 0 < h
  last : Pack q (h-1)
  bad : ¬ Pack q h

variable {m : ℕ}

theorem fails (u : Admissible q R ρ a) (f : First q h) :
    ¬ Pack (quotient a (periods q R a)) h := by rw [quot u]; exact f.bad

theorem finite (u : Admissible q R ρ a) (f : First q h) :
    ∃ n, Lifetime (team q R a) n := by
  obtain ⟨m,hm,_⟩ := finite_max u.scale (positive u f.pos) (fails u f)
  exact ⟨m,lifetime_iff.mpr hm⟩

theorem grid (u : Admissible q R ρ a) (f : First q h)
    (life : Lifetime (team q R a) n) : a*h ≤ n+1 := by
  have hh : Pack (quotient a (periods q R a)) (h-1) := by rw [quot u]; exact f.last
  have good := grid_lift u.scale hh
  rw [Nat.sub_add_cancel f.hp,Nat.mul_comm] at good
  have z : a*h-1 ≤ n := (lifetime_iff.mp life).2 good
  omega

theorem optimum (u : Admissible q R ρ a) (f : First q h)
    (life : Lifetime (team q R a) n) (hn : a ≤ n) :
    ∃ k ≤ h+1, ∃ w d, Valid a (periods q R a) k w ∧
      Recursion a (periods q R a) k w d ∧ n = extent a k d := by
  have mem := ((compression_max u.scale (fails u f) n).mp (lifetime_iff.mp life)).1
  rcases mem with small | best
  · exact (hn.not_gt small.1).elim
  · exact best

theorem profile_bound (u : Admissible q R ρ a) (f : First q h)
    (life : Lifetime (team q R a) n) :
    a*h ≤ n+1 ∧ n+1 ≤ a*h + (h+2)*ρ := by
  refine ⟨grid u f life,?_⟩
  by_cases low : n < a
  · have ge := Nat.mul_le_mul_left a f.hp
    rw [Nat.mul_one] at ge
    omega
  obtain ⟨k,hk,w,d,v,x,e⟩ := optimum u f life (by omega)
  rw [e]
  have h1 := remainder_bound u f.bad v x.feasible
  have h2 := Nat.mul_le_mul_right ρ (show k+1 ≤ h+2 by omega)
  omega

/-- For two scales, a single integer line bounds the lifetime at the
first from above and the lifetime at the second from below. -/
theorem compare (u : Admissible q R ρ a) (v : Admissible q R ρ b)
    (f : First q h) (la : Lifetime (team q R a) n) (lb : Lifetime (team q R b) m) :
    ∃ s e : ℕ, e ≤ (h+2)*ρ ∧ n+1 ≤ a*s+e ∧ b*s+e ≤ m+1 := by
  by_cases low : n < a
  · have ge := Nat.mul_le_mul_left a f.hp
    rw [Nat.mul_one] at ge
    exact ⟨h,0,by omega,by omega,by simpa using grid v f lb⟩
  obtain ⟨k,hk,w,d,va,da,na⟩ := optimum u f la (by omega)
  have vb := transfer u v va
  have non : 0 < (periods q R b).length := tail_nonempty (fails v f)
  obtain ⟨x,db⟩ := recursion_exists b k w non
  obtain ⟨s,e,ed,eq,ub⟩ := supporting_line v vb db
  have good := (db.feasible.layout v.scale vb).pack
  have bound : extent b k x ≤ m := (lifetime_iff.mp lb).2 good
  have cost := ed.trans (Nat.mul_le_mul_right ρ (show k+1 ≤ h+2 by omega))
  exact ⟨s,e,cost,by rw [na]; exact ub a u d da.feasible,by omega⟩

theorem normalized (u : Admissible q R ρ a) (v : Admissible q R ρ b)
    (f : First q h) (la : Lifetime (team q R a) n) (lb : Lifetime (team q R b) m)
    (order : b ≤ a) : (n+1)*b ≤ (m+1)*a := by
  obtain ⟨s,e,_,lo,hi⟩ := compare u v f la lb
  refine (Nat.mul_le_mul_right b lo).trans
    (le_trans ?_ (Nat.mul_le_mul_right a hi))
  rw [Nat.add_mul,Nat.add_mul,show a*s*b=b*s*a by ring]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left e order) _

theorem compare_high (u : Admissible q R ρ a) (v : Admissible q R ρ b)
    (f : First q h) (la : Lifetime (team q R a) n) (lb : Lifetime (team q R b) m)
    (ta : (h+2)*ρ ≤ a) (tb : (h+2)*ρ ≤ b) :
    n+1+b*h ≤ m+1+a*h := by
  obtain ⟨s,e,ed,lo,hi⟩ := compare u v f la lb
  rcases lt_trichotomy s h with lt|eq|gt
  · have le := Nat.mul_le_mul_left a (show s+1 ≤ h from lt)
    rw [Nat.mul_succ] at le
    have g := grid v f lb
    omega
  · subst s; omega
  · have le := Nat.mul_le_mul_left b (show h+1 ≤ s from gt)
    rw [Nat.mul_succ] at le
    have cost := (profile_bound u f la).2
    omega

theorem affine (f : First q h) (digits : ∀ i < q.length, R i ≤ ρ) :
    ∃ e ≤ (h+2)*ρ, ∀ a : ℕ, 2 ≤ a → ρ < a → (h+2)*ρ ≤ a →
      ∃ n, Lifetime (team q R a) n ∧ n+1 = a*h+e := by
  let b := (h+2)*ρ + ρ + 2
  have tb : (h+2)*ρ ≤ b := by unfold b; omega
  have u : Admissible q R ρ b := ⟨by unfold b; omega,digits,by unfold b; omega⟩
  obtain ⟨m,lb⟩ := finite u f
  obtain ⟨gl,gh⟩ := profile_bound u f lb
  refine ⟨m+1-b*h,by omega,?_⟩
  intro a ha sm ta
  have v : Admissible q R ρ a := ⟨ha,digits,sm⟩
  obtain ⟨n,la⟩ := finite v f
  have up := compare_high v u f la lb ta tb
  have down := compare_high u v f lb la tb ta
  exact ⟨n,la,by omega⟩


end Packing.Compression.Scale
