import Packing.Words

/-!
Ages of tasks. The forward checker rejects every forbidden suffix.
A separate bounded search is used to rule out the small exceptional words.
-/
namespace Packing.Ages
open FiniteCheck

abbrev State := ℕ → ℕ
def zero : State := fun _ => 0
def step (r : State) (c : ℕ) : State := fun i => if c = i then 0 else r i + 1
def age (f : ℕ → ℕ) : ℕ → State
  | 0 => zero
  | t+1 => step (age f t) (f t)

def safe (a : Team) (r : State) : Bool :=
  all (fun i => decide (r i < per a i)) a.length

def Le (a : Team) (r u : State) : Prop := ∀ i < a.length, r i ≤ u i

theorem all_intro {k : ℕ} {g : ℕ → Bool} (h : ∀ i < k, g i = true) : all g k = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [all,Bool.and_eq_true]
    exact ⟨h k (by omega), ih (fun i hi => h i (by omega))⟩

theorem safe_iff {a : Team} {r : State} :
    safe a r = true ↔ ∀ i < a.length, r i < per a i :=
  ⟨fun h i hi => of_decide_eq_true (all_spec h i hi),
   fun h => all_intro (fun i hi => decide_eq_true (h i hi))⟩

theorem step_mono {a : Team} {r s : State} (le : Le a r s) (c : ℕ) :
    Le a (step r c) (step s c) := by
  intro i hi
  have l := le _ hi
  simp [step]
  split <;> omega

theorem age_le (f : ℕ → ℕ) (i t : ℕ) : age f t i ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => simp [age,step]; split <;> omega

theorem age_hit {f : ℕ → ℕ} {i s t : ℕ} (lt : s < t) (e : f s = i) :
    age f t i < t-s := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [age,step]
    by_cases eq : f t = i
    · rw [if_pos eq]; omega
    · rw [if_neg eq]
      have st : s < t := by
        have : s ≠ t := by intro h; exact eq (h ▸ e)
        omega
      have := ih st
      omega

theorem age_absent {f : ℕ → ℕ} {i s d : ℕ}
    (no : ∀ t, s ≤ t → t < s+d → f t ≠ i) : d ≤ age f (s+d) i := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    have h := ih (fun t l u => no t l (by omega))
    rw [←Nat.add_assoc,age]
    simp only [step,if_neg (no (s+d) (by omega) (by omega))]
    omega

theorem good_safe {a : Team} {f : ℕ → ℕ} {n : ℕ} :
    Good a n f ↔ ∀ t ≤ n, safe a (age f t) = true := by
  constructor
  · intro h t ht
    apply safe_iff.mpr
    intro i hi
    by_cases enough : per a i ≤ t
    · obtain ⟨u,lu,ru,e⟩ := h i hi (t-per a i) (by omega)
      have v := age_hit (show u < t by omega) e
      omega
    · have := age_le f i t
      omega
  · intro h i hi s hs
    have lt := safe_iff.mp (h _ hs) i hi
    by_contra! contra
    have le := age_absent contra
    omega

def run (a : Team) (endBound : State) : State → Team → Bool
  | r, [] => all (fun i => decide (r i ≤ endBound i)) a.length
  | r, c::w => safe a (step r c) && run a endBound (step r c) w

variable {a u v w : Team} {p q r e : State}

theorem run_mono (h : run a e r w = true) (le : Le a p r) : run a e p w = true := by
  induction w generalizing r p with
  | nil =>
    apply all_intro
    intro i hi
    exact decide_eq_true ((le i hi).trans (of_decide_eq_true (all_spec h i hi)))
  | cons c w ih =>
    rw [run,Bool.and_eq_true] at h ⊢
    have st := step_mono le c
    exact ⟨safe_iff.mpr (fun i hi => lt_of_le_of_lt (st _ hi) (safe_iff.mp h.1 i hi)),
      ih h.2 st⟩

theorem run_append (hu : run a q p u = true) (hv : run a e q v = true) :
    run a e p (u ++ v) = true := by
  induction u generalizing p with
  | nil =>
    exact run_mono hv (fun i hi => of_decide_eq_true (all_spec hu i hi))
  | cons c u ih =>
    rw [run,Bool.and_eq_true] at hu
    rw [List.cons_append,run,Bool.and_eq_true]
    exact ⟨hu.1, ih hu.2⟩

def copies (w : Team) : ℕ → Team
  | 0 => []
  | k+1 => w ++ copies w k

@[simp] theorem copies_length (w : Team) (k : ℕ) :
    (copies w k).length = w.length * k := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp [copies,ih,Nat.mul_succ,Nat.add_comm]

theorem loop (hw : run a p p w = true) (k : ℕ) : run a p p (copies w k) = true := by
  induction k with
  | zero => exact all_intro (fun i _ => decide_eq_true le_rfl)
  | succ k ih => exact run_append hw ih

theorem safe_run {f : ℕ → ℕ} {s : ℕ} (h : run a e (age f s) w = true)
    (start : safe a (age f s) = true)
    (word : ∀ j < w.length, f (s+j) = per w j) :
    ∀ t, s ≤ t → t ≤ s+w.length → safe a (age f t) = true := by
  induction w generalizing s with
  | nil =>
    intro t l u
    simp at u
    rwa [show t = s by omega]
  | cons c w ih =>
    rw [run,Bool.and_eq_true] at h
    have eq : f s = c := by simpa using word 0 (by simp)
    have next : age f (s+1) = step (age f s) c := by rw [age,eq]
    rw [←next] at h
    intro t lt endT
    rcases Nat.eq_or_lt_of_le lt with rfl | lt
    · exact start
    · apply ih h.2 h.1 _ t (by omega) (by simp at endT; omega)
      intro j hj
      rw [show s+1+j = s+(j+1) by omega,word _ (by simp [hj]),per_consS]

theorem run_good (h : run a e zero w = true) (pos : Positive a) :
    Good a w.length (per w) := by
  apply good_safe.mpr
  have z : safe a (age (per w) 0) = true :=
    safe_iff.mpr fun _ hi => pos _ (per_mem hi)
  exact fun t ht => safe_run h z (by simp) t (by omega) (by omega)

def possible (a : Team) : ℕ → State → Bool
  | 0, _ => true
  | n+1, r => (List.range (a.length+1)).any fun c =>
       safe a (step r c) && possible a n (step r c)

theorem possible_of_good {n : ℕ} {f : ℕ → ℕ} (h : Good a n f) :
    possible a n zero = true := by
  have aux (m s : ℕ) (limit : s+m ≤ n) (r : State) (le : Le a r (age f s)) :
      possible a m r = true := by
    induction m generalizing s r with
    | zero => rfl
    | succ m ih =>
      let c := min (f s) a.length
      have next : Le a (step r c) (age f (s+1)) := by
        intro i hi
        have d := le i hi
        have eq : c = i ↔ f s = i := by unfold c; omega
        simp only [age,step,eq]
        split <;> omega
      rw [possible,List.any_eq_true]
      refine ⟨c,List.mem_range.mpr (by unfold c; omega),?_⟩
      rw [Bool.and_eq_true]
      exact ⟨safe_iff.mpr (fun i hi => lt_of_le_of_lt (next _ hi)
        (safe_iff.mp (good_safe.mp h (s+1) (by omega)) i hi)),
        ih _ (by omega) _ next⟩
  exact aux n 0 (by omega) zero (fun i hi => le_rfl)

theorem failure {n : ℕ} (h : possible a n zero = false) : ¬ Pack a n := by
  rintro ⟨f,hf⟩
  have := possible_of_good hf
  simp_all

end Packing.Ages

