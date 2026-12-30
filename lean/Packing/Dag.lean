import Packing.Ages
import Packing.Lifetime

/-!
A DAG of obstructions. A node of height h with lower age vector r is a
certificate that there cannot be h further steps from any current state
dominating r. Terminal nodes already violate a period. A nonterminal
provides an earlier child of smaller height for every label.
-/
namespace Packing.Dag
open Ages FiniteCheck

abbrev Blocks := List ℕ
def entry (d : Blocks) (i : ℕ) := (per d (i / 128) >>> (128*(i%128))) &&&
  340282366920938463463374607431768211455
def height (e : ℕ) := e &&& 255
def state (e : ℕ) : State := fun j => (e >>> (8+5*j)) &&& 31
def link (e c : ℕ) := (e >>> (40+12*c)) &&& 4095

def below (k : ℕ) (r s : State) := all (fun i => decide (r i ≤ s i)) k

def child (a : Team) (d : Blocks) (i c : ℕ) : Bool :=
  let e := entry d i
  let j := link e c
  decide (j < i ∧ height (entry d j) < height e) &&
    below a.length (state (entry d j)) (step (state e) c)

def valid (a : Team) (d : Blocks) (i : ℕ) : Bool :=
  !safe a (state (entry d i)) || all (child a d i) a.length

def check (a : Team) (d : Blocks) (root n : ℕ) : Bool :=
  decide (0 < a.length ∧ height (entry d root) ≤ n) &&
  below a.length (state (entry d root)) zero && all (valid a d) (root+1)

variable {a : Team} {d : Blocks} {i n root : ℕ}

theorem below_sound {r s : State} (h : below a.length r s = true) : Le a r s :=
  fun i hi => of_decide_eq_true (all_spec h i hi)

theorem obstruction (v : all (valid a d) (root+1) = true) (pos : 0 < a.length)
    {f : ℕ → ℕ} (good : Good a n f) (hi : i ≤ root) {t : ℕ}
    (dur : t + height (entry d i) ≤ n) (lb : Le a (state (entry d i)) (age f t)) :
    False := by
  induction i using Nat.strong_induction_on generalizing t with
  | h i ih =>
    have ok := all_spec v i (by omega)
    have existsNow := good_safe.mp good t (by omega)
    have curr : safe a (state (entry d i)) = true :=
      safe_iff.mpr (fun j hj => lt_of_le_of_lt (lb j hj) (safe_iff.mp existsNow j hj))
    rw [valid,curr,Bool.not_true,Bool.false_or] at ok
    let c := min (f t) (a.length-1)
    have e := all_spec ok c (by unfold c; omega)
    simp only [child,Bool.and_eq_true,decide_eq_true_eq] at e
    let j := link (entry d i) c
    have lt : j < i := e.1.1
    have shr : height (entry d j) < height (entry d i) := e.1.2
    refine ih j lt (by omega) (t:=t+1) (by omega) ?_
    intro u hu
    have z := below_sound (a:=a) e.2 u hu
    change state (entry d j) u ≤ step (state (entry d i)) c u at z
    refine z.trans ?_
    have h := lb u hu
    simp only [age,step]
    unfold c
    split <;> split <;> omega

theorem failure (h : check a d root n = true) : ¬ Pack a n := by
  rintro ⟨f,hf⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact obstruction h.2 h.1.1.1 hf le_rfl (t:=0) (by simpa using h.1.1.2)
    (below_sound h.1.2)

theorem exact_length {w : Team} (hr : run a (per a) zero w = true)
    (pos : Positive a) (len : w.length = n) (h : check a d root (n+1) = true) :
    Lifetime a n := by
  refine ⟨?_,failure h⟩
  rw [←len]
  exact ⟨per w,run_good hr pos⟩

#print axioms exact_length
end Packing.Dag
