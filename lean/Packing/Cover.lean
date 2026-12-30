import Packing.Ticks

/-!
A tree node supplies a certified calendar. If it fails to cover a
descending demand vector, choose the first violated coordinate.
The penultimate and final demands use the smaller of their cutoffs,
since the last demand is absent from the potential. Children only
handle violations that the upper limits and the budget do not exclude.
-/
namespace Packing.Rational

structure Witness (k : ℕ) where
  cal : Calendar
  checked : cal.checked k = true

structure Limits where
  unit : ℕ
  fixed : List ℕ
  top : ℕ

def Limits.low (g : Limits) (L i : ℕ) :=
  if i < g.fixed.length then 2*per g.fixed i else 2*L+1

def Limits.high (g : Limits) (n R i : ℕ) :=
  let z := if i < g.fixed.length then per g.fixed i else g.top
  if i+1 = n then min z R else z

def trigger (U n : ℕ) (c : Calendar) (i : ℕ) :=
  if i+1 = n then min (edge U c i) (edge U c n) else edge U c i

def repeatEdge (U n : ℕ) (c : Calendar) (i : ℕ) : Bool :=
  decide (0 < i ∧ trigger U n c (i-1) = trigger U n c i)

def raisePrefix (lo : ℕ → ℕ) (i z j : ℕ) := if j ≤ i then max (lo j) z else lo j

inductive Plan (n : ℕ) where
  | node (w : Witness (n+1)) (branches : List (ℕ × Plan n))

def link {α : Type} (i : ℕ) : List (ℕ × α) → Option α
  | [] => none
  | (j,v)::t => if i = j then some v else link i t

def verify {n : ℕ} (g : Limits) (R : ℕ) :
    ℕ → (ℕ → ℕ) → Plan n → Bool
  | 0,_,_ => false
  | fuel+1,lo,.node w bs =>
    FiniteCheck.all (fun i =>
      let z := roundUp g.unit R (trigger g.unit n w.cal i)
      let u := raisePrefix lo i z
      repeatEdge g.unit n w.cal i || decide (2*g.high n R i < z) ||
      heavy g.unit u n ||
      match link i bs with
      | none => false
      | some child => verify g R fuel u child) n

structure Region (g : Limits) (n R : ℕ) (d : Jobs) : Prop where
  unit : 0 < g.unit
  npos : 0 < n
  len : d.length = n+1
  ord : Ordered d
  pot : potential d ≤ H
  high : ∀ i < n, demand d i * g.unit ≤ g.high n R i
  old : ∀ i < n, Original (demand d i) ∨ demand d i * g.unit ≤ 2*(R:ℚ)

variable {g : Limits} {n R U i fuel : ℕ} {c : Calendar}
  {lo : ℕ → ℕ} {d : Jobs} {tree : Plan n}

/-- The first violated coordinate is never a repetition. -/
theorem first_break (reg : Region g n R d) (w : Witness (n+1)) (bad : ¬ Sched d) :
    ∃ i < n, Above g.unit (trigger g.unit n w.cal i) (demand d i) ∧
      repeatEdge g.unit n w.cal i = false := by
  classical
  have checked : w.cal.checked d.length = true := reg.len.symm ▸ w.checked
  have ex : ∃ j < d.length, ¬ w.cal.admits j (demand d j) := by
    by_contra! all
    exact bad (Calendar.sched checked all)
  obtain ⟨j,hj,no⟩ := ex
  have test : w.cal.test j = true := by
    rw [Calendar.checked,Bool.and_eq_true] at checked
    exact FiniteCheck.all_spec checked.2 j hj
  rw [Calendar.test,Bool.and_eq_true,decide_eq_true_eq] at test
  have raw := outside reg.unit test.1.1 no
  have len := reg.len
  have ex' : ∃ i, i < n ∧ Above g.unit (trigger g.unit n w.cal i) (demand d i) := by
    by_cases lt : j < n
    · refine ⟨j,lt,?_⟩
      rw [trigger]
      split
      · exact Above.min (.inl raw)
      · exact raw
    · have np := reg.npos
      have eq : j = n := by omega
      subst j
      refine ⟨n-1,by omega,?_⟩
      rw [trigger,if_pos (by omega : n-1+1=n)]
      exact Above.min (.inr (raw.mono (reg.ord.le (by omega) hj)))
  let i := Nat.find ex'
  obtain ⟨hi,brk⟩ := (show i < n ∧
    Above g.unit (trigger g.unit n w.cal i) (demand d i) from Nat.find_spec ex')
  refine ⟨i,hi,brk,?_⟩
  rw [repeatEdge,decide_eq_false_iff_not]
  rintro ⟨pos,eq⟩
  apply Nat.find_min ex' (show i-1<i by omega)
  rw [eq]
  exact ⟨by omega,brk.mono (reg.ord.le (by omega) (by omega))⟩

theorem Lower.raise (h : Lower g.unit lo d n) (reg : Region g n R d)
    (lt : i < n) {z : ℕ} (hit : Above g.unit z (demand d i)) :
    Lower g.unit (raisePrefix lo i z) d n := by
  intro j hj
  unfold raisePrefix
  split
  · exact (h _ hj).max (hit.mono (reg.ord.le (by assumption) (lt.trans (by rw [reg.len]; omega))))
  · exact h j hj

theorem verify_sound (reg : Region g n R d) (h : Lower g.unit lo d n)
    (ok : verify g R fuel lo tree = true) : Sched d := by
  induction fuel generalizing tree lo with
  | zero => simp [verify] at ok
  | succ fuel ih =>
    cases tree with
    | node w bs =>
      by_contra bad
      obtain ⟨i,lt,hit,fresh⟩ := first_break reg w bad
      have z := round_sound hit (reg.old i lt)
      have hi := z.cut (reg.high _ lt)
      have h' := h.raise reg lt z
      have cheap := light reg.pot (by rw [reg.len]; omega) h'
      rw [verify] at ok
      have v := FiniteCheck.all_spec ok i lt
      simp only [fresh,decide_eq_false (not_lt_of_ge hi),cheap,Bool.false_or] at v
      cases eq : link i bs with
      | none => simp [eq] at v
      | some child =>
        rw [eq] at v
        exact bad (ih h' (tree:=child) v)

end Packing.Rational
