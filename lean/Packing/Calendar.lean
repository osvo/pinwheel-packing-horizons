import Packing.Demand
import Packing.Words

/-!
A certificate for rational rates. Each task comes with a numerator u,
a positive denominator v, an endpoint flag and an initial balance.
Starting at that balance, add u per day and subtract v on a visit,
clipping negative values to zero. If a full cycle returns no higher and
the balance stays below v (at most v for an open endpoint), the word
meets every interval obligation at the stated rates.
-/
namespace Packing.Rational

structure Calendar where
  length : ℕ
  code : ℕ
  nums : ℕ
  dens : ℕ
  flags : ℕ
  start : ℕ

namespace Calendar

def field (c i : ℕ) : ℕ := (c >>> (12*i)) &&& 4095
def num (c : Calendar) (i : ℕ) := field c.nums i
def den (c : Calendar) (i : ℕ) := field c.dens i
def flag (c : Calendar) (i : ℕ) := (c.flags >>> i) &&& 1
def init (c : Calendar) (i : ℕ) := field c.start i

/-- Days in the code are packed in reverse order. -/
def slot (c : Calendar) (j : ℕ) := (c.code >>> (4*j)) &&& 15
def play (c : Calendar) (t : ℕ) := c.slot (c.length - t%c.length - 1)
def next (c : Calendar) (i z label : ℕ) :=
  z + c.num i - if label = i then c.den i else 0

def run (c : Calendar) (i : ℕ) : ℕ → ℕ → Bool
  | 0,z => decide (z ≤ c.init i)
  | j+1,z => decide (z < c.den i + c.flag i) && c.run i j (c.next i z (c.slot j))

def test (c : Calendar) (i : ℕ) :=
  decide (0 < c.den i ∧ c.flag i ≤ 1) && c.run i c.length (c.init i)

def checked (c : Calendar) (k : ℕ) : Bool :=
  decide (0 < c.length) && FiniteCheck.all c.test k

def admits (c : Calendar) (i : ℕ) (x : ℚ) : Prop :=
  x * (c.den i : ℚ) ≤ c.num i ∧ (c.flag i ≠ 0 → x * (c.den i : ℚ) < c.num i)

def balance (c : Calendar) (i : ℕ) : ℕ → ℕ
  | 0 => c.init i
  | t+1 => c.next i (c.balance i t) (c.play t)

variable {c : Calendar} {k i t : ℕ} {d : Jobs}

theorem balance_run (len : 0 < c.length) (test : c.test i = true) (t : ℕ) :
    ∃ z, c.balance i t ≤ z ∧ c.run i (c.length - t % c.length) z = true := by
  rw [Calendar.test,Bool.and_eq_true] at test
  have start : c.run i c.length (c.init i) = true := test.2
  induction t with
  | zero => exact ⟨c.init i,le_rfl,by simpa using start⟩
  | succ t ih =>
    obtain ⟨z,le,hr⟩ := ih
    have tm := Nat.mod_lt t len
    rw [show c.length-t%c.length = (c.length-t%c.length-1)+1 by omega,
      run,Bool.and_eq_true] at hr
    let y := c.next i z (c.play t)
    have rest : c.run i (c.length-t%c.length-1) y = true := hr.2
    have bound : c.balance i (t+1) ≤ y := by
      rw [balance]
      dsimp only [y,next]
      omega
    have mod : (t+1)%c.length = (t%c.length+1)%c.length := by
      rw [Nat.mod_add_mod]
    by_cases wrap : t%c.length+1 = c.length
    · rw [mod,wrap,Nat.mod_self,Nat.sub_zero]
      rw [show c.length-t%c.length-1=0 by omega,run,decide_eq_true_eq] at rest
      exact ⟨c.init i,bound.trans rest,start⟩
    · rw [mod,Nat.mod_eq_of_lt (by omega : t%c.length+1<c.length)]
      exact ⟨y,bound,by rwa [show c.length-(t%c.length+1)=c.length-t%c.length-1 by omega]⟩

theorem balance_bound (len : 0 < c.length) (test : c.test i = true) (t : ℕ) :
    c.balance i t < c.den i + c.flag i := by
  obtain ⟨z,le,hr⟩ := balance_run len test t
  have tm := Nat.mod_lt t len
  rw [show c.length-t%c.length=(c.length-t%c.length-1)+1 by omega,run,Bool.and_eq_true] at hr
  exact lt_of_le_of_lt le (of_decide_eq_true hr.1)

theorem interval (c : Calendar) (i s b : ℕ) :
    c.balance i s + c.num i*b + c.den i * visits c.play i s ≤
      c.balance i (s+b) + c.den i * visits c.play i (s+b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [←Nat.add_assoc,visits_succ,balance,Nat.mul_succ,Nat.mul_add]
    unfold next
    split <;> simp only [Nat.mul_zero,Nat.mul_one] <;> omega

theorem sufficient (len : 0 < c.length) (test : c.test i = true) {x : ℚ}
    (allowed : c.admits i x) (s b : ℕ) :
    x * (b:ℚ) + visits c.play i s < (visits c.play i (s+b):ℚ) + 1 := by
  by_cases bz : b = 0
  · simp [bz]
  have bound := balance_bound len test (s+b)
  rw [Calendar.test,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨vp,fl⟩ := test.1
  have step := c.interval i s b
  have vp' : (0:ℚ) < c.den i := by exact_mod_cast vp
  apply (mul_lt_mul_iff_right₀ vp').mp
  have q : (c.num i:ℚ)*b + (c.den i:ℚ)*visits c.play i s ≤
      (c.den i:ℚ) + (c.den i:ℚ)*visits c.play i (s+b) := by
    exact_mod_cast (by omega : c.num i*b + c.den i * visits c.play i s ≤
      c.den i + c.den i*visits c.play i (s+b))
  by_cases closed : c.flag i = 0
  · have strict : (c.num i:ℚ)*b + (c.den i:ℚ)*visits c.play i s <
        (c.den i:ℚ) + (c.den i:ℚ)*visits c.play i (s+b) := by
      exact_mod_cast (by omega : c.num i*b + c.den i*visits c.play i s <
        c.den i+c.den i*visits c.play i (s+b))
    have h := mul_le_mul_of_nonneg_right allowed.1 (Nat.cast_nonneg (α:=ℚ) b)
    linarith only [strict,h]
  · have h := mul_lt_mul_of_pos_right (allowed.2 closed)
      (by exact_mod_cast Nat.pos_of_ne_zero bz : (0:ℚ) < b)
    linarith only [q,h]

theorem sched (ok : c.checked d.length = true)
    (cap : ∀ i < d.length, c.admits i (demand d i)) : Sched d := by
  rw [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨c.play,fun i hi => sufficient ok.1 (FiniteCheck.all_spec ok.2 i hi) (cap i hi)⟩

end Calendar
end Packing.Rational
