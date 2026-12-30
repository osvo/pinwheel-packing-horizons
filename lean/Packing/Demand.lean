import Packing.Marks

/-!
Rational task demands for the folding argument. In a word on the natural
numbers every interval of length b has strictly more than b*x - 1 copies
of a task of demand x. A demand 1/p therefore supplies every p-block.
-/
namespace Packing.Rational
open Compression

abbrev Jobs := List ℚ
abbrev Word := ℕ → ℕ
def demand (d : Jobs) (i : ℕ) := (d[i]?).getD 0
def visits (f : Word) (i : ℕ) := count (fun t => decide (f t = i))
def Serves (d : Jobs) (f : Word) : Prop :=
  ∀ i < d.length, ∀ s b : ℕ,
    demand d i * (b:ℚ) + visits f i s < (visits f i (s+b) : ℚ) + 1
def Sched (d : Jobs) : Prop := ∃ f, Serves d f

variable {a : Team} {d e : Jobs} {x y : ℚ} {f g : Word} {i j : ℕ}

theorem demand_get (hi : i < d.length) : demand d i = d[i] := by
  simp [demand,List.getElem?_eq_getElem hi]
theorem demand_mem (hi : i < d.length) : demand d i ∈ d := by
  rw [demand_get hi]
  exact List.getElem_mem hi
@[simp] theorem demand_cons0 (x : ℚ) (d : Jobs) : demand (x::d) 0 = x := rfl
@[simp] theorem demand_consS (x : ℚ) (d : Jobs) (i : ℕ) :
    demand (x::d) (i+1) = demand d i := rfl
theorem demand_append (e : Jobs) (hi : i < d.length) :
    demand (d++e) i = demand d i := by
  rw [demand_get (by simp; omega : i < (d++e).length),List.getElem_append_left hi,demand_get hi]
theorem demand_right (e : Jobs) (hi : d.length ≤ i) :
    demand (d++e) i = demand e (i-d.length) := by
  simp [demand,List.getElem?_append_right hi]
@[simp] theorem demand_last (d : Jobs) (x : ℚ) : demand (d++[x]) d.length = x := by
  rw [demand_right _ le_rfl,Nat.sub_self,demand_cons0]
theorem demand_rate (hi : i < a.length) : demand (a.map rate) i = rate (per a i) := by
  rw [demand_get (by simpa : i < (a.map rate).length),List.getElem_map,per_get hi]

@[simp] theorem visits_zero (f : Word) (i : ℕ) : visits f i 0 = 0 := rfl
theorem visits_succ (f : Word) (i t : ℕ) :
    visits f i (t+1) = visits f i t + if f t = i then 1 else 0 := by
  simp [visits,count]

theorem Sched.forever (pos : Positive a) (s : Sched (a.map rate)) : Forever a := by
  obtain ⟨f,hf⟩ := s
  intro n
  refine ⟨f,fun i hi s _ => ?_⟩
  have h := hf i (by simpa) s (per a i)
  have h0 : (per a i : ℚ) ≠ 0 := by
    exact_mod_cast (pos _ (per_mem hi)).ne'
  rw [demand_rate hi,rate,one_div,inv_mul_cancel₀ h0] at h
  have lt : visits f i s < visits f i (s+per a i) := by
    exact_mod_cast (by linarith : (visits f i s:ℚ) < visits f i (s+per a i))
  unfold visits at lt
  obtain ⟨u,us,ue,b,_⟩ := count_hit le_rfl lt
  exact ⟨u,us,ue,of_decide_eq_true b⟩

theorem relabel (p : d.Perm e) :
    ∃ r : ℕ → ℕ, ∀ j < e.length, ∃ i < d.length, r i = j ∧ demand d i = demand e j := by
  induction p with
  | nil => exact ⟨id,by simp⟩
  | @cons x d e _ ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨fun i => if i=0 then 0 else r (i-1)+1,fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨0,by simp,by simp⟩
    | succ j =>
      obtain ⟨i,hi,rfl,h⟩ := hr j (by simpa using hj)
      exact ⟨i+1,by simpa,by simp [h]⟩
  | swap x y t =>
    refine ⟨fun i => if i=0 then 1 else if i=1 then 0 else i,fun j hj => ?_⟩
    match j with
    | 0 => exact ⟨1,by simp,by simp⟩
    | 1 => exact ⟨0,by simp,by simp⟩
    | j+2 => exact ⟨j+2,by simpa using hj,by simp⟩
  | trans _ _ ih ij =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := ij
    refine ⟨s ∘ r,fun k hk => ?_⟩
    obtain ⟨j,hj,rfl,u⟩ := hs k hk
    obtain ⟨i,hi,rfl,v⟩ := hr j hj
    exact ⟨i,hi,rfl,v.trans u⟩

theorem more (h : ∀ t, f t = i → g t = j) (s b : ℕ) :
    visits f i (s+b) + visits g j s ≤ visits g j (s+b) + visits f i s := by
  induction b with
  | zero => simp [Nat.add_comm]
  | succ b ih =>
    rw [←Nat.add_assoc,visits_succ,visits_succ g]
    have z := h (s+b)
    split_ifs <;> omega

theorem Sched.perm (h : Sched d) (p : d.Perm e) : Sched e := by
  obtain ⟨r,hr⟩ := relabel p
  obtain ⟨f,hf⟩ := h
  refine ⟨r ∘ f,fun j hj s b => ?_⟩
  obtain ⟨i,hi,rfl,eq⟩ := hr j hj
  have q : (visits f i (s+b):ℚ)+visits (r ∘ f) (r i) s ≤
      visits (r ∘ f) (r i) (s+b)+(visits f i s:ℚ) := by
    exact_mod_cast more (f:=f) (g:=r ∘ f) (i:=i) (j:=r i)
      (fun t et => by simp [et]) s b
  rw [←eq]
  linarith [hf i hi s b]

/-- Route consecutive visits of the last task alternately to two children. -/
def splitWord (f : Word) (i t : ℕ) : ℕ :=
  if f t < i then f t else if f t = i then i + visits f i t % 2 else i+2

theorem split_counts (f : Word) (i t : ℕ) :
    2 * visits (splitWord f i) i t = visits f i t + visits f i t % 2 ∧
    2 * visits (splitWord f i) (i+1) t + visits f i t % 2 = visits f i t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [visits_succ,splitWord]
    split_ifs <;> omega

theorem children (f : Word) (i s b : ℕ) (lo : i ≤ j) (hi : j ≤ i+1) :
    visits f i (s+b) + 2*visits (splitWord f i) j s ≤
      2*visits (splitWord f i) j (s+b) + visits f i s + 1 := by
  have u := split_counts f i s
  have v := split_counts f i (s+b)
  rcases (show j=i ∨ j=i+1 by omega) with rfl|rfl <;> omega

theorem Sched.split (h : Sched (d ++ [2*x])) (le : y ≤ x) : Sched (d ++ [x,y]) := by
  obtain ⟨f,hf⟩ := h
  let g := splitWord f d.length
  refine ⟨g,fun i hi s b => ?_⟩
  simp only [List.length_append,List.length_cons,List.length_nil] at hi
  by_cases small : i < d.length
  · have h := hf i (by simp; omega) s b
    rw [demand_append _ small] at h ⊢
    have q : (visits f i (s+b):ℚ)+visits g i s ≤
        visits g i (s+b)+(visits f i s:ℚ) := by
      exact_mod_cast more (f:=f) (g:=g) (i:=i) (j:=i)
        (fun t et => by simp [g,splitWord,et,small]) s b
    linarith
  · have h := hf d.length (by simp) s b
    rw [demand_last] at h
    have dmd : demand (d++[x,y]) i ≤ x := by
      rw [demand_right _ (by omega)]
      rcases (show i-d.length=0 ∨ i-d.length=1 by omega) with e|e
      · rw [e]; exact le_rfl
      · rw [e]; exact le
    have bound := mul_le_mul_of_nonneg_right dmd (Nat.cast_nonneg (α:=ℚ) b)
    have q : (visits f d.length (s+b):ℚ)+2*visits g i s ≤
        2*visits g i (s+b)+(visits f d.length s:ℚ)+1 := by
      exact_mod_cast children (j:=i) f d.length s b (by omega) (by omega)
    linarith

end Packing.Rational
