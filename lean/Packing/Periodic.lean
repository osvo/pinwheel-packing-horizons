import Packing.Ages

/-!
A finite packing of length the product of the periods forces a
repeated age vector. Repeat the intervening word in both directions.
This supplies an effective cutoff even for an arbitrary auxiliary list.
-/
namespace Packing

def Bilateral (a : Team) : Prop :=
  ∃ f : ℤ → ℕ, ∀ i < a.length, ∀ s : ℤ, ∃ j : ℕ, j < per a i ∧ f (s+j) = i

def Cycle (a : Team) (d : ℕ) : Prop :=
  0 < d ∧ ∃ w : ℕ → ℕ, ∀ i < a.length, ∀ s : ℕ,
    ∃ j : ℕ, j < per a i ∧ w ((s+j)%d) = i

namespace FiniteState
open Ages

def number : Team → State → ℕ
  | [], _ => 0
  | p::t, r => r 0 + p * number t (fun i => r (i+1))

variable {a : Team} {p d l n : ℕ} {f : ℕ → ℕ} {r u : State}

theorem safe_tail (h : safe (p::a) r = true) :
    safe a (fun i => r (i+1)) = true :=
  safe_iff.mpr fun i hi => safe_iff.mp h (i+1) (by simpa using hi)

theorem bounded (h : safe a r = true) : number a r < a.prod := by
  induction a generalizing r with
  | nil => simp [number]
  | cons p a ih =>
    have head : r 0 < p := safe_iff.mp h 0 (by simp)
    have lim := Nat.mul_le_mul_left p (show number a (fun i => r (i+1)) + 1 ≤ a.prod
      from ih (safe_tail h))
    rw [Nat.mul_succ] at lim
    rw [number,List.prod_cons]
    omega

theorem injective (s : safe a r = true) (t : safe a u = true)
    (e : number a r = number a u) : ∀ i < a.length, r i = u i := by
  induction a generalizing r u with
  | nil => simp
  | cons p a ih =>
    have hr : r 0 < p := safe_iff.mp s 0 (by simp)
    have hu : u 0 < p := safe_iff.mp t 0 (by simp)
    rw [number,number] at e
    have he := congrArg (· % p) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hu] at he
    have e' := Nat.mul_left_cancel (show 0 < p by omega)
      (Nat.add_left_cancel (he ▸ e : u 0 + p * number a (fun i => r (i+1)) =
        u 0 + p * number a (fun i => u (i+1))))
    rintro (_|i) hi
    · exact he
    · exact ih (safe_tail s) (safe_tail t) e' i (by simpa using hi)

open Finset in
theorem repeats (g : Good a a.prod f) :
    ∃ l d, 0 < d ∧ l+d ≤ a.prod ∧ ∀ i < a.length, age f (l+d) i = age f l i := by
  have allSafe := good_safe.mp g
  let idAt := fun j => number a (age f j)
  have maps : Set.MapsTo idAt (↑(range (a.prod+1))) (↑(range a.prod)) := by
    intro i hi
    exact mem_range.mpr (bounded (allSafe i (Nat.le_of_lt_succ (mem_range.mp hi))))
  obtain ⟨x,hx,y,hy,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=range (a.prod+1)) (t:=range a.prod) (by simp) maps
  have xl := mem_range.mp hx
  have yl := mem_range.mp hy
  have eq := injective (allSafe x (by omega)) (allSafe y (by omega)) e
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · exact ⟨x,y-x,by omega,by omega,fun i hi =>
      by rw [Nat.add_sub_of_le h.le]; exact (eq i hi).symm⟩
  · exact ⟨y,x-y,by omega,by omega,fun i hi =>
      by rw [Nat.add_sub_of_le h.le]; exact eq i hi⟩

theorem repeat_cycle (g : Good a n f) (hd : 0 < d) (lim : l+d ≤ n)
    (eq : ∀ i < a.length, age f (l+d) i = age f l i) : Cycle a d := by
  refine ⟨hd,fun j => f (l+j),?_⟩
  intro i hi s
  let z := fun t => age f (l+t%d) i
  have update (t : ℕ) (no : f (l+t%d) ≠ i) : z (t+1) = z t + 1 := by
    have step' : age f (l+t%d+1) i = age f (l+t%d) i + 1 := by
      rw [age]; exact if_neg no
    have td := Nat.mod_lt t hd
    have mod : (t+1)%d = (t%d+1)%d := by rw [Nat.mod_add_mod]
    unfold z
    rw [mod]
    by_cases full : t%d+1 = d
    · rw [full,Nat.mod_self,Nat.add_zero,←eq i hi]
      rwa [show l+d = l+t%d+1 by omega]
    · rw [Nat.mod_eq_of_lt (by omega : t%d+1 < d),←Nat.add_assoc]
      exact step'
  by_contra! no
  have inc (j : ℕ) (hj : j ≤ per a i) : j ≤ z (s+j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [←Nat.add_assoc,update _ (no j hj)]
      exact Nat.succ_le_succ (ih (by omega))
  have small : z (s+per a i) < per a i :=
    safe_iff.mp (good_safe.mp g (l+(s+per a i)%d) (by
      have := Nat.mod_lt (s+per a i) hd
      omega)) _ hi
  exact small.not_ge (inc _ le_rfl)

end FiniteState

variable {a : Team} {d : ℕ}

theorem product_cycle (pack : Pack a a.prod) : ∃ d ≤ a.prod, Cycle a d := by
  obtain ⟨f,g⟩ := pack
  obtain ⟨l,d,hd,lim,e⟩ := FiniteState.repeats g
  exact ⟨d,by omega,FiniteState.repeat_cycle g hd lim e⟩

theorem Cycle.bilateral (c : Cycle a d) : Bilateral a := by
  obtain ⟨hd,w,h⟩ := c
  refine ⟨fun t => w ((t % (d:ℤ)).toNat),fun i hi s => ?_⟩
  have pos : 0 < (d:ℤ) := by exact_mod_cast hd
  have nn := Int.emod_nonneg s pos.ne'
  obtain ⟨j,lt,e⟩ := h i hi (s % (d:ℤ)).toNat
  refine ⟨j,lt,?_⟩
  have eq : ((s+(j:ℤ)) % (d:ℤ)).toNat = ((s%(d:ℤ)).toNat+j)%d := by
    rw [← Int.emod_add_emod s (d:ℤ) (j:ℤ),Int.toNat_emod (by omega) pos.le,
      Int.toNat_add nn (by omega)]
    simp
  exact (congrArg w eq).trans e

theorem Bilateral.forever (inf : Bilateral a) : Forever a := by
  obtain ⟨f,g⟩ := inf
  intro n
  refine ⟨fun t => f (t:ℤ),fun i hi s _ => ?_⟩
  obtain ⟨j,b,e⟩ := g i hi (s:ℤ)
  exact ⟨s+j,by omega,by omega,by simpa using e⟩

theorem bilateral_iff : Bilateral a ↔ Forever a := by
  refine ⟨Bilateral.forever,fun h => ?_⟩
  obtain ⟨d,_,c⟩ := product_cycle (h a.prod)
  exact c.bilateral

theorem product_cutoff : Pack a a.prod ↔ Forever a := by
  refine ⟨fun h => ?_,fun h => h _⟩
  obtain ⟨d,_,c⟩ := product_cycle h
  exact c.bilateral.forever

#print axioms product_cutoff
#print axioms bilateral_iff

end Packing
