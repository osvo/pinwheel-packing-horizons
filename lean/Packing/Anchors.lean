import Packing.Center

/-!
Words with two prescribed spare slots. The word is u, followed by
an arbitrary number of copies of w, followed by v.
-/
namespace Packing.Rims
open Ages

variable {a t : Team} {b n p q : ℕ}

def Anchors (a : Team) (b n : ℕ) : Prop :=
  ∃ f, Good a n f ∧ f (b-1) = a.length ∧ f (n-b) = a.length

theorem anchor_loop {u w v : Team} {r : State} {k : ℕ}
    (pos : Positive a) (first : run a r zero u = true) (again : run a r r w = true)
    (last : run a (per a) r v = true) (bu : b-1 < u.length) (bv : v.length = b)
    (x : per u (b-1) = a.length) (y : per v 0 = a.length)
    (size : u.length + w.length * k + b = n) : Anchors a b n := by
  let h := u ++ copies w k
  have len : h.length+b = n := by simpa [h] using size
  have length : (h++v).length = n := by simpa [bv] using len
  have g := run_good (run_append (run_append first (loop again k)) last) pos
  refine ⟨per (h++v),?_,?_,?_⟩
  · rwa [←length]
  · rw [per_append _ (by simp [h]; omega : b-1 < h.length)]
    exact (per_append _ bu).trans x
  · rw [show n-b = h.length by omega,per_right _ le_rfl,Nat.sub_self]
    exact y

theorem both (h : Anchors a b n) (bp : b ≤ p) (bn : 2*b ≤ n) (hb : 0 < b)
    (limit : n < p+2*b) : Pack (a++[p]) n := by
  obtain ⟨f,hf,l,r⟩ := h
  refine ⟨f,fun i hi s hs => ?_⟩
  by_cases lt : i < a.length
  · rw [per_append _ lt] at hs ⊢
    exact hf i lt s hs
  have e : i = a.length := by simp at hi; omega
  rw [e,per_last] at hs ⊢
  by_cases edge : s ≤ b-1
  · exact ⟨b-1,edge,by omega,l⟩
  · exact ⟨n-b,by omega,by omega,r⟩

theorem separate (h : Anchors a b n) (bp : b ≤ p) (bn : 2*b ≤ n) (hb : 0 < b)
    (order : p ≤ q) (limit : n < p+b) : Pack (a++[p,q]) n := by
  obtain ⟨f,hf,l,r⟩ := h
  let g (j : ℕ) := if j = n-b then a.length+1 else f j
  refine ⟨g,fun i hi s hs => ?_⟩
  by_cases lt : i < a.length
  · rw [per_append _ lt] at hs ⊢
    obtain ⟨j,l,hj,e⟩ := hf i lt s hs
    have ne : j ≠ n-b := by rintro rfl; omega
    exact ⟨j,l,hj,by simp [g,ne,e]⟩
  rw [per_right _ (by omega)] at hs ⊢
  have alt : i = a.length ∨ i = a.length+1 := by simp at hi; omega
  rcases alt with rfl|rfl
  · simp only [Nat.sub_self,per_cons0] at hs ⊢
    exact ⟨b-1,by omega,by omega,by simp [g,show b-1 ≠ n-b by omega,l]⟩
  · rw [Nat.add_sub_cancel_left,per_consS,per_cons0] at hs ⊢
    exact ⟨n-b,by omega,by omega,by simp [g]⟩

theorem anchors23 (hn : 7 ≤ n) : Anchors [2,3] 1 n := by
  have h : (n-7)%2 = 0 ∨ (n-7)%2 = 1 := by omega
  rcases h with e|e
  · apply anchor_loop (u:=[2,0,1,0,1,0]) (w:=[1,0]) (v:=[2])
      (r:=per [0,1]) (k:=(n-7)/2)
    all_goals first | decide +kernel | (simp [Positive] <;> omega)
  · apply anchor_loop (u:=[2,0,1,0,0,1,0]) (w:=[1,0]) (v:=[2])
      (r:=per [0,1]) (k:=(n-7)/2)
    all_goals first | decide +kernel | (simp [Positive] <;> omega)

theorem anchors344 (hn : 11 ≤ n) : Anchors [3,4,4] 2 n := by
  have h : (n-11)%3 = 0 ∨ (n-11)%3 = 1 ∨ (n-11)%3 = 2 := by omega
  rcases h with e|e|e
  · apply anchor_loop (u:=[1,3,0,2,1,0,1,2,0]) (w:=[1,2,0]) (v:=[3,1])
      (r:=per [0,2,1]) (k:=(n-11)/3)
    all_goals first | decide +kernel | (simp [Positive] <;> omega)
  · apply anchor_loop (u:=[1,3,0,2,1,0,0,2,1,0]) (w:=[2,1,0]) (v:=[3,2])
      (r:=per [0,1,2]) (k:=(n-11)/3)
    all_goals first | decide +kernel | (simp [Positive] <;> omega)
  · apply anchor_loop (u:=[1,3,0,2,1,0,2,0,1,2,0]) (w:=[1,2,0]) (v:=[3,1])
      (r:=per [0,2,1]) (k:=(n-11)/3)
    all_goals first | decide +kernel | (simp [Positive] <;> omega)

theorem anchors3479 (hn : 25 ≤ n) : Anchors [3,4,7,9] 5 n := by
  have h : (n-25)%6 = 0 ∨ (n-25)%6 = 1 ∨ (n-25)%6 = 2 ∨ (n-25)%6 = 3 ∨ (n-25)%6 = 4 ∨ (n-25)%6 = 5 := by omega
  rcases h with e|e|e|e|e|e
  · apply anchor_loop (u:=[0,3,0,1,4,0,2,1,0,1,3,0,2,1,0,3,0,1,2,0]) (w:=[1,3,0,1,2,0]) (v:=[4,1,0,0,3])
      (r:=per [0,2,1,4]) (k:=(n-25)/6)
    all_goals first | decide +kernel | (simp [Positive] <;> omega)
  · apply anchor_loop (u:=[0,3,0,1,4,0,2,1,0,0,3,1,0,2,0,1,3,0,1,2,0]) (w:=[1,3,0,1,2,0]) (v:=[4,1,0,0,3])
      (r:=per [0,2,1,4]) (k:=(n-25)/6)
    all_goals first | decide +kernel | (simp [Positive] <;> omega)
  · apply anchor_loop (u:=[0,3,0,1,4,0,2,1,0,0,3,1,0,2,0,1,0,3,0,1,2,0]) (w:=[1,3,0,1,2,0]) (v:=[4,1,0,0,3])
      (r:=per [0,2,1,4]) (k:=(n-25)/6)
    all_goals first | decide +kernel | (simp [Positive] <;> omega)
  · apply anchor_loop (u:=[0,3,0,1,4,0,2,1,0,0,3,1,0,2,0,1,0,1,3,0,2,1,0]) (w:=[1,3,0,2,1,0]) (v:=[4,1,0,2,3])
      (r:=per [0,1,2,4]) (k:=(n-25)/6)
    all_goals first | decide +kernel | (simp [Positive] <;> omega)
  · apply anchor_loop (u:=[0,3,0,1,4,0,2,1,0,0,3,1,0,2,0,1,2,0,3,1,0,1,2,0]) (w:=[3,1,0,1,2,0]) (v:=[4,1,0,3,0])
      (r:=per [0,2,1,5]) (k:=(n-25)/6)
    all_goals first | decide +kernel | (simp [Positive] <;> omega)
  · apply anchor_loop (u:=[0,3,0,1,4,0,2,1,0,3,0,1,2,0,1,3,0,2,1,0,3,0,1,2,0]) (w:=[1,3,0,1,2,0]) (v:=[4,1,0,0,3])
      (r:=per [0,2,1,4]) (k:=(n-25)/6)
    all_goals first | decide +kernel | (simp [Positive] <;> omega)

#print axioms anchors3479
end Packing.Rims
