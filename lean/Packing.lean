import Packing.Scale
import Packing.Envelope
import Packing.Compression
import Packing.Periodic
import Packing.BandRule

/-!
Main statements and dependency report for **Finite horizons in pinwheel packing**.
All local proofs are included. There are no scheduling assumptions.
-/
namespace Packing

variable {a c : Team} {m p n : ℕ}

theorem density_theorem (pos : Positive a) (low : D a ≤ 5/6) : Bilateral a := by
  apply bilateral_iff.mpr
  by_contra bad
  obtain ⟨L,life⟩ := lifetime_exists pos bad
  have h := (universal_survival pos life).1
  unfold excess at h
  linarith

theorem sharp_examples (p : ℕ) (hp : 3 ≤ p) :
    Positive [2,3,p] ∧ D [2,3,p] = 5/6 + rate p ∧ ¬ Bilateral [2,3,p] := by
  refine ⟨by simp [Positive]; omega,?_,fun h => no23 p (h.forever _)⟩
  norm_num [D,rate]
  ring

theorem bilateral_classification (pos : Positive a) (ord : Sorted a) (budget : P a ≤ H) :
    ¬ Bilateral a ↔ Listed a := by
  rw [bilateral_iff,classification pos ord budget]

namespace Compression

theorem bilateral_compression (step : 2 ≤ m) :
    Bilateral (sat m c) ↔ Bilateral (quotient m c) := by
  rw [bilateral_iff,bilateral_iff,perpetual step]

theorem effective (step : 2 ≤ m) (n : ℕ) :
    Pack (sat m c) n ↔ Pack (quotient m c) (quotient m c).prod ∨
      ∃ t ∈ candidates m c (quotient m c).prod, n ≤ t := by
  by_cases long : Pack (quotient m c) (quotient m c).prod
  · exact iff_of_true ((perpetual step).mpr (product_cutoff.mp long) n) (.inl long)
  rw [or_iff_right long]
  exact compression step long n

end Compression

#print axioms Compression.word_maximum
#print axioms Compression.finite_max
#print axioms Compression.bilateral_compression
#print axioms Compression.divisible_lifetime
#print axioms Compression.effective
#print axioms product_cycle
#print axioms bilateral_iff
#print axioms density_theorem
#print axioms sharp_examples
#print axioms threshold
#print axioms window_cases
#print axioms exact_threshold
#print axioms exact_cases
#print axioms survival
#print axioms universal_survival
#print axioms sharp_near
#print axioms sharp_global
#print axioms bilateral_classification
#print axioms classified_lifetime
#print axioms every_window
#print axioms rectangle_iff
#print axioms critical_extra
#print axioms critical_prefix
#print axioms band_rule

#print axioms Compression.Scale.profile_bound
#print axioms Compression.Scale.normalized
#print axioms Compression.Scale.affine

end Packing
