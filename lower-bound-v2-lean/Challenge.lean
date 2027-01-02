module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Granville–Lumley Constant `C_{108a}` Lower Bound Challenge

This file defines the primorial `primorial`, interval coprime count `coprimeCount`,
maximum count `maxCoprimeCount`, mean count `meanCoprimeCount`, normalised ratio
`normalisedMax`, and the Granville–Lumley constant
`granvilleLumleyCPlus = limsup_{p → ∞, p prime} M_{p#}(p²) / μ_{p#}(p²)`,
and states the target lower bound
`GranvilleLumley.granville_lumley_c_plus_ge`:
`(54099837727421 : ℝ) / (50000000000000 : ℝ) ≤ granvilleLumleyCPlus`.
-/

public section

namespace GranvilleLumley

open Filter Finset

/-- The primorial `p# = ∏_{ℓ ≤ p, ℓ prime} ℓ`. -/
def primorial (p : ℕ) : ℕ :=
  ∏ q ∈ (Finset.range (p + 1)).filter Nat.Prime, q

/-- The number of integers in `[x, x + y]` coprime to `N`. -/
def coprimeCount (N : ℕ) (x : ℤ) (y : ℕ) : ℕ :=
  ((Finset.Icc x (x + (y : ℤ))).filter (fun n => Int.gcd n N = 1)).card

/-- The maximum number of integers coprime to `N` in any interval `[x, x + y]`. -/
noncomputable def maxCoprimeCount (N y : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ x : ℤ, c = coprimeCount N x y}

/-- The mean number of integers coprime to `N` in an interval of length `y` (containing `y + 1` integers). -/
noncomputable def meanCoprimeCount (N y : ℕ) : ℝ :=
  ((y + 1 : ℕ) : ℝ) * (Nat.totient N : ℝ) / (N : ℝ)

/-- The normalised maximum count `M_{p#}(p²) / μ_{p#}(p²)`. -/
noncomputable def normalisedMax (p : ℕ) : ℝ :=
  (maxCoprimeCount (primorial p) (p ^ 2) : ℝ) / meanCoprimeCount (primorial p) (p ^ 2)

/-- The Granville–Lumley constant `c₊ = σ⁺(2) = limsup_{p → ∞} M_{p#}(p²) / μ_{p#}(p²)`. -/
noncomputable def granvilleLumleyCPlus : ℝ :=
  Filter.limsup normalisedMax (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime})

/-- Main lower bound for the Granville–Lumley constant `C_{108a} = c₊`. -/
theorem granville_lumley_c_plus_ge :
    (54099837727421 : ℝ) / (50000000000000 : ℝ) ≤ granvilleLumleyCPlus := by
  sorry

end GranvilleLumley
