module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Order.LiminfLimsup

@[expose] public section

/-!
# Challenge Statement for `C_108a` (Granville–Lumley Constant `c_+ = σ^+(2) ≥ 10819963 / 10000000`)

Formalizes the primorial sieving maximum `M_N(y)`, the mean count `μ_N(y) = (y + 1) φ(N) / N`,
and the Granville–Lumley constant `C_108a = c_+ = σ^+(2) = limsup_{p → ∞} M_{p#}(p^2) / μ_{p#}(p^2)`,
and states the lower bound `C_108a ≥ 10819963 / 10000000 = 1.0819963`.
-/

namespace GranvilleLumley

/-- Number of integers in `[x, x + y]` coprime to `N`. -/
def windowCoprimeCount (N : ℕ) (x : ℤ) (y : ℕ) : ℕ :=
  ((Finset.Icc x (x + y)).filter (fun n : ℤ => Nat.Coprime n.natAbs N)).card

/-- Largest number `M_N(y)` of integers coprime to `N` in any integer interval `[x, x + y]`. -/
noncomputable def maxCoprimeCount (N y : ℕ) : ℕ :=
  sSup (Set.range (fun x : ℤ => windowCoprimeCount N x y))

/-- Mean number `μ_N(y) = (y + 1) φ(N) / N` of integers coprime to `N` in `[x, x + y]`. -/
noncomputable def meanCoprimeCount (N y : ℕ) : ℝ :=
  ((y + 1 : ℕ) : ℝ) * ((Nat.totient N : ℝ) / (N : ℝ))

/-- Normalized maximum `M_{p#}(p^2) / μ_{p#}(p^2)` for primorial `N = p#`. -/
noncomputable def normalizedMax (p : ℕ) : ℝ :=
  (maxCoprimeCount (primorial p) (p ^ 2) : ℝ) /
    meanCoprimeCount (primorial p) (p ^ 2)

/-- Filter along primes tending to infinity. -/
def primeAtTop : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}

/-- The Granville–Lumley constant `C_108a = c_+ = σ^+(2) = limsup_{p → ∞} M_{p#}(p^2) / μ_{p#}(p^2)`. -/
noncomputable def C_108a : EReal :=
  Filter.limsup (fun p : ℕ => (normalizedMax p : EReal)) primeAtTop

/-- Principal theorem for `C_108a`:
1. `((10819963 / 10000000 : ℝ) : EReal) ≤ C_108a`,
2. For all sufficiently large primes `p`, there exists `x : ℤ` such that
   `(10819963 / 10000000 : ℝ) * μ_{p#}(p^2) ≤ windowCoprimeCount (p#) x (p^2)`. -/
theorem c108a_lower_bound :
    ((10819963 / 10000000 : ℝ) : EReal) ≤ C_108a ∧
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p.Prime →
      ∃ x : ℤ,
        (10819963 / 10000000 : ℝ) * meanCoprimeCount (primorial p) (p ^ 2) ≤
          (windowCoprimeCount (primorial p) x (p ^ 2) : ℝ) := by
  sorry

end GranvilleLumley
