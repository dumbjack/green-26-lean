module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

@[expose] public section

/-- `𝔽 p n` is the vector space `(Z/pZ)^n`. When `p` is prime, this is $\mathbb{F}_p^n$. -/
abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p

/-- `𝔽₃ n` is the vector space $\mathbb{F}_3^n$. -/
abbrev 𝔽₃ (n : ℕ) := 𝔽 3 n

open Set
open scoped Pointwise

namespace Green26

/-- The standard cube in $\mathbb{F}_p^n$ is the set of points with coordinates in $\{0, 1\}$. -/
def StandardCube {p : ℕ} [Fact p.Prime] (n : ℕ) : Set (𝔽 p n) :=
  {x | ∀ i, x i = 0 ∨ x i = 1}

/-- A cube is the image of $\{0, 1\}^n$ under a linear automorphism. -/
def IsCube {p n : ℕ} [Fact p.Prime] (A : Set (𝔽 p n)) : Prop :=
  ∃ φ : 𝔽 p n ≃ₗ[ZMod p] 𝔽 p n, A = φ '' StandardCube n

/--
Let $A_1, \dots, A_{100}$ be "cubes" in $\mathbb{F}^n_3$.
Is it true that $A_1 + \dots + A_{100} = \mathbb{F}^n_3$?
-/
theorem green_26 :
    ∀ n : ℕ,
      ∀ A : Fin 100 → Set (𝔽₃ n), (∀ i, IsCube (A i)) →
      ∑ i, A i = univ := by
  sorry

/-- [Yu25] has solved the original problem (with 100 replaced by 4) -/
theorem green_26.variants.yu25 :
    ∀ n : ℕ,
    ∀ A : Fin 4 → Set (𝔽₃ n), (∀ i, IsCube (A i)) →
      ∑ i, A i = univ := by
  sorry

end Green26
