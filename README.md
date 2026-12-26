# Ben Green's Open Problem #26 (4 Cubes in $\mathbb{F}_3^n$)

Lean 4.36.0 formalization of Ben Green's Open Problem #26 and Yang Yu's 4-cube theorem matching `FormalConjectures/GreensOpenProblems/26.lean` in `google-deepmind/formal-conjectures`:

1. **`Green26.green_26.variants.yu25`**: For every $n \in \mathbb{N}$ and any 4 cubes $A_1, A_2, A_3, A_4 \subseteq \mathbb{F}_3^n$ (images of $\{0,1\}^n$ under linear automorphisms of $\mathbb{F}_3^n$), their Minkowski sum covers the entire space: $A_1 + A_2 + A_3 + A_4 = \mathbb{F}_3^n$ (Yu 2025, `arXiv:2510.01300`).
2. **`Green26.green_26`**: For every $n \in \mathbb{N}$ and any 100 cubes $A_1, \dots, A_{100} \subseteq \mathbb{F}_3^n$, $A_1 + \dots + A_{100} = \mathbb{F}_3^n$.

## Proof Overview

The formalization implements Yang Yu's square-free polynomial algebra method in characteristic 3:

1. **Square-Free Algebra (`SFAlg`)**: Constructs the commutative $R$-algebra $\mathcal{S} = R[X_t : t \in \mathbb{N}]/(X_t^2)$ as a `Finsupp (Finset ℕ) R` together with support-pruning projections, partial derivatives $D_t$, and linear-support analysis.
2. **Elimination & Support Theorems (`theorem_5`, `lemma_6`)**: Proves the characteristic-3 vanishing criterion for products of squared linear forms in $\mathcal{S}$ and the adapted-basis reduction for subspaces of linear forms.
3. **4-Block Nonvanishing (`theorem_7`)**: Establishes by joint induction (statements $A_n$ and $B_n$) that for $4$ linear-automorphism blocks of $n$ linear forms over a characteristic-3 field admitting transcendental extensions (instantiated at $K = \operatorname{Frac}(\mathbb{F}_3[T])$), the product of squares $\prod_{i=1}^n \ell_i^2 \in \mathcal{S}_K$ is nonzero.
4. **Elementary Möbius-Sum Combinatorial Nullstellensatz**: Pulls the nonvanishing square-free coefficient back from $K$ to $\mathbb{F}_3$ and applies an explicit inclusion–exclusion / Möbius-sum identity over $\{0,1\}^{4n}$ to exhibit $x_1, x_2, x_3, x_4 \in \{0,1\}^n$ summing to any target $v \in \mathbb{F}_3^n$.
5. **100-Cube Corollary (`green_26`)**: Follows immediately from `green_26.variants.yu25` since $0 \in A_i$ for every cube $A_i$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` (0 `sorry`, 0 warnings in `Solution.lean`)
- **Axioms**: `propext`, `Classical.choice`, `Quot.sound`

## References

- Y. Yu, *The Permanent Rank of a Matrix (Part Three) Note on the Additive Basis Conjecture*, [arXiv:2510.01300](https://arxiv.org/abs/2510.01300) (2025).
- B. Green, *100 Open Problems*, Problem 26, [open-problems.pdf](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf).
- Author / Maintainer: 洪浩淼 (Hong Haomiao)

## Proof development

Hong Haomiao (洪浩淼) directed the project and maintains this repository. Gemini Neon generated and debugged the Lean proofs. Agents checked the target statements and ran the verification workflow.
