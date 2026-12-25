module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-- `𝔽 p n` is the vector space `(Z/pZ)^n`. When `p` is prime, this is $\mathbb{F}_p^n$. -/
abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p

/-- `𝔽₃ n` is the vector space $\mathbb{F}_3^n$. -/
abbrev 𝔽₃ (n : ℕ) := 𝔽 3 n

open Set BigOperators
open scoped Pointwise

namespace Green26

attribute [-instance] ZMod.instField DFinsupp.instEquivLikeLinearEquiv

/-- The standard cube in $\mathbb{F}_p^n$ is the set of points with coordinates in $\{0, 1\}$. -/
def StandardCube {p : ℕ} [Fact p.Prime] (n : ℕ) : Set (𝔽 p n) :=
  {x | ∀ i, x i = 0 ∨ x i = 1}

/-- A cube is the image of $\{0, 1\}^n$ under a linear automorphism. -/
def IsCube {p n : ℕ} [Fact p.Prime] (A : Set (𝔽 p n)) : Prop :=
  ∃ φ : 𝔽 p n ≃ₗ[ZMod p] 𝔽 p n, A = φ '' StandardCube n

/-! ### Section 1: The square-free commutative algebra `SFAlg K` -/

/-- The quotient algebra $K[x_0, x_1, \dots] / \langle x_0^2, x_1^2, \dots \rangle$,
represented as finitely supported functions from square-free monomials (`Finset ℕ`) to `K`. -/
@[ext]
structure SFAlg (K : Type*) [Field K] where
  toFinsupp : Finset ℕ →₀ K

namespace SFAlg

noncomputable section

variable {K : Type*} [Field K]

def single (S : Finset ℕ) (a : K) : SFAlg K := ⟨Finsupp.single S a⟩
def coeff (f : SFAlg K) (S : Finset ℕ) : K := f.toFinsupp S
def support (f : SFAlg K) : Finset (Finset ℕ) := f.toFinsupp.support

@[simp] lemma toFinsupp_single (S : Finset ℕ) (a : K) :
    (single S a).toFinsupp = Finsupp.single S a := rfl

lemma coeff_ext {f g : SFAlg K} (h : ∀ S, f.coeff S = g.coeff S) : f = g := by
  ext S; exact h S

instance : Zero (SFAlg K) := ⟨⟨0⟩⟩
instance : Add (SFAlg K) := ⟨fun f g => ⟨f.toFinsupp + g.toFinsupp⟩⟩
instance : Neg (SFAlg K) := ⟨fun f => ⟨-f.toFinsupp⟩⟩
instance : Sub (SFAlg K) := ⟨fun f g => ⟨f.toFinsupp - g.toFinsupp⟩⟩
instance : SMul ℕ (SFAlg K) := ⟨fun n f => ⟨n • f.toFinsupp⟩⟩
instance : SMul ℤ (SFAlg K) := ⟨fun n f => ⟨n • f.toFinsupp⟩⟩
instance : SMul K (SFAlg K) := ⟨fun c f => ⟨c • f.toFinsupp⟩⟩

@[simp] lemma toFinsupp_zero : (0 : SFAlg K).toFinsupp = 0 := rfl
@[simp] lemma toFinsupp_add (f g : SFAlg K) : (f + g).toFinsupp = f.toFinsupp + g.toFinsupp := rfl
@[simp] lemma toFinsupp_neg (f : SFAlg K) : (-f).toFinsupp = -f.toFinsupp := rfl
@[simp] lemma toFinsupp_sub (f g : SFAlg K) : (f - g).toFinsupp = f.toFinsupp - g.toFinsupp := rfl
@[simp] lemma toFinsupp_smul (c : K) (f : SFAlg K) : (c • f).toFinsupp = c • f.toFinsupp := rfl

@[simp] lemma coeff_zero (S : Finset ℕ) : (0 : SFAlg K).coeff S = 0 := rfl
@[simp] lemma coeff_add (f g : SFAlg K) (S : Finset ℕ) : (f + g).coeff S = f.coeff S + g.coeff S := rfl
@[simp] lemma coeff_neg (f : SFAlg K) (S : Finset ℕ) : (-f).coeff S = -f.coeff S := rfl
@[simp] lemma coeff_sub (f g : SFAlg K) (S : Finset ℕ) : (f - g).coeff S = f.coeff S - g.coeff S := rfl
@[simp] lemma coeff_smul (c : K) (f : SFAlg K) (S : Finset ℕ) : (c • f).coeff S = c * f.coeff S := rfl
@[simp] lemma coeff_single (S T : Finset ℕ) (a : K) :
    (single S a).coeff T = if S = T then a else 0 := by
  simp [coeff, single, Finsupp.single_apply]

@[simp] lemma single_zero (S : Finset ℕ) : (single S (0 : K)) = 0 := by
  ext T; simp [single]

@[simp] lemma single_add (S : Finset ℕ) (a b : K) :
    single S (a + b) = single S a + single S b := by
  ext T; simp [single, Finsupp.single_add]

@[simp] lemma smul_single (c : K) (S : Finset ℕ) (a : K) :
    c • single S a = single S (c * a) := by
  ext T; simp [single, Finsupp.smul_single]

instance : AddCommGroup (SFAlg K) where
  add_assoc a b c := by ext S; exact add_assoc _ _ _
  zero_add a := by ext S; exact zero_add _
  add_zero a := by ext S; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by ext S; change (0 • a.toFinsupp) S = 0; simp
  nsmul_succ n a := by ext S; change ((n + 1) • a.toFinsupp) S = (n • a.toFinsupp) S + a.toFinsupp S; simp [succ_nsmul]
  zsmul := (· • ·)
  zsmul_zero' a := by ext S; change ((0 : ℤ) • a.toFinsupp) S = 0; simp
  zsmul_succ' n a := by ext S; change ((Int.ofNat n.succ) • a.toFinsupp) S = ((Int.ofNat n) • a.toFinsupp) S + a.toFinsupp S; simp [add_one_zsmul]
  zsmul_neg' n a := by ext S; change (Int.negSucc n • a.toFinsupp) S = -(((n : ℤ) + 1) • a.toFinsupp) S; simp [negSucc_zsmul]
  neg_add_cancel a := by ext S; exact neg_add_cancel _
  add_comm a b := by ext S; exact add_comm _ _
  sub_eq_add_neg a b := by ext S; exact sub_eq_add_neg _ _

instance : Module K (SFAlg K) where
  one_smul a := by ext S; exact one_mul _
  mul_smul c d a := by ext S; exact mul_assoc _ _ _
  smul_zero c := by ext S; exact mul_zero _
  smul_add c a b := by ext S; exact mul_add _ _ _
  add_smul c d a := by ext S; exact add_mul _ _ _
  zero_smul a := by ext S; exact zero_mul _

lemma induction_linear {P : SFAlg K → Prop} (h0 : P 0)
    (hadd : ∀ f g, P f → P g → P (f + g))
    (hsingle : ∀ S a, P (single S a)) (f : SFAlg K) : P f := by
  rcases f with ⟨f⟩
  induction f using Finsupp.induction_linear with
  | zero => exact h0
  | add f g hf hg => exact hadd ⟨f⟩ ⟨g⟩ hf hg
  | single S a => exact hsingle S a

/-- Square-free multiplication: `single S a * single T b = single (S ∪ T) (a * b)` if `Disjoint S T`, else `0`. -/
noncomputable def mulAux (f g : SFAlg K) : SFAlg K :=
  ⟨f.toFinsupp.sum fun S a => g.toFinsupp.sum fun T b =>
    if Disjoint S T then Finsupp.single (S ∪ T) (a * b) else 0⟩

noncomputable instance : Mul (SFAlg K) := ⟨mulAux⟩
noncomputable instance : One (SFAlg K) := ⟨single ∅ 1⟩

lemma one_def : (1 : SFAlg K) = single ∅ 1 := rfl

lemma single_mul_single (S T : Finset ℕ) (a b : K) :
    single S a * single T b = if Disjoint S T then single (S ∪ T) (a * b) else 0 := by
  classical
  change (⟨(Finsupp.single S a).sum fun S' a' => (Finsupp.single T b).sum fun T' b' =>
    if Disjoint S' T' then Finsupp.single (S' ∪ T') (a' * b') else 0⟩ : SFAlg K) = _
  rw [Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_single_index (by simp)]
  split_ifs <;> rfl

lemma zero_mul' (f : SFAlg K) : (0 : SFAlg K) * f = 0 := by
  change (⟨(0 : Finset ℕ →₀ K).sum _⟩ : SFAlg K) = ⟨0⟩
  simp

lemma mul_zero' (f : SFAlg K) : f * (0 : SFAlg K) = 0 := by
  change (⟨f.toFinsupp.sum fun S a => (0 : Finset ℕ →₀ K).sum _⟩ : SFAlg K) = ⟨0⟩
  congr 1; simp

lemma add_mul' (f g h : SFAlg K) : (f + g) * h = f * h + g * h := by
  classical
  change (⟨(f.toFinsupp + g.toFinsupp).sum _⟩ : SFAlg K) = _
  rw [Finsupp.sum_add_index']
  · rfl
  · intro S; simp
  · intro S a b
    have h1 : ∀ (T : Finset ℕ) (c : K),
        (if Disjoint S T then Finsupp.single (S ∪ T) ((a + b) * c) else 0) =
        (if Disjoint S T then Finsupp.single (S ∪ T) (a * c) else 0) +
        (if Disjoint S T then Finsupp.single (S ∪ T) (b * c) else 0) := by
      intro T c; split_ifs <;> simp [add_mul, Finsupp.single_add]
    simp_rw [h1]
    rw [Finsupp.sum_add]

lemma mul_add' (f g h : SFAlg K) : f * (g + h) = f * g + f * h := by
  classical
  change (⟨f.toFinsupp.sum fun S a => (g.toFinsupp + h.toFinsupp).sum _⟩ : SFAlg K) = _
  have hinner : ∀ S a,
      ((g.toFinsupp + h.toFinsupp).sum fun T b =>
        if Disjoint S T then Finsupp.single (S ∪ T) (a * b) else 0) =
      (g.toFinsupp.sum fun T b =>
        if Disjoint S T then Finsupp.single (S ∪ T) (a * b) else 0) +
      (h.toFinsupp.sum fun T b =>
        if Disjoint S T then Finsupp.single (S ∪ T) (a * b) else 0) := by
    intro S a
    rw [Finsupp.sum_add_index']
    · intro T; simp
    · intro T b c; split_ifs <;> simp [mul_add, Finsupp.single_add]
  simp_rw [hinner]
  rw [Finsupp.sum_add]
  rfl

lemma mul_comm' (f g : SFAlg K) : f * g = g * f := by
  induction f using induction_linear with
  | h0 => rw [zero_mul', mul_zero']
  | hadd f₁ f₂ h₁ h₂ => rw [add_mul', mul_add', h₁, h₂]
  | hsingle S a =>
    induction g using induction_linear with
    | h0 => rw [mul_zero', zero_mul']
    | hadd g₁ g₂ h₁ h₂ => rw [mul_add', add_mul', h₁, h₂]
    | hsingle T b =>
      rw [single_mul_single, single_mul_single]
      by_cases h : Disjoint S T
      · rw [ite_eq_left h, ite_eq_left h.symm, Finset.union_comm, mul_comm]
      · have h' : ¬ Disjoint T S := fun hd => h hd.symm
        rw [ite_eq_right h, ite_eq_right h']

lemma mul_assoc' (f g h : SFAlg K) : f * g * h = f * (g * h) := by
  induction f using induction_linear with
  | h0 => simp [zero_mul']
  | hadd f₁ f₂ h₁ h₂ => simp only [add_mul', h₁, h₂]
  | hsingle S a =>
    induction g using induction_linear with
    | h0 => simp [zero_mul', mul_zero']
    | hadd g₁ g₂ h₁ h₂ => simp only [mul_add', add_mul', h₁, h₂]
    | hsingle T b =>
      induction h using induction_linear with
      | h0 => simp [mul_zero']
      | hadd h₁ h₂ ih₁ ih₂ => simp only [mul_add', ih₁, ih₂]
      | hsingle U c =>
        rw [single_mul_single, single_mul_single]
        split_ifs with hST hTU
        · rw [single_mul_single, single_mul_single]
          have h1 : Disjoint (S ∪ T) U ↔ Disjoint S (T ∪ U) := by
            simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
            exact ⟨fun ⟨hSU, hTU'⟩ => ⟨hST, hSU⟩, fun ⟨_, hSU⟩ => ⟨hSU, hTU⟩⟩
          by_cases hd : Disjoint (S ∪ T) U
          · rw [ite_eq_left hd, ite_eq_left (h1.mp hd), Finset.union_assoc, mul_assoc]
          · rw [ite_eq_right hd, ite_eq_right (mt h1.mpr hd)]
        · rw [single_mul_single, mul_zero']
          have hnot : ¬ Disjoint (S ∪ T) U := fun hd =>
            hTU (Finset.disjoint_union_left.mp hd).2
          rw [ite_eq_right hnot]
        · rw [zero_mul', single_mul_single]
          have hnot : ¬ Disjoint S (T ∪ U) := fun hd =>
            hST (Finset.disjoint_union_right.mp hd).1
          rw [ite_eq_right hnot]
        · rw [zero_mul', mul_zero']

lemma one_mul' (f : SFAlg K) : (1 : SFAlg K) * f = f := by
  induction f using induction_linear with
  | h0 => exact mul_zero' 1
  | hadd f₁ f₂ h₁ h₂ => rw [mul_add', h₁, h₂]
  | hsingle S a =>
    rw [one_def, single_mul_single]
    simp

lemma mul_one' (f : SFAlg K) : f * (1 : SFAlg K) = f := by
  rw [mul_comm', one_mul']

noncomputable instance : CommRing (SFAlg K) where
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  left_distrib := mul_add'
  right_distrib := add_mul'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  mul_comm := mul_comm'

lemma smul_mul_assoc' (c : K) (f g : SFAlg K) : (c • f) * g = c • (f * g) := by
  induction f using induction_linear with
  | h0 => simp
  | hadd f₁ f₂ h₁ h₂ => simp [smul_add, add_mul, h₁, h₂]
  | hsingle S a =>
    induction g using induction_linear with
    | h0 => simp
    | hadd g₁ g₂ h₁ h₂ => rw [mul_add, mul_add, smul_add, h₁, h₂]
    | hsingle T b =>
      rw [smul_single, single_mul_single, single_mul_single]
      split_ifs <;> simp [smul_single, mul_assoc]

noncomputable instance : IsScalarTower K (SFAlg K) (SFAlg K) where
  smul_assoc := smul_mul_assoc'

noncomputable instance : SMulCommClass K (SFAlg K) (SFAlg K) where
  smul_comm c f g := by
    change c • (f * g) = f * (c • g)
    rw [mul_comm f (c • g), smul_mul_assoc', mul_comm g f]

noncomputable instance : Algebra K (SFAlg K) :=
  Algebra.ofModule smul_mul_assoc' (fun c f g => by rw [mul_comm, smul_mul_assoc', mul_comm])

lemma algebraMap_eq (c : K) : algebraMap K (SFAlg K) c = single ∅ c := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, smul_single, mul_one]

/-- The generator variable $x_i$ in `SFAlg K`. -/
def X (i : ℕ) : SFAlg K := single {i} 1

@[simp] lemma X_mul_X (i : ℕ) : (X i : SFAlg K) * X i = 0 := by
  rw [X, single_mul_single]
  simp

lemma support_zero : (0 : SFAlg K).support = ∅ := Finsupp.support_zero

lemma mem_support_iff {f : SFAlg K} {S : Finset ℕ} : S ∈ f.support ↔ f.coeff S ≠ 0 :=
  Finsupp.mem_support_iff

lemma support_add_subset (f g : SFAlg K) : (f + g).support ⊆ f.support ∪ g.support :=
  Finsupp.support_add

lemma support_smul_subset (c : K) (f : SFAlg K) : (c • f).support ⊆ f.support :=
  Finsupp.support_smul

lemma support_single_subset (S : Finset ℕ) (a : K) : (single S a).support ⊆ {S} :=
  Finsupp.support_single_subset

lemma support_single_of_ne_zero (S : Finset ℕ) {a : K} (ha : a ≠ 0) :
    (single S a).support = {S} :=
  Finsupp.support_single S ha

lemma eq_sum_single (f : SFAlg K) : f = ∑ S ∈ f.support, single S (f.coeff S) := by
  ext T
  change f.toFinsupp T = (∑ S ∈ f.toFinsupp.support, single S (f.toFinsupp S)).toFinsupp T
  have hsum : ∀ (s : Finset (Finset ℕ)) (g : Finset ℕ → SFAlg K),
      (∑ S ∈ s, g S).toFinsupp = ∑ S ∈ s, (g S).toFinsupp := by
    intro s g
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toFinsupp_add, ih]
  rw [hsum]
  exact congrArg (fun h => h T) (Finsupp.sum_single f.toFinsupp).symm

lemma sum_coeff {ι : Type*} (s : Finset ι) (g : ι → SFAlg K) (T : Finset ℕ) :
    (∑ i ∈ s, g i).coeff T = ∑ i ∈ s, (g i).coeff T := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

lemma coeff_mul (f g : SFAlg K) (U : Finset ℕ) :
    (f * g).coeff U = ∑ S ∈ f.support, ∑ T ∈ g.support,
      if Disjoint S T ∧ S ∪ T = U then f.coeff S * g.coeff T else 0 := by
  classical
  conv_lhs => rw [eq_sum_single f, eq_sum_single g]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, single_mul_single]
  rw [sum_coeff]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [sum_coeff]
  refine Finset.sum_congr rfl fun T _ => ?_
  split_ifs with h1 h2 h3
  · rw [coeff_single, ite_eq_left h2.2]
  · rw [coeff_single, ite_eq_right (fun heq => h2 ⟨h1, heq⟩)]
  · exfalso; exact h1 h3.1
  · simp

/-- `IsHomog k f` means `f` is homogeneous of degree `k` (every monomial in its support has size `k`). -/
def IsHomog (k : ℕ) (f : SFAlg K) : Prop :=
  ∀ S ∈ f.support, S.card = k

lemma isHomog_zero (k : ℕ) : IsHomog k (0 : SFAlg K) := by
  intro S hS; simp [support_zero] at hS

lemma isHomog_one : IsHomog 0 (1 : SFAlg K) := by
  intro S hS
  have := support_single_subset (∅ : Finset ℕ) (1 : K) hS
  rw [Finset.mem_singleton] at this
  simp [this]

lemma isHomog_X (i : ℕ) : IsHomog 1 (X i : SFAlg K) := by
  intro S hS
  have := support_single_subset {i} (1 : K) hS
  rw [Finset.mem_singleton] at this
  simp [this]

lemma isHomog_single {S : Finset ℕ} {a : K} {k : ℕ} (h : S.card = k) :
    IsHomog k (single S a) := by
  intro T hT
  have := support_single_subset S a hT
  rw [Finset.mem_singleton] at this
  rw [this, h]

lemma isHomog_add {k : ℕ} {f g : SFAlg K} (hf : IsHomog k f) (hg : IsHomog k g) :
    IsHomog k (f + g) := by
  intro S hS
  rcases Finset.mem_union.mp (support_add_subset f g hS) with h1 | h2
  · exact hf S h1
  · exact hg S h2

lemma isHomog_neg {k : ℕ} {f : SFAlg K} (hf : IsHomog k f) : IsHomog k (-f) := by
  intro S hS
  apply hf S
  rw [mem_support_iff] at hS ⊢
  simpa using hS

lemma isHomog_sub {k : ℕ} {f g : SFAlg K} (hf : IsHomog k f) (hg : IsHomog k g) :
    IsHomog k (f - g) := by
  rw [sub_eq_add_neg]; exact isHomog_add hf (isHomog_neg hg)

lemma isHomog_smul {k : ℕ} (c : K) {f : SFAlg K} (hf : IsHomog k f) : IsHomog k (c • f) :=
  fun S hS => hf S (support_smul_subset c f hS)

lemma isHomog_sum {ι : Type*} {k : ℕ} (s : Finset ι) (g : ι → SFAlg K)
    (hg : ∀ i ∈ s, IsHomog k (g i)) : IsHomog k (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isHomog_zero k
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHomog_add (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma isHomog_mul {k l : ℕ} {f g : SFAlg K} (hf : IsHomog k f) (hg : IsHomog l g) :
    IsHomog (k + l) (f * g) := by
  intro U hU
  rw [mem_support_iff, coeff_mul] at hU
  have ⟨S, hS, hS'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hU
  have ⟨T, hT, hT'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS'
  have hcond : Disjoint S T ∧ S ∪ T = U := by
    by_contra hc
    exact hT' (ite_eq_right hc)
  rw [← hcond.2, Finset.card_union_of_disjoint hcond.1, hf S hS, hg T hT]

lemma isHomog_pow {k : ℕ} {f : SFAlg K} (hf : IsHomog k f) (m : ℕ) :
    IsHomog (m * k) (f ^ m) := by
  induction m with
  | zero => simpa using isHomog_one
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact isHomog_mul ih hf

lemma isHomog_zero_iff {f : SFAlg K} : IsHomog 0 f ↔ ∃ c : K, f = c • (1 : SFAlg K) := by
  constructor
  · intro hf
    refine ⟨f.coeff ∅, ?_⟩
    apply coeff_ext; intro S
    rw [coeff_smul, one_def, coeff_single]
    by_cases hS : S = ∅
    · subst hS; simp
    · rw [ite_eq_right (Ne.symm hS), mul_zero]
      by_contra hc
      have hmem : S ∈ f.support := mem_support_iff.mpr hc
      have hcard := hf S hmem
      exact hS (Finset.card_eq_zero.mp hcard)
  · rintro ⟨c, rfl⟩
    exact isHomog_smul c isHomog_one

lemma eq_zero_of_isHomog_ne {k l : ℕ} {f : SFAlg K} (hk : IsHomog k f) (hl : IsHomog l f)
    (hne : k ≠ l) : f = 0 := by
  apply coeff_ext; intro S
  rw [coeff_zero]
  by_contra hc
  have hmem : S ∈ f.support := mem_support_iff.mpr hc
  exact hne ((hk S hmem).symm.trans (hl S hmem))

/-- Homogeneous degree-`k` projection. -/
noncomputable def proj (k : ℕ) (f : SFAlg K) : SFAlg K :=
  ⟨f.toFinsupp.filter (fun S => S.card = k)⟩

@[simp] lemma coeff_proj (k : ℕ) (f : SFAlg K) (S : Finset ℕ) :
    (proj k f).coeff S = if S.card = k then f.coeff S else 0 := by
  simp [proj, coeff, Finsupp.filter_apply]

lemma isHomog_proj (k : ℕ) (f : SFAlg K) : IsHomog k (proj k f) := by
  intro S hS
  rw [mem_support_iff, coeff_proj] at hS
  by_contra hc
  exact hS (ite_eq_right hc)

lemma proj_of_isHomog {k : ℕ} {f : SFAlg K} (hf : IsHomog k f) : proj k f = f := by
  apply coeff_ext; intro S
  rw [coeff_proj]
  split_ifs with h
  · rfl
  · by_contra hc
    exact h (hf S (mem_support_iff.mpr (Ne.symm hc)))

lemma proj_add (k : ℕ) (f g : SFAlg K) : proj k (f + g) = proj k f + proj k g := by
  apply coeff_ext; intro S; simp [coeff_proj]; split_ifs <;> simp

lemma proj_sum {ι : Type*} (k : ℕ) (s : Finset ι) (g : ι → SFAlg K) :
    proj k (∑ i ∈ s, g i) = ∑ i ∈ s, proj k (g i) := by
  classical
  induction s using Finset.induction with
  | empty => apply coeff_ext; intro S; simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, proj_add, ih]

lemma proj_mul_of_isHomog_right {d : ℕ} (k : ℕ) (f : SFAlg K) {u : SFAlg K} (hu : IsHomog d u) :
    proj (k + d) (f * u) = proj k f * u := by
  classical
  apply coeff_ext; intro U
  rw [coeff_proj, coeff_mul, coeff_mul]
  by_cases hU : U.card = k + d
  · rw [ite_eq_left hU]
    have hsub : (proj k f).support ⊆ f.support := fun S hS => by
      rw [mem_support_iff, coeff_proj] at hS
      rw [mem_support_iff]
      intro hc; rw [hc] at hS; simp at hS
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun S hS => ?_
      refine Finset.sum_congr rfl fun T hT => ?_
      split_ifs with hcond
      · have hSc : S.card = k := by
          have := hcond.2
          rw [← this, Finset.card_union_of_disjoint hcond.1, hu T hT] at hU
          omega
        rw [coeff_proj, ite_eq_left hSc]
      · rfl
    · intro S hS hSnot
      refine Finset.sum_eq_zero fun T hT => ?_
      split_ifs with hcond
      · have hSc : S.card = k := by
          rw [← hcond.2, Finset.card_union_of_disjoint hcond.1, hu T hT] at hU
          omega
        exfalso
        apply hSnot
        rw [mem_support_iff, coeff_proj, ite_eq_left hSc]
        exact mem_support_iff.mp hS
      · rfl
  · rw [ite_eq_right hU]
    symm
    refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun T hT => ?_
    split_ifs with hcond
    · exfalso
      apply hU
      rw [← hcond.2, Finset.card_union_of_disjoint hcond.1, isHomog_proj k f S hS, hu T hT]
    · rfl

lemma proj_mul_lt_of_isHomog_right {d m : ℕ} (hm : m < d) (f : SFAlg K) {u : SFAlg K}
    (hu : IsHomog d u) : proj m (f * u) = 0 := by
  classical
  apply coeff_ext; intro U
  rw [coeff_proj, coeff_zero]
  split_ifs with hU
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun T hT => ?_
    split_ifs with hcond
    · exfalso
      have : U.card = S.card + T.card := by
        rw [← hcond.2, Finset.card_union_of_disjoint hcond.1]
      have := hu T hT
      omega
    · rfl
  · rfl

lemma add_pow_three_of_char3 [CharP K 3] (a b : SFAlg K) : (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
  have h3 : (3 : SFAlg K) = 0 := by
    change ((3 : ℕ) : SFAlg K) = 0
    rw [← map_natCast (algebraMap K (SFAlg K)) 3, CharP.cast_eq_zero, map_zero]
  calc (a + b) ^ 3 = a ^ 3 + b ^ 3 + 3 * (a ^ 2 * b + a * b ^ 2) := by ring
    _ = a ^ 3 + b ^ 3 := by rw [h3, zero_mul, add_zero]

lemma sum_pow_three_of_char3 [CharP K 3] {ι : Type*} (s : Finset ι) (g : ι → SFAlg K) :
    (∑ i ∈ s, g i) ^ 3 = ∑ i ∈ s, (g i) ^ 3 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_three_of_char3, ih]

lemma linForm_pow_three [CharP K 3] {u : SFAlg K} (hu : IsHomog 1 u) : u ^ 3 = 0 := by
  rw [eq_sum_single u, sum_pow_three_of_char3]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hcard : S.card = 1 := hu S hS
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
  have hsq : single {x} (u.coeff {x}) * single {x} (u.coeff {x}) = 0 := by
    rw [single_mul_single]; simp
  calc single {x} (u.coeff {x}) ^ 3
      = single {x} (u.coeff {x}) * single {x} (u.coeff {x}) * single {x} (u.coeff {x}) := by ring
    _ = 0 := by rw [hsq, zero_mul]

/-! ### Section 2: Operators `E`, `D`, `rem` and linear support `linSupp` -/

/-- Eliminate all monomials containing variable `x`. -/
noncomputable def E (x : ℕ) (f : SFAlg K) : SFAlg K :=
  ⟨f.toFinsupp.filter (fun S => x ∉ S)⟩

/-- Formal division (derivative) by variable `x`. -/
noncomputable def D (x : ℕ) (f : SFAlg K) : SFAlg K :=
  ⟨f.toFinsupp.sum fun S a => if x ∈ S then Finsupp.single (S.erase x) a else 0⟩

@[simp] lemma coeff_E (x : ℕ) (f : SFAlg K) (S : Finset ℕ) :
    (E x f).coeff S = if x ∉ S then f.coeff S else 0 := by
  simp [E, coeff, Finsupp.filter_apply]

@[simp] lemma E_zero (x : ℕ) : E x (0 : SFAlg K) = 0 := by apply coeff_ext; intro S; simp
@[simp] lemma E_add (x : ℕ) (f g : SFAlg K) : E x (f + g) = E x f + E x g := by
  apply coeff_ext; intro S; simp; split_ifs <;> simp
@[simp] lemma E_neg (x : ℕ) (f : SFAlg K) : E x (-f) = -E x f := by
  apply coeff_ext; intro S; simp; split_ifs <;> simp
@[simp] lemma E_sub (x : ℕ) (f g : SFAlg K) : E x (f - g) = E x f - E x g := by
  apply coeff_ext; intro S; simp; split_ifs <;> simp
@[simp] lemma E_smul (x : ℕ) (c : K) (f : SFAlg K) : E x (c • f) = c • E x f := by
  apply coeff_ext; intro S; simp
@[simp] lemma E_single (x : ℕ) (S : Finset ℕ) (a : K) :
    E x (single S a) = if x ∉ S then single S a else 0 := by
  apply coeff_ext; intro T
  by_cases hS : x ∉ S
  · rw [ite_eq_left hS, coeff_E, coeff_single]
    by_cases hST : S = T
    · subst hST; simp [hS]
    · simp [hST]
  · rw [ite_eq_right hS, coeff_E, coeff_single, coeff_zero]
    by_cases hST : S = T
    · subst hST; simp [hS]
    · simp [hST]

@[simp] lemma E_one (x : ℕ) : E x (1 : SFAlg K) = 1 := by
  rw [one_def, E_single]; simp

@[simp] lemma E_X_self (x : ℕ) : E x (X x : SFAlg K) = 0 := by
  rw [X, E_single]; simp

lemma E_X_ne {x y : ℕ} (h : x ≠ y) : E x (X y : SFAlg K) = X y := by
  rw [X, E_single, ite_eq_left (by simp [h])]

@[simp] lemma D_zero (x : ℕ) : D x (0 : SFAlg K) = 0 := by
  change (⟨(0 : Finset ℕ →₀ K).sum _⟩ : SFAlg K) = ⟨0⟩
  simp

@[simp] lemma D_add (x : ℕ) (f g : SFAlg K) : D x (f + g) = D x f + D x g := by
  classical
  change (⟨(f.toFinsupp + g.toFinsupp).sum _⟩ : SFAlg K) = _
  rw [Finsupp.sum_add_index']
  · rfl
  · intro S; simp
  · intro S a b; split_ifs <;> simp [Finsupp.single_add]

@[simp] lemma D_neg (x : ℕ) (f : SFAlg K) : D x (-f) = -D x f := by
  have h := D_add x (-f) f
  rw [neg_add_cancel, D_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

@[simp] lemma D_sub (x : ℕ) (f g : SFAlg K) : D x (f - g) = D x f - D x g := by
  rw [sub_eq_add_neg, D_add, D_neg, ← sub_eq_add_neg]

@[simp] lemma D_single (x : ℕ) (S : Finset ℕ) (a : K) :
    D x (single S a) = if x ∈ S then single (S.erase x) a else 0 := by
  classical
  change (⟨(Finsupp.single S a).sum _⟩ : SFAlg K) = _
  rw [Finsupp.sum_single_index (by simp)]
  split_ifs <;> rfl

@[simp] lemma D_smul (x : ℕ) (c : K) (f : SFAlg K) : D x (c • f) = c • D x f := by
  induction f using induction_linear with
  | h0 => simp
  | hadd f₁ f₂ h₁ h₂ => simp [smul_add, D_add, h₁, h₂]
  | hsingle S a =>
    rw [smul_single, D_single, D_single]
    split_ifs <;> simp [smul_single]

@[simp] lemma D_one (x : ℕ) : D x (1 : SFAlg K) = 0 := by
  rw [one_def, D_single]; simp

@[simp] lemma D_X_self (x : ℕ) : D x (X x : SFAlg K) = 1 := by
  rw [X, D_single, ite_eq_left (Finset.mem_singleton_self x)]
  simp [one_def]

lemma D_X_ne {x y : ℕ} (h : x ≠ y) : D x (X y : SFAlg K) = 0 := by
  rw [X, D_single, ite_eq_right (by simp [h])]

lemma decomp_E_D (x : ℕ) (f : SFAlg K) : f = E x f + D x f * X x := by
  induction f using induction_linear with
  | h0 => simp
  | hadd f₁ f₂ h₁ h₂ =>
    rw [E_add, D_add, add_mul]
    calc f₁ + f₂ = (E x f₁ + D x f₁ * X x) + (E x f₂ + D x f₂ * X x) := by rw [← h₁, ← h₂]
      _ = (E x f₁ + E x f₂) + (D x f₁ * X x + D x f₂ * X x) := by ring
  | hsingle S a =>
    rw [E_single, D_single]
    by_cases hx : x ∈ S
    · rw [ite_eq_right (not_not.mpr hx), ite_eq_left hx, zero_add, X, single_mul_single]
      have hd : Disjoint (S.erase x) {x} := Finset.disjoint_singleton_right.mpr (Finset.notMem_erase x S)
      rw [ite_eq_left hd, mul_one]
      have hunion : S.erase x ∪ {x} = S := by
        rw [Finset.union_comm, Finset.singleton_union, Finset.insert_erase hx]
      rw [hunion]
    · rw [ite_eq_left hx, ite_eq_right hx, zero_mul, add_zero]

lemma E_mul (x : ℕ) (f g : SFAlg K) : E x (f * g) = E x f * E x g := by
  induction f using induction_linear with
  | h0 => simp
  | hadd f₁ f₂ h₁ h₂ => simp [add_mul, E_add, h₁, h₂]
  | hsingle S a =>
    induction g using induction_linear with
    | h0 => simp
    | hadd g₁ g₂ h₁ h₂ => simp [mul_add, E_add, h₁, h₂]
    | hsingle T b =>
      rw [single_mul_single, E_single, E_single]
      by_cases hxS : x ∉ S <;> by_cases hxT : x ∉ T
      · rw [ite_eq_left hxS, ite_eq_left hxT, single_mul_single]
        split_ifs with hST
        · rw [E_single, ite_eq_left (by simp [hxS, hxT])]
        · simp
      · rw [ite_eq_left hxS, ite_eq_right hxT, mul_zero]
        split_ifs with hST
        · rw [E_single, ite_eq_right (by simp [hxT])]
        · simp
      · rw [ite_eq_right hxS, zero_mul]
        split_ifs with hST
        · rw [E_single, ite_eq_right (by simp [hxS])]
        · simp
      · rw [ite_eq_right hxS, zero_mul]
        split_ifs with hST
        · rw [E_single, ite_eq_right (by simp [hxS])]
        · simp

lemma D_mul (x : ℕ) (f g : SFAlg K) : D x (f * g) = D x f * E x g + E x f * D x g := by
  induction f using induction_linear with
  | h0 => simp
  | hadd f₁ f₂ h₁ h₂ =>
    rw [add_mul, D_add, D_add, E_add, h₁, h₂]; ring
  | hsingle S a =>
    induction g using induction_linear with
    | h0 => simp
    | hadd g₁ g₂ h₁ h₂ =>
      rw [mul_add, D_add, D_add, E_add, h₁, h₂]; ring
    | hsingle T b =>
      rw [single_mul_single, D_single, D_single, E_single, E_single]
      by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T
      · have hnot : ¬ Disjoint S T := fun hd => Finset.disjoint_left.mp hd hxS hxT
        rw [ite_eq_right hnot, D_zero, ite_eq_left hxS, ite_eq_left hxT, ite_eq_right (not_not.mpr hxT),
          ite_eq_right (not_not.mpr hxS)]
        simp
      · rw [ite_eq_left hxS, ite_eq_right hxT, ite_eq_left hxT, ite_eq_right (not_not.mpr hxS), mul_zero, add_zero]
        by_cases hST : Disjoint S T
        · have hd' : Disjoint (S.erase x) T := hST.mono_left (Finset.erase_subset x S)
          rw [ite_eq_left hST, D_single, ite_eq_left (Finset.mem_union_left T hxS), single_mul_single,
            ite_eq_left hd']
          have her : (S ∪ T).erase x = S.erase x ∪ T := by
            ext z; simp only [Finset.mem_erase, Finset.mem_union]
            constructor
            · rintro ⟨hz, h1 | h2⟩
              · exact Or.inl ⟨hz, h1⟩
              · exact Or.inr h2
            · rintro (⟨hz, h1⟩ | h2)
              · exact ⟨hz, Or.inl h1⟩
              · exact ⟨fun hzx => hxT (hzx ▸ h2), Or.inr h2⟩
          rw [her]
        · rw [ite_eq_right hST, D_zero, single_mul_single]
          have hnot' : ¬ Disjoint (S.erase x) T := by
            intro hd'
            apply hST
            rw [Finset.disjoint_left]
            intro z hzS hzT
            by_cases hzx : z = x
            · exact hxT (hzx ▸ hzT)
            · exact Finset.disjoint_left.mp hd' (Finset.mem_erase.mpr ⟨hzx, hzS⟩) hzT
          rw [ite_eq_right hnot']
      · rw [ite_eq_right hxS, ite_eq_left hxT, ite_eq_right (not_not.mpr hxT), ite_eq_left hxS, zero_mul, zero_add]
        by_cases hST : Disjoint S T
        · have hd' : Disjoint S (T.erase x) := hST.mono_right (Finset.erase_subset x T)
          rw [ite_eq_left hST, D_single, ite_eq_left (Finset.mem_union_right S hxT), single_mul_single,
            ite_eq_left hd']
          have her : (S ∪ T).erase x = S ∪ T.erase x := by
            ext z; simp only [Finset.mem_erase, Finset.mem_union]
            constructor
            · rintro ⟨hz, h1 | h2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨hz, h2⟩
            · rintro (h1 | ⟨hz, h2⟩)
              · exact ⟨fun hzx => hxS (hzx ▸ h1), Or.inl h1⟩
              · exact ⟨hz, Or.inr h2⟩
          rw [her]
        · rw [ite_eq_right hST, D_zero, single_mul_single]
          have hnot' : ¬ Disjoint S (T.erase x) := by
            intro hd'
            apply hST
            rw [Finset.disjoint_left]
            intro z hzS hzT
            by_cases hzx : z = x
            · exact hxS (hzx ▸ hzS)
            · exact Finset.disjoint_left.mp hd' hzS (Finset.mem_erase.mpr ⟨hzx, hzT⟩)
          rw [ite_eq_right hnot']
      · rw [ite_eq_right hxS, ite_eq_right hxT, zero_mul, mul_zero, add_zero]
        split_ifs with hST
        · rw [D_single, ite_eq_right (by simp [hxS, hxT])]
        · simp

@[simp] lemma D_E (x : ℕ) (f : SFAlg K) : D x (E x f) = 0 := by
  induction f using induction_linear with
  | h0 => simp
  | hadd f₁ f₂ h₁ h₂ => simp [E_add, D_add, h₁, h₂]
  | hsingle S a =>
    rw [E_single]
    by_cases hx : x ∉ S
    · rw [ite_eq_left hx, D_single, ite_eq_right hx]
    · rw [ite_eq_right hx, D_zero]

@[simp] lemma E_E (x : ℕ) (f : SFAlg K) : E x (E x f) = E x f := by
  apply coeff_ext; intro S; by_cases hx : x ∉ S <;> simp [hx]

@[simp] lemma E_D (x : ℕ) (f : SFAlg K) : E x (D x f) = D x f := by
  induction f using induction_linear with
  | h0 => simp
  | hadd f₁ f₂ h₁ h₂ => simp [D_add, E_add, h₁, h₂]
  | hsingle S a =>
    rw [D_single]
    split_ifs with hx
    · rw [E_single, ite_eq_left (Finset.notMem_erase x S)]
    · simp

@[simp] lemma D_D (x : ℕ) (f : SFAlg K) : D x (D x f) = 0 := by
  induction f using induction_linear with
  | h0 => simp
  | hadd f₁ f₂ h₁ h₂ => simp [D_add, h₁, h₂]
  | hsingle S a =>
    rw [D_single]
    split_ifs with hx
    · rw [D_single, ite_eq_right (Finset.notMem_erase x S)]
    · simp

lemma E_eq_self_of_D_eq_zero {x : ℕ} {f : SFAlg K} (h : D x f = 0) : E x f = f := by
  have hd := decomp_E_D x f
  rw [h, zero_mul, add_zero] at hd
  exact hd.symm

lemma E_comm (x y : ℕ) (f : SFAlg K) : E x (E y f) = E y (E x f) := by
  apply coeff_ext; intro S; simp; split_ifs <;> simp

lemma E_sum {ι : Type*} (x : ℕ) (s : Finset ι) (g : ι → SFAlg K) :
    E x (∑ i ∈ s, g i) = ∑ i ∈ s, E x (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, E_add, ih]

lemma D_sum {ι : Type*} (x : ℕ) (s : Finset ι) (g : ι → SFAlg K) :
    D x (∑ i ∈ s, g i) = ∑ i ∈ s, D x (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, D_add, ih]

lemma E_prod {ι : Type*} (x : ℕ) (s : Finset ι) (g : ι → SFAlg K) :
    E x (∏ i ∈ s, g i) = ∏ i ∈ s, E x (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, E_mul, ih]

lemma isHomog_E {k : ℕ} (x : ℕ) {f : SFAlg K} (hf : IsHomog k f) : IsHomog k (E x f) := by
  intro S hS
  rw [mem_support_iff, coeff_E] at hS
  have hmem : S ∈ f.support := by
    rw [mem_support_iff]
    intro hc; rw [hc] at hS; simp at hS
  exact hf S hmem

lemma isHomog_D {k : ℕ} (x : ℕ) {f : SFAlg K} (hf : IsHomog (k + 1) f) : IsHomog k (D x f) := by
  rw [eq_sum_single f, D_sum]
  refine isHomog_sum _ _ fun S hS => ?_
  rw [D_single]
  split_ifs with hx
  · exact isHomog_single (by rw [Finset.card_erase_of_mem hx, hf S hS]; omega)
  · exact isHomog_zero k

lemma D_eq_zero_of_isHomog_zero (x : ℕ) {f : SFAlg K} (hf : IsHomog 0 f) : D x f = 0 := by
  obtain ⟨c, rfl⟩ := isHomog_zero_iff.mp hf
  simp

/-- The set of variables appearing in a (linear) form `u`. -/
def linSupp (u : SFAlg K) : Finset ℕ := u.support.biUnion id

lemma mem_linSupp_iff_of_isHomog_one {u : SFAlg K} (hu : IsHomog 1 u) (x : ℕ) :
    x ∈ linSupp u ↔ u.coeff {x} ≠ 0 := by
  simp only [linSupp, Finset.mem_biUnion, id_eq, mem_support_iff]
  constructor
  · rintro ⟨S, hS, hxS⟩
    have hcard : S.card = 1 := hu S (mem_support_iff.mpr hS)
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Finset.mem_singleton] at hxS
    subst hxS
    exact hS
  · intro h
    exact ⟨{x}, h, Finset.mem_singleton_self x⟩

lemma D_eq_smul_one_of_isHomog_one {u : SFAlg K} (hu : IsHomog 1 u) (x : ℕ) :
    D x u = u.coeff {x} • (1 : SFAlg K) := by
  have hd0 : IsHomog 0 (D x u) := isHomog_D x hu
  obtain ⟨c, hc⟩ := isHomog_zero_iff.mp hd0
  have h1 := decomp_E_D x u
  have hcoeff := congrArg (fun g : SFAlg K => g.coeff {x}) h1
  simp only [coeff_add, coeff_E, Finset.mem_singleton_self, not_true_eq_false, ↓reduceIte,
    zero_add] at hcoeff
  rw [hc, smul_mul_assoc, one_mul, X, smul_single, mul_one, coeff_single, ite_eq_left rfl] at hcoeff
  rw [hc, hcoeff]

lemma linSupp_E_of_isHomog_one {u : SFAlg K} (hu : IsHomog 1 u) (x : ℕ) :
    linSupp (E x u) = (linSupp u).erase x := by
  ext y
  rw [mem_linSupp_iff_of_isHomog_one (isHomog_E x hu), Finset.mem_erase,
    mem_linSupp_iff_of_isHomog_one hu, coeff_E]
  by_cases h : y = x
  · subst h; simp
  · have hnot : x ∉ ({y} : Finset ℕ) := by simp [Ne.symm h]
    simp [h, hnot]

lemma linSupp_smul_of_ne_zero {c : K} (hc : c ≠ 0) (u : SFAlg K) :
    linSupp (c • u) = linSupp u := by
  have hsupp : (c • u).support = u.support := by
    ext S
    simp [mem_support_iff, hc]
  simp [linSupp, hsupp]

lemma linSupp_add_subset (u v : SFAlg K) : linSupp (u + v) ⊆ linSupp u ∪ linSupp v := by
  intro x hx
  simp only [linSupp, Finset.mem_biUnion, id_eq] at hx
  obtain ⟨S, hS, hxS⟩ := hx
  rcases Finset.mem_union.mp (support_add_subset u v hS) with h1 | h2
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, h1, hxS⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, h2, hxS⟩)

/-- Generalized remainder of dividing `f` by linear form `u` w.r.t. variable `x`. -/
noncomputable def rem (u : SFAlg K) (x : ℕ) (f : SFAlg K) : SFAlg K :=
  E x f - (u.coeff {x})⁻¹ • (D x f * E x u)

lemma D_rem (u : SFAlg K) (x : ℕ) (f : SFAlg K) : D x (rem u x f) = 0 := by
  rw [rem, D_sub, D_E, D_smul, D_mul, D_D, D_E, zero_mul, mul_zero, add_zero, smul_zero, sub_zero]

lemma sub_rem_eq {u : SFAlg K} (hu : IsHomog 1 u) {x : ℕ} (hx : u.coeff {x} ≠ 0) (f : SFAlg K) :
    f - rem u x f = (u.coeff {x})⁻¹ • (D x f * u) := by
  have hu_dec : u = E x u + u.coeff {x} • X x := by
    have h := decomp_E_D x u
    rw [D_eq_smul_one_of_isHomog_one hu x, smul_mul_assoc, one_mul] at h
    exact h
  have hf_dec := decomp_E_D x f
  rw [rem]
  calc f - (E x f - (u.coeff {x})⁻¹ • (D x f * E x u))
      = (E x f + D x f * X x) - (E x f - (u.coeff {x})⁻¹ • (D x f * E x u)) := by rw [← hf_dec]
    _ = D x f * X x + (u.coeff {x})⁻¹ • (D x f * E x u) := by abel
    _ = (u.coeff {x})⁻¹ • (D x f * (u.coeff {x} • X x)) + (u.coeff {x})⁻¹ • (D x f * E x u) := by
        rw [mul_smul_comm, smul_smul, inv_mul_cancel₀ hx, one_smul]
    _ = (u.coeff {x})⁻¹ • (D x f * (E x u + u.coeff {x} • X x)) := by
        rw [mul_add, smul_add, add_comm]
    _ = (u.coeff {x})⁻¹ • (D x f * u) := by rw [← hu_dec]

lemma isHomog_rem {k : ℕ} {u : SFAlg K} (hu : IsHomog 1 u) (x : ℕ) {f : SFAlg K}
    (hf : IsHomog k f) : IsHomog k (rem u x f) := by
  rw [rem]
  refine isHomog_sub (isHomog_E x hf) (isHomog_smul _ ?_)
  cases k with
  | zero =>
    rw [D_eq_zero_of_isHomog_zero x hf, zero_mul]
    exact isHomog_zero 0
  | succ k =>
    exact isHomog_mul (isHomog_D x hf) (isHomog_E x hu)

/-! ### Section 3: Theorem 5 (Base Case n = 1) -/

lemma two_eq_neg_one_of_char3 [CharP K 3] : (2 : SFAlg K) = -1 := by
  have h3 : (3 : SFAlg K) = 0 := by
    change ((3 : ℕ) : SFAlg K) = 0
    rw [← map_natCast (algebraMap K (SFAlg K)) 3, CharP.cast_eq_zero, map_zero]
  have h : (2 : SFAlg K) + 1 = 0 := by
    calc (2 : SFAlg K) + 1 = 3 := by norm_num
      _ = 0 := h3
  exact eq_neg_of_add_eq_zero_left h

lemma sq_ne_zero_of_two_le_linSupp [CharP K 3] {u : SFAlg K} (hu : IsHomog 1 u)
    (hsupp : 2 ≤ (linSupp u).card) : u ^ 2 ≠ 0 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (linSupp u).card)
  have hcx : u.coeff {x} ≠ 0 := (mem_linSupp_iff_of_isHomog_one hu x).mp hx
  have hcy : u.coeff {y} ≠ 0 := (mem_linSupp_iff_of_isHomog_one hu y).mp hy
  intro hsq
  have h0 := congrArg (fun g : SFAlg K => g.coeff {x, y}) hsq
  rw [coeff_zero, sq, coeff_mul] at h0
  -- Only pairs ({x}, {y}) and ({y}, {x}) contribute to {x, y}
  have hterm : ∀ S ∈ u.support, ∀ T ∈ u.support,
      (if Disjoint S T ∧ S ∪ T = {x, y} then u.coeff S * u.coeff T else 0) =
      if (S = {x} ∧ T = {y}) ∨ (S = {y} ∧ T = {x}) then u.coeff S * u.coeff T else 0 := by
    intro S hS T hT
    have hSc : S.card = 1 := hu S hS
    have hTc : T.card = 1 := hu T hT
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hSc
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hTc
    have hiff : (Disjoint ({a} : Finset ℕ) {b} ∧ {a} ∪ {b} = ({x, y} : Finset ℕ)) ↔
        (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
      constructor
      · rintro ⟨hd, hun⟩
        have hab : a ≠ b := by simpa using hd
        have ha : a ∈ ({x, y} : Finset ℕ) := hun ▸ Finset.mem_union_left _ (Finset.mem_singleton_self a)
        have hb : b ∈ ({x, y} : Finset ℕ) := hun ▸ Finset.mem_union_right _ (Finset.mem_singleton_self b)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hab
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨by simpa using hxy, by ext z; simp⟩
        · exact ⟨by simpa using hxy.symm, by ext z; simp [or_comm]⟩
    have hiff2 : (({a} : Finset ℕ) = {x} ∧ ({b} : Finset ℕ) = {y}) ∨
        (({a} : Finset ℕ) = {y} ∧ ({b} : Finset ℕ) = {x}) ↔
        (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
      simp
    by_cases hc : (a = x ∧ b = y) ∨ (a = y ∧ b = x)
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left (hiff2.mpr hc)]
    · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right (mt hiff2.mp hc)]
  have hsum : (∑ S ∈ u.support, ∑ T ∈ u.support,
      if Disjoint S T ∧ S ∪ T = {x, y} then u.coeff S * u.coeff T else 0) =
      2 * (u.coeff {x} * u.coeff {y}) := by
    calc _ = ∑ S ∈ u.support, ∑ T ∈ u.support,
            if (S = {x} ∧ T = {y}) ∨ (S = {y} ∧ T = {x}) then u.coeff S * u.coeff T else 0 := by
          refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T hT => hterm S hS T hT
      _ = ∑ S ∈ u.support, ((if S = {x} then u.coeff {x} * u.coeff {y} else 0) +
            (if S = {y} then u.coeff {y} * u.coeff {x} else 0)) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hxmem : ({x} : Finset ℕ) ∈ u.support := mem_support_iff.mpr hcx
          have hymem : ({y} : Finset ℕ) ∈ u.support := mem_support_iff.mpr hcy
          have hxyS : ({x} : Finset ℕ) ≠ {y} := by simpa using hxy
          by_cases hSx : S = {x}
          · subst hSx
            rw [ite_eq_left rfl, ite_eq_right hxyS, add_zero]
            rw [Finset.sum_eq_single ({y} : Finset ℕ)]
            · simp
            · intro T _ hTy; simp [hxyS, hTy]
            · intro h; exact absurd hymem h
          · by_cases hSy : S = {y}
            · subst hSy
              rw [ite_eq_right hxyS.symm, ite_eq_left rfl, zero_add]
              rw [Finset.sum_eq_single ({x} : Finset ℕ)]
              · simp
              · intro T _ hTx; simp [hxyS.symm, hTx]
              · intro h; exact absurd hxmem h
            · rw [ite_eq_right hSx, ite_eq_right hSy, add_zero]
              refine Finset.sum_eq_zero fun T _ => by simp [hSx, hSy]
      _ = u.coeff {x} * u.coeff {y} + u.coeff {y} * u.coeff {x} := by
          rw [Finset.sum_add_distrib]
          have hxmem : ({x} : Finset ℕ) ∈ u.support := mem_support_iff.mpr hcx
          have hymem : ({y} : Finset ℕ) ∈ u.support := mem_support_iff.mpr hcy
          rw [Finset.sum_ite_eq' u.support {x}, ite_eq_left hxmem,
              Finset.sum_ite_eq' u.support {y}, ite_eq_left hymem]
      _ = 2 * (u.coeff {x} * u.coeff {y}) := by ring
  rw [hsum] at h0
  have h2ne : (2 : K) ≠ 0 := by
    intro h2
    have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
    have h1 : (1 : K) = 0 := by
      calc (1 : K) = 3 - 2 := by norm_num
        _ = 0 := by rw [h3, h2, sub_zero]
    exact one_ne_zero h1
  exact mul_ne_zero h2ne (mul_ne_zero hcx hcy) h0

/-- Yang Yu [Yu25], Theorem 5: base case $n = 1$ in characteristic $3$. -/
lemma theorem_5 [CharP K 3] (k : ℕ) :
    (∀ (u f : SFAlg K), IsHomog 1 u → IsHomog k f → 2 * k + 1 ≤ (linSupp u).card →
      f * u = 0 → ∃ g, IsHomog (k - 2) g ∧ (k < 2 → g = 0) ∧ f = g * u ^ 2) ∧
    (∀ (u f : SFAlg K), IsHomog 1 u → IsHomog k f → 2 * k + 2 ≤ (linSupp u).card →
      f * u ^ 2 = 0 → ∃ g, IsHomog (k - 1) g ∧ (k = 0 → g = 0) ∧ f = g * u) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro u f hu hf hsupp hfu
      obtain ⟨c, rfl⟩ := isHomog_zero_iff.mp hf
      have hne : u ≠ 0 := by
        intro h0
        have : (linSupp u).card = 0 := by simp [h0, linSupp, support_zero]
        omega
      rw [smul_mul_assoc, one_mul] at hfu
      have hc : c = 0 := by
        by_contra hc
        have := congrArg (fun g : SFAlg K => c⁻¹ • g) hfu
        simp [smul_smul, inv_mul_cancel₀ hc] at this
        exact hne this
      exact ⟨0, isHomog_zero 0, fun _ => rfl, by simp [hc]⟩
    · intro u f hu hf hsupp hfu
      obtain ⟨c, rfl⟩ := isHomog_zero_iff.mp hf
      have hne : u ^ 2 ≠ 0 := sq_ne_zero_of_two_le_linSupp hu (by omega)
      rw [smul_mul_assoc, one_mul] at hfu
      have hc : c = 0 := by
        by_contra hc
        have := congrArg (fun g : SFAlg K => c⁻¹ • g) hfu
        simp [smul_smul, inv_mul_cancel₀ hc] at this
        exact hne this
      exact ⟨0, isHomog_zero 0, fun _ => rfl, by simp [hc]⟩
  | succ k ih =>
    -- Prove part (1) for k+1 first using ih.2 (for k)
    have h1 : ∀ (u f : SFAlg K), IsHomog 1 u → IsHomog (k + 1) f →
        2 * (k + 1) + 1 ≤ (linSupp u).card → f * u = 0 →
        ∃ g, IsHomog (k + 1 - 2) g ∧ (k + 1 < 2 → g = 0) ∧ f = g * u ^ 2 := by
      intro u f hu hf hsupp hfu
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (linSupp u).card)
      have hcx : u.coeff {x} ≠ 0 := (mem_linSupp_iff_of_isHomog_one hu x).mp hx
      -- WLOG rescale u by c⁻¹ so u' has coeff 1 at {x}
      set u' : SFAlg K := (u.coeff {x})⁻¹ • u
      have hu' : IsHomog 1 u' := isHomog_smul _ hu
      have hsupp' : 2 * (k + 1) + 1 ≤ (linSupp u').card := by
        rw [linSupp_smul_of_ne_zero (inv_ne_zero hcx)]; exact hsupp
      have hcx' : u'.coeff {x} = 1 := by simp [u', inv_mul_cancel₀ hcx]
      have hDu' : D x u' = 1 := by rw [D_eq_smul_one_of_isHomog_one hu' x, hcx', one_smul]
      have hu'_dec : u' = E x u' + X x := by
        have h := decomp_E_D x u'
        rw [hDu', one_mul] at h; exact h
      have hfu' : f * u' = 0 := by simp [u', hfu]
      have hDfu' : D x f * E x u' + E x f = 0 := by
        have h := congrArg (D x) hfu'
        rw [D_zero, D_mul, hDu', mul_one] at h
        exact h
      have hEf : E x f = -(D x f * E x u') := eq_neg_of_add_eq_zero_right hDfu'
      -- Also f * u' = 0 -> E x (f * u') = 0 -> E x f * E x u' = 0 -> D x f * (E x u')^2 = 0
      have hEfu' : E x f * E x u' = 0 := by
        have h := congrArg (E x) hfu'
        rw [E_zero, E_mul] at h; exact h
      have hkill : D x f * (E x u') ^ 2 = 0 := by
        rw [hEf] at hEfu'
        have : -(D x f * (E x u') ^ 2) = 0 := by
          calc -(D x f * (E x u') ^ 2) = -(D x f * E x u') * E x u' := by ring
            _ = 0 := hEfu'
        exact neg_eq_zero.mp this
      have hsuppE : 2 * k + 2 ≤ (linSupp (E x u')).card := by
        rw [linSupp_E_of_isHomog_one hu' x, Finset.card_erase_of_mem]
        · omega
        · rw [mem_linSupp_iff_of_isHomog_one hu']; simp [hcx']
      obtain ⟨g, hg_hom, hg_zero, hDf_eq⟩ :=
        ih.2 (E x u') (D x f) (isHomog_E x hu') (isHomog_D x hf) hsuppE hkill
      have hf_eq : f = (-g) * u' ^ 2 := by
        have hsq : u' ^ 2 = E x u' * (E x u' - X x) := by
          have h2 : (2 : SFAlg K) = -1 := two_eq_neg_one_of_char3
          calc u' ^ 2 = (E x u' + X x) ^ 2 := by conv_lhs => rw [hu'_dec]
            _ = E x u' * E x u' + 2 * (E x u' * X x) + X x * X x := by ring
            _ = E x u' * E x u' + (-1) * (E x u' * X x) + 0 := by rw [h2, X_mul_X]
            _ = E x u' * (E x u' - X x) := by ring
        calc f = E x f + D x f * X x := decomp_E_D x f
          _ = -(D x f * E x u') + D x f * X x := by rw [hEf]
          _ = -(g * E x u' * E x u') + g * E x u' * X x := by rw [hDf_eq]
          _ = (-g) * (E x u' * (E x u' - X x)) := by ring
          _ = (-g) * u' ^ 2 := by rw [← hsq]
      refine ⟨((u.coeff {x})⁻¹ ^ 2) • (-g), isHomog_smul _ (isHomog_neg hg_hom), ?_, ?_⟩
      · intro hlt
        have hk0 : k = 0 := by omega
        simp [hg_zero hk0]
      · rw [hf_eq]
        have hu'sq : u' ^ 2 = ((u.coeff {x})⁻¹ ^ 2) • u ^ 2 := by
          simp [u', sq, smul_smul]
        rw [hu'sq, mul_smul_comm, smul_mul_assoc]
    -- Now prove part (2) for k+1 using h1 (for k+1)!
    refine ⟨h1, ?_⟩
    intro u f hu hf hsupp hfu2
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (linSupp u).card)
    have hcx : u.coeff {x} ≠ 0 := (mem_linSupp_iff_of_isHomog_one hu x).mp hx
    set u' : SFAlg K := (u.coeff {x})⁻¹ • u
    have hu' : IsHomog 1 u' := isHomog_smul _ hu
    have hcx' : u'.coeff {x} = 1 := by simp [u', inv_mul_cancel₀ hcx]
    have hDu' : D x u' = 1 := by rw [D_eq_smul_one_of_isHomog_one hu' x, hcx', one_smul]
    have hu'_dec : u' = E x u' + X x := by
      have h := decomp_E_D x u'
      rw [hDu', one_mul] at h; exact h
    have hsupp' : 2 * (k + 1) + 2 ≤ (linSupp u').card := by
      rw [linSupp_smul_of_ne_zero (inv_ne_zero hcx)]; exact hsupp
    have hfu2' : f * u' ^ 2 = 0 := by
      have : u' ^ 2 = ((u.coeff {x})⁻¹ ^ 2) • u ^ 2 := by
        simp [u', sq, smul_smul]
      rw [this, mul_smul_comm, hfu2, smul_zero]
    -- Take D x of f * u' ^ 2 = 0:
    -- D x (u' ^ 2) = 2 * E x u' = - E x u', E x (u' ^ 2) = (E x u') ^ 2
    have hDu'2 : D x (u' ^ 2) = -(E x u') := by
      rw [sq, D_mul, hDu', one_mul, mul_one]
      have h2 : (2 : SFAlg K) = -1 := two_eq_neg_one_of_char3
      calc E x u' + E x u' = 2 * E x u' := by ring
        _ = (-1) * E x u' := by rw [h2]
        _ = -(E x u') := by ring
    have hEu'2 : E x (u' ^ 2) = (E x u') ^ 2 := by rw [sq, E_mul, ← sq]
    have hD0 : (E x f - D x f * E x u') * E x u' = 0 := by
      have h := congrArg (D x) hfu2'
      rw [D_zero, D_mul, hEu'2, hDu'2] at h
      have hneg : -((E x f - D x f * E x u') * E x u') = 0 := by
        calc -((E x f - D x f * E x u') * E x u')
            = D x f * (E x u') ^ 2 + E x f * -(E x u') := by ring
          _ = 0 := h
      exact neg_eq_zero.mp hneg
    have hsuppE : 2 * (k + 1) + 1 ≤ (linSupp (E x u')).card := by
      rw [linSupp_E_of_isHomog_one hu' x, Finset.card_erase_of_mem]
      · omega
      · rw [mem_linSupp_iff_of_isHomog_one hu']; simp [hcx']
    have hhom_diff : IsHomog (k + 1) (E x f - D x f * E x u') :=
      isHomog_sub (isHomog_E x hf) (isHomog_mul (isHomog_D x hf) (isHomog_E x hu'))
    obtain ⟨g, hg_hom, hg_zero, hdiff_eq⟩ :=
      h1 (E x u') (E x f - D x f * E x u') (isHomog_E x hu') hhom_diff hsuppE hD0
    have hEf_eq : E x f = D x f * E x u' + g * (E x u') ^ 2 := by
      rw [← hdiff_eq]; ring
    have hprod_eu : u' * (E x u' - X x) = (E x u') ^ 2 := by
      calc u' * (E x u' - X x) = (E x u' + X x) * (E x u' - X x) := by
            conv_lhs => arg 1; rw [hu'_dec]
        _ = (E x u') ^ 2 - X x * X x := by ring
        _ = (E x u') ^ 2 := by rw [X_mul_X, sub_zero]
    have hf_eq : f = (D x f + g * (E x u' - X x)) * u' := by
      calc f = E x f + D x f * X x := decomp_E_D x f
        _ = D x f * E x u' + g * (E x u') ^ 2 + D x f * X x := by rw [hEf_eq]
        _ = D x f * (E x u' + X x) + g * (u' * (E x u' - X x)) := by rw [← hprod_eu]; ring
        _ = (D x f + g * (E x u' - X x)) * u' := by rw [← hu'_dec]; ring
    refine ⟨(u.coeff {x})⁻¹ • (D x f + g * (E x u' - X x)), ?_, fun h => by omega, ?_⟩
    · refine isHomog_smul _ (isHomog_add (isHomog_D x hf) ?_)
      by_cases hk0 : k = 0
      · subst hk0
        have : g = 0 := hg_zero (by omega)
        rw [this, zero_mul]; exact isHomog_zero 0
      · have hmul := isHomog_mul hg_hom (isHomog_sub (isHomog_E x hu') (isHomog_X x))
        have hdeg : k + 1 - 2 + 1 = k := by omega
        rwa [hdeg] at hmul
    · calc f = (D x f + g * (E x u' - X x)) * ((u.coeff {x})⁻¹ • u) := hf_eq
        _ = ((u.coeff {x})⁻¹ • (D x f + g * (E x u' - X x))) * u := by rw [mul_smul_comm, smul_mul_assoc]

/-! ### Section 4: Linear Form Spaces, Minimum Support, and Lemma 6 -/

/-- The `K`-subspace of linear forms (degree-1 homogeneous elements) in `SFAlg K`. -/
def A1 (K : Type*) [Field K] : Submodule K (SFAlg K) where
  carrier := {u | IsHomog 1 u}
  add_mem' ha hb := isHomog_add ha hb
  zero_mem' := isHomog_zero 1
  smul_mem' c _ ha := isHomog_smul c ha

/-- Restriction of the elimination operator `E x` to linear forms `A1 K`. -/
def E_lin (x : ℕ) : A1 K →ₗ[K] A1 K where
  toFun u := ⟨E x u.1, isHomog_E x u.2⟩
  map_add' u v := by
    apply Subtype.ext; exact E_add x u.1 v.1
  map_smul' c u := by
    apply Subtype.ext; exact E_smul x c u.1

/-- The support of a linear form space `U ≤ A1 K` as a set of variables. -/
def setSupp (U : Submodule K (A1 K)) : Set ℕ :=
  {x | ∃ u ∈ U, x ∈ linSupp u.1}

lemma setSupp_mono {W U : Submodule K (A1 K)} (h : W ≤ U) : setSupp W ⊆ setSupp U :=
  fun _ ⟨u, hu, hx⟩ => ⟨u, h hu, hx⟩

lemma linSupp_sum_subset {ι : Type*} (s : Finset ι) (g : ι → SFAlg K) :
    linSupp (∑ i ∈ s, g i) ⊆ s.biUnion fun i => linSupp (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [linSupp, support_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    exact (linSupp_add_subset _ _).trans (Finset.union_subset_union_right ih)

lemma setSupp_finite (U : Submodule K (A1 K)) [FiniteDimensional K U] : (setSupp U).Finite := by
  classical
  let b := Module.finBasis K U
  refine ((Finset.univ.biUnion fun i => linSupp (b i : A1 K).1).finite_toSet).subset ?_
  intro x ⟨u, hu, hx⟩
  have hu_eq : (⟨u, hu⟩ : U) = ∑ i, b.repr ⟨u, hu⟩ i • b i := (b.sum_repr ⟨u, hu⟩).symm
  have hval : u.1 = ∑ i : Fin (Module.finrank K U), b.repr ⟨u, hu⟩ i • (b i : A1 K).1 := by
    have h1 : u = ∑ i : Fin (Module.finrank K U), b.repr ⟨u, hu⟩ i • (b i : A1 K) := by
      have := congrArg Subtype.val hu_eq
      simpa only [Submodule.coe_sum, SetLike.val_smul] using this
    have := congrArg Subtype.val h1
    simpa only [Submodule.coe_sum, SetLike.val_smul] using this
  rw [hval] at hx
  have hx' := linSupp_sum_subset Finset.univ (fun i => b.repr ⟨u, hu⟩ i • (b i : A1 K).1) hx
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx'
  obtain ⟨i, hi⟩ := hx'
  have hc : b.repr ⟨u, hu⟩ i ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hi
    simp [linSupp, support_zero] at hi
  rw [linSupp_smul_of_ne_zero hc] at hi
  simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨i, hi⟩

/-- `Covers U a` means every subspace `W ≤ U` of dimension `i ≥ 1` has support size `≥ a i`. -/
def Covers (U : Submodule K (A1 K)) (a : ℕ → ℕ) : Prop :=
  ∀ W : Submodule K (A1 K), W ≤ U → 1 ≤ Module.finrank K W →
    ∀ S : Finset ℕ, setSupp W ⊆ (S : Set ℕ) → a (Module.finrank K W) ≤ S.card

lemma covers_mono {U : Submodule K (A1 K)} {a b : ℕ → ℕ} (hU : Covers U a)
    (hab : ∀ i, 1 ≤ i → b i ≤ a i) : Covers U b :=
  fun W hW hdim S hS => (hab _ hdim).trans (hU W hW hdim S hS)

lemma covers_of_le {V U : Submodule K (A1 K)} {a : ℕ → ℕ} (hVU : V ≤ U) (hU : Covers U a) :
    Covers V a :=
  fun W hW hdim S hS => hU W (hW.trans hVU) hdim S hS

lemma card_linSupp_ge_of_covers {U : Submodule K (A1 K)} {a : ℕ → ℕ} (hU : Covers U a)
    {u : A1 K} (hu : u ∈ U) (hne : u ≠ 0) : a 1 ≤ (linSupp u.1).card := by
  have hle : Submodule.span K ({u} : Set (A1 K)) ≤ U :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu)
  have hdim : Module.finrank K (Submodule.span K ({u} : Set (A1 K))) = 1 :=
    finrank_span_singleton hne
  have hsub : setSupp (Submodule.span K ({u} : Set (A1 K))) ⊆ (linSupp u.1 : Set ℕ) := by
    rintro x ⟨v, hv, hx⟩
    rw [Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    by_cases hc : c = 0
    · simp [hc, linSupp, support_zero] at hx
    · exact (linSupp_smul_of_ne_zero hc u.1) ▸ hx
  have := hU _ hle (by omega) (linSupp u.1) hsub
  rwa [hdim] at this

/-- Over an infinite field, a vector space is not a finite union of proper subspaces. -/
lemma exists_notMem_biUnion_proper_subspaces [Infinite K] {V : Type*} [AddCommGroup V] [Module K V]
    {α : Type*} (s : Finset α) (P : α → Submodule K V) (hP : ∀ i ∈ s, P i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ s, v ∉ P i := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun _ h => by simp at h⟩
  | @insert a s ha ih =>
    obtain ⟨v, hv⟩ := ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
    by_cases hva : v ∉ P a
    · refine ⟨v, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hva
      · exact hv i his
    · push Not at hva
      have hne : P a ≠ ⊤ := hP a (Finset.mem_insert_self a s)
      obtain ⟨w, hw⟩ : ∃ w : V, w ∉ P a := by
        by_contra h
        push Not at h
        exact hne (Submodule.eq_top_iff'.mpr h)
      have huniq : ∀ i ∈ s, ∀ c₁ c₂ : K, w + c₁ • v ∈ P i → w + c₂ • v ∈ P i → c₁ = c₂ := by
        intro i hi c₁ c₂ h1 h2
        by_contra hne_c
        have hdiff : (c₁ - c₂) • v ∈ P i := by
          have := (P i).sub_mem h1 h2
          simpa [sub_smul] using this
        have hvmem : v ∈ P i := by
          have := (P i).smul_mem (c₁ - c₂)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne_c), one_smul] at this
        exact hv i hi hvmem
      let bad : Finset K := s.biUnion fun i =>
        if h : ∃ c : K, w + c • v ∈ P i then {Classical.choose h} else ∅
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
      refine ⟨w + c • v, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · intro hmem
        have hw' : w ∈ P i := by
          have := (P i).sub_mem hmem ((P i).smul_mem c hva)
          simpa using this
        exact hw hw'
      · intro hmem
        have hex : ∃ c' : K, w + c' • v ∈ P i := ⟨c, hmem⟩
        have heq : c = Classical.choose hex := huniq i his c _ hmem (Classical.choose_spec hex)
        apply hc
        rw [Finset.mem_biUnion]
        refine ⟨i, his, ?_⟩
        rw [dite_eq_left hex, Finset.mem_singleton]
        exact heq

/-- Yang Yu [Yu25], Lemma 6: subspace extraction preserving shifted minimum support. -/
lemma lemma_6 [Infinite K] (U : Submodule K (A1 K)) [FiniteDimensional K U]
    {n : ℕ} (hn : Module.finrank K U = n) {a : ℕ → ℕ}
    (ha_pos : ∀ i, 1 ≤ i → 1 ≤ a i)
    (ha_mono : ∀ i j, 1 ≤ i → i < j → a i < a j)
    (hU : Covers U a) :
    ∀ m ≤ n, ∃ Um : Submodule K (A1 K), Um ≤ U ∧ Module.finrank K Um = m ∧
      Covers Um (fun i => a (n - m + i)) := by
  classical
  intro m hm
  induction m with
  | zero =>
    refine ⟨⊥, bot_le, finrank_bot K (A1 K), ?_⟩
    intro W hW hdim
    have hWbot : W = ⊥ := le_bot_iff.mp hW
    rw [hWbot, finrank_bot] at hdim
    omega
  | succ m ih =>
    obtain ⟨Um, hUm_le, hUm_dim, hUm_cov⟩ := ih (by omega)
    have hfinU : (setSupp U).Finite := setSupp_finite U
    let SU : Finset ℕ := hfinU.toFinset
    let target : ℕ := a (n - m) - 1
    let cands : Finset (Finset ℕ) := SU.powersetCard target
    let Um_sub : Submodule K U := Um.comap U.subtype
    have hUm_sub_dim : Module.finrank K Um_sub = m := by
      have hmap : Um_sub.map U.subtype = Um := Submodule.map_comap_eq_self (by simpa using hUm_le)
      rw [← hUm_dim, ← hmap]
      exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.subtype U.injective_subtype Um_sub)
    have hUm_proper : Um_sub ≠ ⊤ := by
      intro htop
      have : Module.finrank K Um_sub = n := by rw [htop, finrank_top, hn]
      omega
    let VS (S : Finset ℕ) : Submodule K U :=
      { carrier := {v : U | ∃ u ∈ Um, linSupp (v.1.1 + u.1) ⊆ S}
        zero_mem' := ⟨0, Um.zero_mem, by simp [linSupp, support_zero]⟩
        add_mem' := by
          rintro v₁ v₂ ⟨u₁, hu₁, h₁⟩ ⟨u₂, hu₂, h₂⟩
          refine ⟨u₁ + u₂, Um.add_mem hu₁ hu₂, ?_⟩
          have heq : (v₁ + v₂).1.1 + (u₁ + u₂).1 = (v₁.1.1 + u₁.1) + (v₂.1.1 + u₂.1) := by
            simp [add_assoc, add_left_comm]
          rw [heq]
          exact (linSupp_add_subset _ _).trans (Finset.union_subset h₁ h₂)
        smul_mem' := by
          rintro c v ⟨u, hu, h⟩
          by_cases hc : c = 0
          · subst hc; exact ⟨0, Um.zero_mem, by simp [linSupp, support_zero]⟩
          · refine ⟨c • u, Um.smul_mem c hu, ?_⟩
            have heq : (c • v).1.1 + (c • u).1 = c • (v.1.1 + u.1) := by simp [smul_add]
            rw [heq, linSupp_smul_of_ne_zero hc]
            exact h }
    have hVS_proper : ∀ S ∈ cands, VS S ≠ ⊤ := by
      intro S hS htop
      have hScard : S.card = target := (Finset.mem_powersetCard.mp hS).2
      obtain ⟨W, hW_compl⟩ := Submodule.exists_isCompl Um_sub
      have hW_dim : Module.finrank K W = n - m := by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq Um_sub W
        rw [hW_compl.sup_eq_top, hW_compl.inf_eq_bot, finrank_top, finrank_bot, hn, hUm_sub_dim] at hadd
        omega
      have : Module.Free K W := Module.Free.of_divisionRing K W
      obtain ⟨bW, -⟩ : ∃ b : Module.Basis (Fin (Module.finrank K W)) K W, True :=
        ⟨Module.finBasis K W, trivial⟩
      have hchoose : ∀ i : Fin (Module.finrank K W), ∃ u : A1 K, u ∈ Um ∧ linSupp ((bW i : U).1.1 + u.1) ⊆ S := by
        intro i
        have hmem : (bW i : U) ∈ VS S := by rw [htop]; trivial
        exact hmem
      choose u hu_mem hu_supp using hchoose
      let f : Fin (Module.finrank K W) → A1 K := fun i => (bW i : U).1 + u i
      have hf_mem : ∀ i, f i ∈ U := fun i => U.add_mem (bW i : U).2 (hUm_le (hu_mem i))
      have hf_indep : LinearIndependent K f := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsumU : (∑ i, g i • (bW i : U)) ∈ Um_sub := by
          show (∑ i, g i • (bW i : U)).1 ∈ Um
          have h1 : (∑ i, g i • (bW i : U)).1 + (∑ i, g i • u i) = 0 := by
            have : (∑ i, g i • f i) = 0 := hg
            simpa [f, smul_add, Finset.sum_add_distrib, Submodule.coe_sum, Submodule.coe_smul] using this
          have heq : (∑ i, g i • (bW i : U)).1 = -(∑ i, g i • u i) := eq_neg_of_add_eq_zero_left h1
          rw [heq]
          exact Um.neg_mem (Um.sum_mem fun i _ => Um.smul_mem _ (hu_mem i))
        have hsumW : (∑ i, g i • (bW i : U)) ∈ W :=
          W.sum_mem fun i _ => W.smul_mem _ (bW i).2
        have hzero : (∑ i, g i • (bW i : U)) = 0 := by
          have hmem : (∑ i, g i • (bW i : U)) ∈ Um_sub ⊓ W := ⟨hsumU, hsumW⟩
          rwa [hW_compl.inf_eq_bot, Submodule.mem_bot] at hmem
        have hzeroW : (∑ i, g i • bW i) = 0 := by
          apply Subtype.ext
          simpa [Submodule.coe_sum, SetLike.val_smul] using hzero
        intro i
        have := congrArg (fun x => bW.repr x i) hzeroW
        simpa [map_sum, map_smul, Finsupp.single_apply] using this
      let V' : Submodule K (A1 K) := Submodule.span K (Set.range f)
      have hV'_le : V' ≤ U := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hf_mem i)
      have hV'_dim : Module.finrank K V' = n - m := by
        rw [finrank_span_eq_card hf_indep, Fintype.card_fin, hW_dim]
      have hV'_supp : setSupp V' ⊆ (S : Set ℕ) := by
        rintro x ⟨v, hv, hx⟩
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv
        obtain ⟨c, rfl⟩ := hv
        have hval : (c.sum fun i a => a • f i).1 = ∑ i ∈ c.support, c i • (f i).1 := by
          simp [Finsupp.sum]
        rw [hval] at hx
        have hx' := linSupp_sum_subset c.support (fun i => c i • (f i).1) hx
        simp only [Finset.mem_biUnion] at hx'
        obtain ⟨i, hi, hxi⟩ := hx'
        rw [linSupp_smul_of_ne_zero (Finsupp.mem_support_iff.mp hi)] at hxi
        exact hu_supp i hxi
      have hbound := hU V' hV'_le (by omega) S hV'_supp
      rw [hV'_dim, hScard] at hbound
      have hpos := ha_pos (n - m) (by omega)
      omega
    -- Collect all proper subspaces: Option (Finset ℕ), with none ↦ Um_sub and some S ↦ VS S
    let idx : Finset (Option (Finset ℕ)) := insert none (cands.image some)
    let P : Option (Finset ℕ) → Submodule K U
      | none => Um_sub
      | some S => VS S
    have hP_proper : ∀ i ∈ idx, P i ≠ ⊤ := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | himg
      · exact hUm_proper
      · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp himg
        exact hVS_proper S hS
    obtain ⟨v, hv⟩ := exists_notMem_biUnion_proper_subspaces idx P hP_proper
    have hv_notUm : v.1 ∉ Um := hv none (Finset.mem_insert_self none _)
    let U' : Submodule K (A1 K) := Um ⊔ Submodule.span K ({v.1} : Set (A1 K))
    have hU'_le : U' ≤ U := sup_le hUm_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2))
    have hv_ne0 : v.1 ≠ 0 := fun h0 => hv_notUm (h0 ▸ Um.zero_mem)
    have hinf_bot : Um ⊓ Submodule.span K ({v.1} : Set (A1 K)) = ⊥ := by
      rw [eq_bot_iff]
      intro w ⟨hwUm, hwv⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hwv
      obtain ⟨c, rfl⟩ := hwv
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        have : v.1 ∈ Um := by
          have := Um.smul_mem c⁻¹ hwUm
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
        exact hv_notUm this
    have hU'_dim : Module.finrank K U' = m + 1 := by
      have : FiniteDimensional K Um := Submodule.finiteDimensional_of_le hUm_le
      have : FiniteDimensional K (Submodule.span K ({v.1} : Set (A1 K))) :=
        Submodule.finiteDimensional_of_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2))
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq Um (Submodule.span K ({v.1} : Set (A1 K)))
      rw [hinf_bot, finrank_bot, add_zero, hUm_dim, finrank_span_singleton hv_ne0] at hadd
      exact hadd
    refine ⟨U', hU'_le, hU'_dim, ?_⟩
    intro H hH_le hH_dim S hH_supp
    have : FiniteDimensional K U' := Submodule.finiteDimensional_of_le hU'_le
    have : FiniteDimensional K H := Submodule.finiteDimensional_of_le (hH_le.trans hU'_le)
    have : FiniteDimensional K Um := Submodule.finiteDimensional_of_le hUm_le
    set h := Module.finrank K H
    by_cases hh1 : h = 1
    · -- Dimension 1: pick nonzero w ∈ H
      rw [hh1]
      have hH_ne : H ≠ ⊥ := by
        intro hbot; change Module.finrank K H = 1 at hh1; rw [hbot, finrank_bot] at hh1; omega
      obtain ⟨w, hwH, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH_ne
      have hw_supp : linSupp w.1 ⊆ S := fun x hx => hH_supp ⟨w, hwH, hx⟩
      have hw_card : (linSupp w.1).card ≤ S.card := Finset.card_le_card hw_supp
      by_cases hwUm : w ∈ Um
      · dsimp only
        have h1 := card_linSupp_ge_of_covers hUm_cov hwUm hwne
        have hlt : a (n - (m + 1) + 1) < a (n - m + 1) := ha_mono _ _ (by omega) (by omega)
        omega
      · -- w ∈ U' \ Um, so w = u + c • v with c ≠ 0
        have hwU' : w ∈ U' := hH_le hwH
        rw [Submodule.mem_sup] at hwU'
        obtain ⟨u, huUm, y, hy, rfl⟩ := hwU'
        rw [Submodule.mem_span_singleton] at hy
        obtain ⟨c, rfl⟩ := hy
        have hc : c ≠ 0 := by
          intro hc0; subst hc0; simp [huUm] at hwUm
        have hcard_ge : a (n - m) ≤ (linSupp (u.1 + (c • v.1).1)).card := by
          by_contra hlt
          push Not at hlt
          -- linSupp (v + c⁻¹ • u) = linSupp (u + c • v) ⊆ SU and has card ≤ target
          have hvu_supp : linSupp (v.1.1 + (c⁻¹ • u).1) = linSupp (u.1 + (c • v.1).1) := by
            have heq : v.1.1 + (c⁻¹ • u).1 = c⁻¹ • (u.1 + (c • v.1).1) := by
              simp [smul_add, smul_smul, inv_mul_cancel₀ hc, add_comm]
            rw [heq, linSupp_smul_of_ne_zero (inv_ne_zero hc)]
          have hsubSU : linSupp (v.1.1 + (c⁻¹ • u).1) ⊆ SU := by
            intro x hx
            rw [hfinU.mem_toFinset]
            exact ⟨v.1 + c⁻¹ • u, U.add_mem v.2 (hUm_le (Um.smul_mem c⁻¹ huUm)), hx⟩
          have hSU_card : target ≤ SU.card := by
            have hU_sup := hU U le_rfl (by omega) SU (fun x hx => hfinU.mem_toFinset.mpr hx)
            rw [hn] at hU_sup
            have hle_an : a (n - m) ≤ a n := by
              by_cases hm0 : m = 0
              · simp [hm0]
              · exact le_of_lt (ha_mono (n - m) n (by omega) (by omega))
            omega
          -- Extend linSupp (v + c⁻¹ • u) to a subset T ⊆ SU of cardinality target
          have hdiff_card : target - (linSupp (v.1.1 + (c⁻¹ • u).1)).card ≤ (SU \ linSupp (v.1.1 + (c⁻¹ • u).1)).card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubSU]; omega
          obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hdiff_card
          let T := linSupp (v.1.1 + (c⁻¹ • u).1) ∪ R
          have hsubT : linSupp (v.1.1 + (c⁻¹ • u).1) ⊆ T := Finset.subset_union_left
          have hTsubSU : T ⊆ SU := Finset.union_subset hsubSU (hRsub.trans Finset.sdiff_subset)
          have hdisj : Disjoint (linSupp (v.1.1 + (c⁻¹ • u).1)) R :=
            Finset.disjoint_sdiff.mono_right hRsub
          have hTcard : T.card = target := by
            rw [Finset.card_union_of_disjoint hdisj, hRcard, hvu_supp]; omega
          have hT_mem : T ∈ cands := Finset.mem_powersetCard.mpr ⟨hTsubSU, hTcard⟩
          have hv_notT := hv (some T) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hT_mem))
          exact hv_notT ⟨c⁻¹ • u, Um.smul_mem c⁻¹ huUm, hsubT⟩
        dsimp only
        have heq_idx : n - (m + 1) + 1 = n - m := by omega
        rw [heq_idx]
        exact hcard_ge.trans hw_card
    · -- Dimension h ≥ 2: use H ⊓ Um
      have hh2 : 2 ≤ h := by omega
      have hsup_le : H ⊔ Um ≤ U' := sup_le hH_le le_sup_left
      have hsup_dim : Module.finrank K ↥(H ⊔ Um) ≤ m + 1 := by
        calc Module.finrank K ↥(H ⊔ Um) ≤ Module.finrank K U' := Submodule.finrank_mono hsup_le
          _ = m + 1 := hU'_dim
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq H Um
      have hinf_ge : h - 1 ≤ Module.finrank K ↥(H ⊓ Um) := by
        rw [hUm_dim] at hgrass; omega
      have hinf_supp : setSupp (H ⊓ Um) ⊆ (S : Set ℕ) :=
        (setSupp_mono inf_le_left).trans hH_supp
      have hcov_inf := hUm_cov (H ⊓ Um) inf_le_right (by omega) S hinf_supp
      have hidx_le : n - (m + 1) + h ≤ n - m + Module.finrank K ↥(H ⊓ Um) := by omega
      have ha_le : a (n - (m + 1) + h) ≤ a (n - m + Module.finrank K ↥(H ⊓ Um)) := by
        by_cases heq : n - (m + 1) + h = n - m + Module.finrank K ↥(H ⊓ Um)
        · rw [heq]
        · exact le_of_lt (ha_mono _ _ (by omega) (by omega))
      exact ha_le.trans hcov_inf

/-! ### Section 5: Ideal `InIm`, `prodSq`, Adapted Bases, and Theorem 7 -/

/-- `InIm U f` means `f` lies in the ideal of `SFAlg K` generated by the linear form space `U`. -/
def InIm (U : Submodule K (A1 K)) (f : SFAlg K) : Prop :=
  f ∈ Ideal.span ((fun u : A1 K => u.1) '' (U : Set (A1 K)))

lemma inIm_zero (U : Submodule K (A1 K)) : InIm U 0 := Ideal.zero_mem _

lemma inIm_add {U : Submodule K (A1 K)} {f g : SFAlg K} (hf : InIm U f) (hg : InIm U g) :
    InIm U (f + g) := Ideal.add_mem _ hf hg

lemma inIm_neg {U : Submodule K (A1 K)} {f : SFAlg K} (hf : InIm U f) : InIm U (-f) :=
  Submodule.neg_mem _ hf

lemma inIm_sub {U : Submodule K (A1 K)} {f g : SFAlg K} (hf : InIm U f) (hg : InIm U g) :
    InIm U (f - g) := Ideal.sub_mem _ hf hg

lemma inIm_mul_left {U : Submodule K (A1 K)} (a : SFAlg K) {f : SFAlg K} (hf : InIm U f) :
    InIm U (a * f) := Ideal.mul_mem_left _ a hf

lemma inIm_mul_right {U : Submodule K (A1 K)} {f : SFAlg K} (hf : InIm U f) (a : SFAlg K) :
    InIm U (f * a) := Ideal.mul_mem_right a _ hf

lemma inIm_smul {U : Submodule K (A1 K)} (c : K) {f : SFAlg K} (hf : InIm U f) :
    InIm U (c • f) := by
  have : c • f = (c • (1 : SFAlg K)) * f := by rw [smul_mul_assoc, one_mul]
  rw [this]
  exact inIm_mul_left _ hf

lemma inIm_of_mem {U : Submodule K (A1 K)} {u : A1 K} (hu : u ∈ U) : InIm U u.1 :=
  Ideal.subset_span ⟨u, hu, rfl⟩

lemma inIm_mono {V U : Submodule K (A1 K)} (h : V ≤ U) {f : SFAlg K} (hf : InIm V f) :
    InIm U f :=
  Ideal.span_mono (Set.image_mono h) hf

lemma inIm_of_sum {n : ℕ} {U : Submodule K (A1 K)} {v : Fin n → A1 K} (hv : ∀ i, v i ∈ U)
    (a : Fin n → SFAlg K) : InIm U (∑ i, a i * (v i).1) :=
  Submodule.sum_mem _ fun i _ => inIm_mul_left (a i) (inIm_of_mem (hv i))

lemma inIm_iff_exists_sum {n : ℕ} {U : Submodule K (A1 K)} {v : Fin n → A1 K}
    (hspan : U = Submodule.span K (Set.range v)) (f : SFAlg K) :
    InIm U f ↔ ∃ a : Fin n → SFAlg K, f = ∑ i, a i * (v i).1 := by
  constructor
  · intro hf
    -- Show the ideal generated by U is contained in the ideal generated by {v i}
    let I : Ideal (SFAlg K) :=
      { carrier := {g | ∃ a : Fin n → SFAlg K, g = ∑ i, a i * (v i).1}
        add_mem' := by
          rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
          exact ⟨fun i => a i + b i, by simp [add_mul, Finset.sum_add_distrib]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c _ ⟨a, rfl⟩
          exact ⟨fun i => c * a i, by simp [Finset.mul_sum, mul_assoc]⟩ }
    have hle : Ideal.span ((fun u : A1 K => u.1) '' (U : Set (A1 K))) ≤ I := by
      rw [Ideal.span_le]
      rintro _ ⟨u, hu, rfl⟩
      rw [SetLike.mem_coe, hspan, Finsupp.mem_span_range_iff_exists_finsupp] at hu
      obtain ⟨c, rfl⟩ := hu
      refine ⟨fun i => c i • (1 : SFAlg K), ?_⟩
      have hval : (c.sum fun i a => a • v i).1 = ∑ i : Fin n, c i • (v i).1 := by
        rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
        simp
      dsimp only
      rw [hval]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, one_mul]
    exact hle hf
  · rintro ⟨a, rfl⟩
    refine inIm_of_sum (fun i => ?_) a
    rw [hspan]
    exact Submodule.subset_span ⟨i, rfl⟩

lemma inIm_homog_exists_sum {n d : ℕ} {U : Submodule K (A1 K)} {v : Fin n → A1 K}
    (hspan : U = Submodule.span K (Set.range v)) {f : SFAlg K}
    (hf_hom : IsHomog (d + 1) f) (hf : InIm U f) :
    ∃ a : Fin n → SFAlg K, (∀ i, IsHomog d (a i)) ∧ f = ∑ i, a i * (v i).1 := by
  obtain ⟨a, rfl⟩ := (inIm_iff_exists_sum hspan f).mp hf
  refine ⟨fun i => proj d (a i), fun i => isHomog_proj d (a i), ?_⟩
  have h1 := proj_of_isHomog hf_hom
  rw [proj_sum] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact proj_mul_of_isHomog_right d (a i) (v i).2

lemma eq_zero_of_isHomog_zero_of_inIm {U : Submodule K (A1 K)} [FiniteDimensional K U]
    {f : SFAlg K} (hf0 : IsHomog 0 f) (hf : InIm U f) : f = 0 := by
  obtain ⟨b, -⟩ : ∃ b : Module.Basis (Fin (Module.finrank K U)) K U, True :=
    ⟨Module.finBasis K U, trivial⟩
  let v : Fin (Module.finrank K U) → A1 K := fun i => (b i : A1 K)
  have hspan : U = Submodule.span K (Set.range v) := by
    apply le_antisymm
    · intro u hu
      have hu_eq : (⟨u, hu⟩ : U) = ∑ i, b.repr ⟨u, hu⟩ i • b i := (b.sum_repr ⟨u, hu⟩).symm
      have h1 : u = ∑ i, b.repr ⟨u, hu⟩ i • v i := by
        have := congrArg Subtype.val hu_eq
        simpa only [Submodule.coe_sum, SetLike.val_smul] using this
      rw [h1]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b i).2)
  obtain ⟨a, rfl⟩ := (inIm_iff_exists_sum hspan f).mp hf
  have h1 := proj_of_isHomog hf0
  rw [proj_sum] at h1
  rw [← h1]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact proj_mul_lt_of_isHomog_right (by omega : 0 < 1) (a i) (v i).2

lemma inIm_E {U : Submodule K (A1 K)} [FiniteDimensional K U] (x : ℕ) {f : SFAlg K}
    (hf : InIm U f) : InIm (U.map (E_lin x)) (E x f) := by
  obtain ⟨b, -⟩ : ∃ b : Module.Basis (Fin (Module.finrank K U)) K U, True :=
    ⟨Module.finBasis K U, trivial⟩
  let v : Fin (Module.finrank K U) → A1 K := fun i => (b i : A1 K)
  have hspan : U = Submodule.span K (Set.range v) := by
    apply le_antisymm
    · intro u hu
      have hu_eq : (⟨u, hu⟩ : U) = ∑ i, b.repr ⟨u, hu⟩ i • b i := (b.sum_repr ⟨u, hu⟩).symm
      have h1 : u = ∑ i, b.repr ⟨u, hu⟩ i • v i := by
        have := congrArg Subtype.val hu_eq
        simpa only [Submodule.coe_sum, SetLike.val_smul] using this
      rw [h1]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b i).2)
  obtain ⟨a, rfl⟩ := (inIm_iff_exists_sum hspan f).mp hf
  rw [E_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [E_mul]
  exact inIm_mul_left _ (inIm_of_mem (u := E_lin x (v i)) ⟨v i, (b i).2, rfl⟩)

/-- Product of squares of a finite family of linear forms: `∏ i, (b i)^2`. -/
def prodSq {n : ℕ} (b : Fin n → A1 K) : SFAlg K := ∏ i, (b i).1 ^ 2

lemma isHomog_prodSq {n : ℕ} (b : Fin n → A1 K) : IsHomog (2 * n) (prodSq b) := by
  have h : ∀ (s : Finset (Fin n)), IsHomog (2 * s.card) (∏ i ∈ s, (b i).1 ^ 2) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simpa using isHomog_one
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_add, mul_one, add_comm]
      exact isHomog_mul (isHomog_pow (b a).2 2) ih
  simpa [prodSq] using h Finset.univ

/-- Key basis-invariance lemma: in characteristic 3, if every `w i` is a linear combination
of `b 0, ..., b (n-1)`, then `prodSq w` is a scalar multiple of `prodSq b`. -/
lemma prodSq_eq_smul_of_mem_span [CharP K 3] {n : ℕ} (b w : Fin n → A1 K)
    (hw : ∀ i, w i ∈ Submodule.span K (Set.range b)) :
    ∃ α : K, prodSq w = α • prodSq b := by
  classical
  have hcoeff : ∀ i, ∃ c : Fin n → K, (w i).1 = ∑ j, c j • (b j).1 := by
    intro i
    have hwi := hw i
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hwi
    obtain ⟨c, hc⟩ := hwi
    refine ⟨fun j => c j, ?_⟩
    rw [← hc, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  choose c hc using hcoeff
  have hprod : prodSq w = ∏ p : Fin n × Fin 2, ∑ j : Fin n, c p.1 j • (b j).1 := by
    rw [prodSq, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_two, ← sq, hc i]
  rw [hprod, Fintype.prod_sum]
  -- Each φ : (Fin n × Fin 2) → Fin n gives either 0 (if some fiber has card ≥ 3) or a multiple of prodSq b
  have hterm : ∀ φ : (Fin n × Fin 2) → Fin n,
      ∃ α : K, (∏ p : Fin n × Fin 2, c p.1 (φ p) • (b (φ p)).1) = α • prodSq b := by
    intro φ
    have hpull : ∀ (s : Finset (Fin n × Fin 2)),
        (∏ p ∈ s, c p.1 (φ p) • (b (φ p)).1) =
          (∏ p ∈ s, c p.1 (φ p)) • (∏ p ∈ s, (b (φ p)).1) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih,
          smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [hpull Finset.univ]
    have hgroup : (∏ p : Fin n × Fin 2, (b (φ p)).1) =
        ∏ j : Fin n, (b j).1 ^ (Finset.univ.filter fun p : Fin n × Fin 2 => φ p = j).card := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := φ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hconst : ∀ p ∈ Finset.univ.filter (fun p : Fin n × Fin 2 => φ p = j),
          (b (φ p)).1 = (b j).1 := fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    rw [hgroup]
    by_cases hall : ∀ j : Fin n, (Finset.univ.filter fun p : Fin n × Fin 2 => φ p = j).card = 2
    · refine ⟨∏ p : Fin n × Fin 2, c p.1 (φ p), ?_⟩
      congr 1
      rw [prodSq]
      exact Finset.prod_congr rfl fun j _ => by rw [hall j]
    · -- Since ∑ j, card(fiber j) = 2 * n, if not all equal 2 then some fiber has card ≥ 3!
      have hsum_card : ∑ j : Fin n, (Finset.univ.filter fun p : Fin n × Fin 2 => φ p = j).card = 2 * n := by
        have h1 := Finset.card_eq_sum_card_fiberwise (f := φ) (s := (Finset.univ : Finset (Fin n × Fin 2)))
          (t := (Finset.univ : Finset (Fin n))) (fun _ _ => Finset.mem_univ _)
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at h1
        exact h1.symm
      have hex3 : ∃ j : Fin n, 3 ≤ (Finset.univ.filter fun p : Fin n × Fin 2 => φ p = j).card := by
        by_contra hno
        push Not at hno
        have hle : ∀ j : Fin n, (Finset.univ.filter fun p : Fin n × Fin 2 => φ p = j).card ≤ 2 :=
          fun j => by have := hno j; omega
        apply hall
        intro j
        by_contra hne
        have hlt : (Finset.univ.filter fun p : Fin n × Fin 2 => φ p = j).card < 2 := by
          have := hle j; omega
        have hsum_lt : ∑ i : Fin n, (Finset.univ.filter fun p : Fin n × Fin 2 => φ p = i).card <
            ∑ _i : Fin n, 2 :=
          Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, hlt⟩
        simp [Finset.sum_const] at hsum_lt
        omega
      obtain ⟨j₀, hj₀⟩ := hex3
      have hpow0 : (b j₀).1 ^ (Finset.univ.filter fun p : Fin n × Fin 2 => φ p = j₀).card = 0 := by
        have hk : (Finset.univ.filter fun p : Fin n × Fin 2 => φ p = j₀).card =
            3 + ((Finset.univ.filter fun p : Fin n × Fin 2 => φ p = j₀).card - 3) := by omega
        rw [hk, pow_add, linForm_pow_three (b j₀).2, zero_mul]
      refine ⟨0, ?_⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hpow0, smul_zero, zero_smul]
  choose α hα using hterm
  refine ⟨∑ φ : (Fin n × Fin 2) → Fin n, α φ, ?_⟩
  simp_rw [hα]
  rw [Finset.sum_smul]

lemma prodSq_mul_eq_zero_iff [CharP K 3] {n : ℕ} {U : Submodule K (A1 K)}
    {b b' : Fin n → A1 K} (hb : U = Submodule.span K (Set.range b))
    (hb' : U = Submodule.span K (Set.range b')) (f : SFAlg K) :
    f * prodSq b = 0 ↔ f * prodSq b' = 0 := by
  have h1 : ∃ α : K, prodSq b' = α • prodSq b :=
    prodSq_eq_smul_of_mem_span b b' (fun i => by rw [← hb, hb']; exact Submodule.subset_span ⟨i, rfl⟩)
  have h2 : ∃ β : K, prodSq b = β • prodSq b' :=
    prodSq_eq_smul_of_mem_span b' b (fun i => by rw [← hb', hb]; exact Submodule.subset_span ⟨i, rfl⟩)
  constructor
  · intro hf
    obtain ⟨α, hα⟩ := h1
    rw [hα, mul_smul_comm, hf, smul_zero]
  · intro hf
    obtain ⟨β, hβ⟩ := h2
    rw [hβ, mul_smul_comm, hf, smul_zero]

lemma exists_mul_prodSq_iff [CharP K 3] {n : ℕ} {U : Submodule K (A1 K)}
    {b b' : Fin n → A1 K} (hb : U = Submodule.span K (Set.range b))
    (hb' : U = Submodule.span K (Set.range b')) (f : SFAlg K) :
    (∃ d, f = d * prodSq b) ↔ (∃ d, f = d * prodSq b') := by
  have h1 : ∃ α : K, prodSq b' = α • prodSq b :=
    prodSq_eq_smul_of_mem_span b b' (fun i => by rw [← hb, hb']; exact Submodule.subset_span ⟨i, rfl⟩)
  have h2 : ∃ β : K, prodSq b = β • prodSq b' :=
    prodSq_eq_smul_of_mem_span b' b (fun i => by rw [← hb', hb]; exact Submodule.subset_span ⟨i, rfl⟩)
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨β, hβ⟩ := h2
    exact ⟨β • d, by rw [hβ, mul_smul_comm, smul_mul_assoc]⟩
  · rintro ⟨d, rfl⟩
    obtain ⟨α, hα⟩ := h1
    exact ⟨α • d, by rw [hα, mul_smul_comm, smul_mul_assoc]⟩

/-- Elimination `E_lin x` preserves dimension and decreases minimum support by at most 1
whenever every nonzero element of `U` has support size ≥ 2. -/
lemma map_E_lin_finrank_and_covers {U : Submodule K (A1 K)} [FiniteDimensional K U]
    {a : ℕ → ℕ} (ha2 : 2 ≤ a 1) (hU : Covers U a) (x : ℕ) :
    Module.finrank K ↥(U.map (E_lin x)) = Module.finrank K U ∧
    Covers (U.map (E_lin x)) (fun i => a i - 1) := by
  have hinj : ∀ u ∈ U, E_lin x u = 0 → u = 0 := by
    intro u hu h0
    by_contra hne
    have hcard := card_linSupp_ge_of_covers hU hu hne
    have hE0 : E x u.1 = 0 := congrArg Subtype.val h0
    have hsupp : (linSupp u.1).erase x = ∅ := by
      rw [← linSupp_E_of_isHomog_one u.2 x, hE0]
      simp [linSupp, support_zero]
    have hle1 : (linSupp u.1).card ≤ 1 := by
      by_cases hx : x ∈ linSupp u.1
      · have h2 := Finset.card_erase_add_one hx
        rw [hsupp, Finset.card_empty] at h2; omega
      · rw [Finset.erase_eq_of_notMem hx] at hsupp
        rw [hsupp, Finset.card_empty]; omega
    omega
  have hker : LinearMap.ker ((E_lin x).domRestrict U) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro ⟨u, hu⟩ hmem
    rw [LinearMap.mem_ker] at hmem
    exact Subtype.ext (hinj u hu hmem)
  have hrange : LinearMap.range ((E_lin x).domRestrict U) = U.map (E_lin x) := by
    ext v; simp [Submodule.mem_map]
  have hdim : Module.finrank K ↥(U.map (E_lin x)) = Module.finrank K U := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ((E_lin x).domRestrict U)
    rw [hrange, hker, finrank_bot, add_zero] at h1
    exact h1
  refine ⟨hdim, ?_⟩
  intro W' hW' hW'_dim S hS
  -- Pull back W' to W = U ⊓ W'.comap (E_lin x)
  let W : Submodule K (A1 K) := U ⊓ W'.comap (E_lin x)
  have hW_le : W ≤ U := inf_le_left
  have hW_map : W.map (E_lin x) = W' := by
    apply le_antisymm
    · rintro _ ⟨u, ⟨_, huW'⟩, rfl⟩; exact huW'
    · intro v hv
      obtain ⟨u, huU, rfl⟩ := hW' hv
      exact ⟨u, ⟨huU, hv⟩, rfl⟩
  have hW_dim : Module.finrank K W = Module.finrank K W' := by
    have hkerW : LinearMap.ker ((E_lin x).domRestrict W) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro ⟨u, hu⟩ hmem
      exact Subtype.ext (hinj u hu.1 hmem)
    have hrangeW : LinearMap.range ((E_lin x).domRestrict W) = W' := by
      rw [← hW_map]; ext v; simp [Submodule.mem_map]
    have h1 := LinearMap.finrank_range_add_finrank_ker ((E_lin x).domRestrict W)
    rw [hrangeW, hkerW, finrank_bot, add_zero] at h1
    exact h1.symm
  have hW_supp : setSupp W ⊆ ((insert x S : Finset ℕ) : Set ℕ) := by
    rintro y ⟨u, huW, hy⟩
    rw [Finset.mem_coe]
    by_cases hyx : y = x
    · exact hyx ▸ Finset.mem_insert_self x S
    · have hyE : y ∈ linSupp (E_lin x u).1 := by
        show y ∈ linSupp (E x u.1)
        rw [linSupp_E_of_isHomog_one u.2 x]
        exact Finset.mem_erase.mpr ⟨hyx, hy⟩
      have hmemW' : E_lin x u ∈ W' := huW.2
      exact Finset.mem_insert_of_mem (Finset.mem_coe.mp (hS ⟨E_lin x u, hmemW', hyE⟩))
  have hbound := hU W hW_le (by omega) (insert x S) hW_supp
  rw [hW_dim] at hbound
  have hcard_ins : (insert x S).card ≤ S.card + 1 := Finset.card_insert_le x S
  dsimp only
  omega

/-- Adapted basis lemma: given a finite-dimensional linear form space `U` of dim `n + 1` with
`Covers U a` (`1 ≤ a 1`), there exist a variable `x` and linear forms `u₀, u₁, ..., u_n`
with `D x u_i = 0` such that `{u₀ + X x, u₁, ..., u_n}` is a basis of `U`. -/
lemma exists_adapted_basis {n : ℕ} (U : Submodule K (A1 K)) [FiniteDimensional K U]
    (hdim : Module.finrank K U = n + 1) {a : ℕ → ℕ} (ha1 : 1 ≤ a 1) (hU : Covers U a) :
    ∃ (x : ℕ) (u : Fin (n + 1) → A1 K),
      (∀ i, D x (u i).1 = 0) ∧
      let v : Fin (n + 1) → A1 K := fun i =>
        if i = 0 then ⟨(u 0).1 + X x, isHomog_add (u 0).2 (isHomog_X x)⟩ else u i
      (∀ i, v i ∈ U) ∧ U = Submodule.span K (Set.range v) ∧ LinearIndependent K v := by
  classical
  have hne : U ≠ ⊥ := by intro h; rw [h, finrank_bot] at hdim; omega
  obtain ⟨w₀, hw₀U, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hsupp0 : 1 ≤ (linSupp w₀.1).card := ha1.trans (card_linSupp_ge_of_covers hU hw₀U hw₀ne)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (linSupp w₀.1).card)
  have hcx : w₀.1.coeff {x} ≠ 0 := (mem_linSupp_iff_of_isHomog_one w₀.2 x).mp hx
  let e₀ : A1 K := (w₀.1.coeff {x})⁻¹ • w₀
  have he₀U : e₀ ∈ U := U.smul_mem _ hw₀U
  have he₀c : e₀.1.coeff {x} = 1 := by simp [e₀, inv_mul_cancel₀ hcx]
  have he₀ne : e₀ ≠ 0 := by intro h0; have := congrArg (fun g : A1 K => g.1.coeff {x}) h0; simp [he₀c] at this
  -- Complement of K ∙ e₀ in U
  let L0 : Submodule K U := Submodule.span K ({(⟨e₀, he₀U⟩ : U)} : Set U)
  have hL0_dim : Module.finrank K L0 = 1 := finrank_span_singleton (by intro h; exact he₀ne (congrArg Subtype.val h))
  obtain ⟨W, hW_compl⟩ := Submodule.exists_isCompl L0
  have hW_dim : Module.finrank K W = n := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq L0 W
    rw [hW_compl.sup_eq_top, hW_compl.inf_eq_bot, finrank_top, finrank_bot, hdim, hL0_dim] at hadd
    omega
  have : Module.Free K W := Module.Free.of_divisionRing K W
  obtain ⟨bW, -⟩ : ∃ b : Module.Basis (Fin n) K W, True :=
    ⟨(Module.finBasis K W).reindex (finCongr hW_dim), trivial⟩
  -- Build u : Fin (n + 1) → A1 K
  let u : Fin (n + 1) → A1 K := Fin.cases (E_lin x e₀)
    (fun j => (bW j : U).1 - ((bW j : U).1.1.coeff {x}) • e₀)
  refine ⟨x, u, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · simp [u, E_lin]
    · intro j
      simp only [u, Fin.cases_succ, Submodule.coe_sub, SetLike.val_smul, D_sub, D_smul]
      rw [D_eq_smul_one_of_isHomog_one (bW j : U).1.2 x,
          D_eq_smul_one_of_isHomog_one e₀.2 x, he₀c, one_smul, sub_self]
  · intro i
    refine Fin.cases ?_ ?_ i
    · have heq : (⟨(u 0).1 + X x, isHomog_add (u 0).2 (isHomog_X x)⟩ : A1 K) = e₀ := by
        apply Subtype.ext
        have hd := decomp_E_D x e₀.1
        rw [D_eq_smul_one_of_isHomog_one e₀.2 x, he₀c, one_smul, one_mul] at hd
        simpa [u, E_lin] using hd.symm
      simpa [heq] using he₀U
    · intro j
      have hne0 : j.succ ≠ 0 := Fin.succ_ne_zero j
      simp only [ite_eq_right hne0, u, Fin.cases_succ]
      exact U.sub_mem (bW j : U).2 (U.smul_mem _ he₀U)
  · -- U = span (range v)
    let v : Fin (n + 1) → A1 K := fun i =>
      if i = 0 then ⟨(u 0).1 + X x, isHomog_add (u 0).2 (isHomog_X x)⟩ else u i
    have hv0 : v 0 = e₀ := by
      apply Subtype.ext
      have hd := decomp_E_D x e₀.1
      rw [D_eq_smul_one_of_isHomog_one e₀.2 x, he₀c, one_smul, one_mul] at hd
      simpa [v, u, E_lin] using hd.symm
    have hvs : ∀ j : Fin n, v j.succ = (bW j : U).1 - ((bW j : U).1.1.coeff {x}) • e₀ := by
      intro j; simp [v, u, Fin.succ_ne_zero]
    apply le_antisymm
    · intro w hwU
      have htop : (⟨w, hwU⟩ : U) ∈ L0 ⊔ W := by rw [hW_compl.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at htop
      obtain ⟨y, hyL0, z, hzW, hyz⟩ := htop
      rw [Submodule.mem_span_singleton] at hyL0
      obtain ⟨c₀, rfl⟩ := hyL0
      have hz_eq : (⟨z, hzW⟩ : W) = ∑ j : Fin n, bW.repr ⟨z, hzW⟩ j • bW j := (bW.sum_repr _).symm
      have hw_eq : w = c₀ • e₀ + ∑ j : Fin n, bW.repr ⟨z, hzW⟩ j • (bW j : U).1 := by
        have h1 : (⟨w, hwU⟩ : U) = c₀ • ⟨e₀, he₀U⟩ + z := hyz.symm
        have hzU : z = ∑ j : Fin n, bW.repr ⟨z, hzW⟩ j • (bW j : U) := by
          have := congrArg Subtype.val hz_eq
          simpa only [Submodule.coe_sum, SetLike.val_smul] using this
        rw [hzU] at h1
        have := congrArg Subtype.val h1
        simpa only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul] using this
      rw [hw_eq]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hv0 ▸ Submodule.subset_span ⟨0, rfl⟩)) ?_
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      have hb_eq : (bW j : U).1 = v j.succ + ((bW j : U).1.1.coeff {x}) • v 0 := by
        rw [hvs j, hv0, sub_add_cancel]
      rw [hb_eq]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨j.succ, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      show v i ∈ U
      refine Fin.cases ?_ ?_ i
      · exact hv0 ▸ he₀U
      · intro j; rw [hvs j]; exact U.sub_mem (bW j : U).2 (U.smul_mem _ he₀U)
  · -- LinearIndependent K v
    let v : Fin (n + 1) → A1 K := fun i =>
      if i = 0 then ⟨(u 0).1 + X x, isHomog_add (u 0).2 (isHomog_X x)⟩ else u i
    have hv0 : v 0 = e₀ := by
      apply Subtype.ext
      have hd := decomp_E_D x e₀.1
      rw [D_eq_smul_one_of_isHomog_one e₀.2 x, he₀c, one_smul, one_mul] at hd
      simpa [v, u, E_lin] using hd.symm
    have hvs : ∀ j : Fin n, v j.succ = (bW j : U).1 - ((bW j : U).1.1.coeff {x}) • e₀ := by
      intro j; simp [v, u, Fin.succ_ne_zero]
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ i : Fin (n + 1), g i • v i = 0 := hg
    have hsum : (g 0 - ∑ j : Fin n, g j.succ * (bW j : U).1.1.coeff {x}) • e₀ +
        ∑ j : Fin n, g j.succ • (bW j : U).1 = 0 := by
      rw [Fin.sum_univ_succ, hv0] at hg'
      simp_rw [hvs, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul] at hg'
      rw [sub_smul]
      abel_nf at hg' ⊢
      exact hg'
    have hmemL0 : (∑ j : Fin n, g j.succ • (bW j : U)) ∈ L0 := by
      rw [Submodule.mem_span_singleton]
      refine ⟨-(g 0 - ∑ j : Fin n, g j.succ * (bW j : U).1.1.coeff {x}), ?_⟩
      apply Subtype.ext
      have hsum' : (g 0 - ∑ j : Fin n, g j.succ * (bW j : U).1.1.coeff {x}) • e₀ +
          (∑ j : Fin n, g j.succ • (bW j : U)).1 = 0 := by
        simpa [Submodule.coe_sum] using hsum
      have h1 : (∑ j : Fin n, g j.succ • (bW j : U)).1 =
          -((g 0 - ∑ j : Fin n, g j.succ * (bW j : U).1.1.coeff {x}) • e₀) :=
        eq_neg_of_add_eq_zero_right hsum'
      change (-(g 0 - ∑ j : Fin n, g j.succ * (bW j : U).1.1.coeff {x})) • e₀ = (∑ j : Fin n, g j.succ • (bW j : U)).1
      rw [neg_smul, h1]
    have hmemW : (∑ j : Fin n, g j.succ • (bW j : U)) ∈ W :=
      W.sum_mem fun j _ => W.smul_mem _ (bW j).2
    have hzeroU : (∑ j : Fin n, g j.succ • (bW j : U)) = 0 := by
      have hmem : (∑ j : Fin n, g j.succ • (bW j : U)) ∈ L0 ⊓ W := ⟨hmemL0, hmemW⟩
      rwa [hW_compl.inf_eq_bot, Submodule.mem_bot] at hmem
    have hzeroW : (∑ j : Fin n, g j.succ • bW j) = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum] using hzeroU
    have hgs : ∀ j : Fin n, g j.succ = 0 := by
      intro j
      have := congrArg (fun z => bW.repr z j) hzeroW
      simpa [map_sum, map_smul, Finsupp.single_apply] using this
    intro i
    refine Fin.cases ?_ hgs i
    simp [hgs] at hsum
    exact hsum.resolve_right he₀ne

/-- Statement (A) of Yang Yu [Yu25], Theorem 7. -/
def StmtA (K : Type*) [Field K] (n k : ℕ) : Prop :=
  ∀ (U : Submodule K (A1 K)) [FiniteDimensional K U],
    Module.finrank K U = n →
    Covers U (fun i => 4 * i - 2 + 2 * k) →
    ∀ (b : Fin n → A1 K), U = Submodule.span K (Set.range b) →
    ∀ (f : SFAlg K), IsHomog k f → f * prodSq b = 0 → InIm U f

/-- Statement (B) of Yang Yu [Yu25], Theorem 7. -/
def StmtB (K : Type*) [Field K] (n k : ℕ) : Prop :=
  ∀ (U : Submodule K (A1 K)) [FiniteDimensional K U],
    Module.finrank K U = n →
    Covers U (fun i => 4 * i - 3 + 2 * k) →
    ∀ (b : Fin n → A1 K), U = Submodule.span K (Set.range b) →
    ∀ (f : SFAlg K), IsHomog (2 * n - 2 + k) f →
    (∀ u ∈ U, f * u.1 = 0) → ∃ d : SFAlg K, f = d * prodSq b

lemma prod_D_eq_zero {ι : Type*} (s : Finset ι) (x : ℕ) (g : ι → SFAlg K)
    (hg : ∀ i ∈ s, D x (g i) = 0) : D x (∏ i ∈ s, g i) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, D_mul, hg a (Finset.mem_insert_self a s),
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)), zero_mul, mul_zero, add_zero]

lemma D_sq_add_X [CharP K 3] (x : ℕ) {u : SFAlg K} (hDu : D x u = 0) :
    D x ((u + X x) ^ 2) = -u := by
  have hEu : E x u = u := E_eq_self_of_D_eq_zero hDu
  have h2 : (2 : SFAlg K) = -1 := two_eq_neg_one_of_char3
  rw [sq, D_mul, D_add, hDu, D_X_self, zero_add, one_mul, mul_one, E_add, hEu, E_X_self, add_zero]
  calc u + u = 2 * u := by ring
    _ = (-1) * u := by rw [h2]
    _ = -u := by ring

lemma sq_eq_mul_add_X (x : ℕ) (u : SFAlg K) : u ^ 2 = (u + X x) * (u - X x) := by
  calc u ^ 2 = u ^ 2 - X x * X x := by rw [X_mul_X, sub_zero]
    _ = (u + X x) * (u - X x) := by ring

lemma theorem_7_base [CharP K 3] (k : ℕ) : StmtB K 1 k ∧ StmtA K 1 k := by
  constructor
  · intro U _ hdim hcov b hspan f hf_hom hkill
    have hb0U : b 0 ∈ U := by rw [hspan]; exact Submodule.subset_span ⟨0, rfl⟩
    have hb0ne : b 0 ≠ 0 := by
      intro h0
      have hUbot : U = ⊥ := by
        rw [hspan, Submodule.span_eq_bot]
        rintro _ ⟨i, rfl⟩
        rw [Fin.eq_zero i, h0]
      rw [hUbot, finrank_bot] at hdim; omega
    have hsupp : 2 * k + 1 ≤ (linSupp (b 0).1).card := by
      have := card_linSupp_ge_of_covers hcov hb0U hb0ne
      omega
    have hf_hom' : IsHomog k f := by
      have heq : 2 * 1 - 2 + k = k := by omega
      rwa [heq] at hf_hom
    obtain ⟨g, _, _, hfg⟩ := (theorem_5 k).1 (b 0).1 f (b 0).2 hf_hom' hsupp (hkill (b 0) hb0U)
    exact ⟨g, by simpa [prodSq] using hfg⟩
  · intro U _ hdim hcov b hspan f hf_hom hkill
    have hb0U : b 0 ∈ U := by rw [hspan]; exact Submodule.subset_span ⟨0, rfl⟩
    have hb0ne : b 0 ≠ 0 := by
      intro h0
      have hUbot : U = ⊥ := by
        rw [hspan, Submodule.span_eq_bot]
        rintro _ ⟨i, rfl⟩
        rw [Fin.eq_zero i, h0]
      rw [hUbot, finrank_bot] at hdim; omega
    have hsupp : 2 * k + 2 ≤ (linSupp (b 0).1).card := by
      have := card_linSupp_ge_of_covers hcov hb0U hb0ne
      omega
    have hkill' : f * (b 0).1 ^ 2 = 0 := by simpa [prodSq] using hkill
    obtain ⟨g, _, _, hfg⟩ := (theorem_5 k).2 (b 0).1 f (b 0).2 hf_hom hsupp hkill'
    rw [hfg]
    exact inIm_mul_left g (inIm_of_mem hb0U)

/-- Step `B(n+1, k)` and `A(n, k)` imply `A(n+1, k)`. -/
lemma theorem_7_B_implies_A [CharP K 3] {n k : ℕ} (hn : 1 ≤ n)
    (hB : StmtB K (n + 1) k) (hAprev : StmtA K n k) : StmtA K (n + 1) k := by
  intro U _ hdim hcov b hspan f hf_hom hkill
  obtain ⟨x, u, hDu, hvU, hspan_v, hv_indep⟩ :=
    exists_adapted_basis U hdim (by omega) hcov
  let v : Fin (n + 1) → A1 K := fun i =>
    if i = 0 then ⟨(u 0).1 + X x, isHomog_add (u 0).2 (isHomog_X x)⟩ else u i
  have hv0_eq : (v 0).1 = (u 0).1 + X x := by simp [v]
  have hvs_eq : ∀ j : Fin n, v j.succ = u j.succ := fun j => by simp [v, Fin.succ_ne_zero]
  have hkill_v : f * prodSq v = 0 := (prodSq_mul_eq_zero_iff hspan hspan_v f).mp hkill
  -- Coefficient of {x} in (v 0).1 is 1
  have hv0_coeff : (v 0).1.coeff {x} = 1 := by
    have hD : D x (v 0).1 = 1 := by rw [hv0_eq, D_add, hDu 0, D_X_self, zero_add]
    have h1 := D_eq_smul_one_of_isHomog_one (v 0).2 x
    rw [hD] at h1
    have h2 := congrArg (fun g : SFAlg K => g.coeff ∅) h1
    simp [one_def] at h2
    exact h2.symm
  -- Let g = rem (v 0).1 x f
  let g : SFAlg K := rem (v 0).1 x f
  have hDg : D x g = 0 := D_rem (v 0).1 x f
  have hg_hom : IsHomog k g := isHomog_rem (v 0).2 x hf_hom
  have hfg_inIm : InIm U (f - g) := by
    rw [sub_rem_eq (v 0).2 (by rw [hv0_coeff]; exact one_ne_zero) f]
    exact inIm_smul _ (inIm_mul_left _ (inIm_of_mem (hvU 0)))
  -- Split prodSq v = (v 0).1^2 * P
  let uTail : Fin n → A1 K := fun j => u j.succ
  let P : SFAlg K := prodSq uTail
  have hprodSq_v : prodSq v = (v 0).1 ^ 2 * P := by
    rw [prodSq, Fin.prod_univ_succ]
    simp only [P, prodSq, uTail, hvs_eq]
  have hg_kill_v : g * prodSq v = 0 := by
    have hsub : (f - g) * prodSq v = 0 := by
      rw [sub_rem_eq (v 0).2 (by rw [hv0_coeff]; exact one_ne_zero) f, hprodSq_v]
      have hcube : (v 0).1 * (v 0).1 ^ 2 = 0 := by
        rw [← pow_succ', linForm_pow_three (v 0).2]
      rw [smul_mul_assoc, mul_assoc, ← mul_assoc (v 0).1, hcube, zero_mul, mul_zero, smul_zero]
    have : f * prodSq v - g * prodSq v = 0 := by rw [← sub_mul]; exact hsub
    rw [hkill_v, zero_sub, neg_eq_zero] at this
    exact this
  -- Take D x of g * (v 0).1 ^ 2 * P = 0 -> g * (u 0).1 * P = 0
  have hDP : D x P = 0 :=
    prod_D_eq_zero Finset.univ x (fun j => (uTail j).1 ^ 2) fun j _ => by
      rw [sq, D_mul, hDu j.succ, zero_mul, mul_zero, add_zero]
  have hg_u0_P : g * P * (u 0).1 = 0 := by
    have h0 : D x (g * (v 0).1 ^ 2 * P) = 0 := by
      rw [mul_assoc, ← hprodSq_v, hg_kill_v, D_zero]
    rw [D_mul, hDP, mul_zero, add_zero, E_eq_self_of_D_eq_zero hDP,
        D_mul, hDg, zero_mul, zero_add, E_eq_self_of_D_eq_zero hDg,
        hv0_eq, D_sq_add_X x (hDu 0)] at h0
    have hneg : -(g * P * (u 0).1) = 0 := by
      calc -(g * P * (u 0).1) = g * -(u 0).1 * P := by ring
        _ = 0 := h0
    exact neg_eq_zero.mp hneg
  -- E_x(U) has dim n+1, covers 4i - 3 + 2k, and is spanned by u
  have hE_info := map_E_lin_finrank_and_covers (by omega) hcov x
  have hEU_dim : Module.finrank K ↥(U.map (E_lin x)) = n + 1 := by rw [hE_info.1, hdim]
  have hEU_cov : Covers (U.map (E_lin x)) (fun i => 4 * i - 3 + 2 * k) :=
    covers_mono hE_info.2 (fun i hi => by omega)
  have hEv : ∀ i : Fin (n + 1), E_lin x (v i) = u i := by
    intro i
    apply Subtype.ext
    refine Fin.cases ?_ ?_ i
    · change E x (v 0).1 = (u 0).1
      rw [hv0_eq, E_add, E_eq_self_of_D_eq_zero (hDu 0), E_X_self, add_zero]
    · intro j
      change E x (v j.succ).1 = (u j.succ).1
      rw [hvs_eq j, E_eq_self_of_D_eq_zero (hDu j.succ)]
  have hEU_span : U.map (E_lin x) = Submodule.span K (Set.range u) := by
    rw [hspan_v, Submodule.map_span, ← Set.range_comp]
    have hcomp : E_lin x ∘ v = u := funext hEv
    rw [hcomp]
  -- Show g * P kills every w ∈ U.map (E_lin x)
  have hgP_kill : ∀ w ∈ U.map (E_lin x), g * P * w.1 = 0 := by
    intro w hw
    rw [hEU_span, Finsupp.mem_span_range_iff_exists_finsupp] at hw
    obtain ⟨c, rfl⟩ := hw
    have hval : (c.sum fun i a => a • u i).1 = ∑ i : Fin (n + 1), c i • (u i).1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]; simp
    rw [hval, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_smul_comm]
    refine Fin.cases ?_ ?_ i
    · rw [hg_u0_P, smul_zero]
    · intro j
      have hP_kill : P * (u j.succ).1 = 0 := by
        have hsplit := Finset.mul_prod_erase Finset.univ (fun r : Fin n => (uTail r).1 ^ 2) (Finset.mem_univ j)
        have hcube : (uTail j).1 ^ 2 * (uTail j).1 = 0 := by
          rw [← pow_succ, linForm_pow_three (uTail j).2]
        calc P * (u j.succ).1
            = ((uTail j).1 ^ 2 * ∏ r ∈ Finset.univ.erase j, (uTail r).1 ^ 2) * (uTail j).1 := by
                change (∏ r : Fin n, (uTail r).1 ^ 2) * (uTail j).1 = _; rw [← hsplit]
          _ = ((uTail j).1 ^ 2 * (uTail j).1) * ∏ r ∈ Finset.univ.erase j, (uTail r).1 ^ 2 := by ring
          _ = 0 := by rw [hcube, zero_mul]
      rw [mul_assoc, hP_kill, mul_zero, smul_zero]
  have hgP_hom : IsHomog (2 * (n + 1) - 2 + k) (g * P) := by
    have h1 := isHomog_mul hg_hom (isHomog_prodSq uTail)
    have hdeg : k + 2 * n = 2 * (n + 1) - 2 + k := by omega
    rwa [hdeg] at h1
  have : FiniteDimensional K ↥(U.map (E_lin x)) :=
    Module.Finite.map U (E_lin x)
  obtain ⟨h, hh_eq⟩ := hB (U.map (E_lin x)) hEU_dim hEU_cov u hEU_span (g * P) hgP_hom hgP_kill
  -- Replace h by homogeneous h' of degree k - 2 (or 0 if k ≤ 1)
  have hh'_exists : ∃ h' : SFAlg K, IsHomog k (g - h' * (u 0).1 ^ 2) ∧ (g - h' * (u 0).1 ^ 2) * P = 0 := by
    have hprodSq_u : prodSq u = (u 0).1 ^ 2 * P := by
      rw [prodSq, Fin.prod_univ_succ]; rfl
    by_cases hk : k ≤ 1
    · refine ⟨0, by simpa using hg_hom, ?_⟩
      simp only [zero_mul, sub_zero]
      have hproj := proj_of_isHomog hgP_hom
      rw [hh_eq, proj_mul_lt_of_isHomog_right (by omega : 2 * (n + 1) - 2 + k < 2 * (n + 1)) h (isHomog_prodSq u)] at hproj
      rw [hh_eq]; exact hproj.symm
    · let h' : SFAlg K := proj (k - 2) h
      have hh'_hom : IsHomog (k - 2) h' := isHomog_proj (k - 2) h
      have hmul_hom : IsHomog k (h' * (u 0).1 ^ 2) := by
        have h1 := isHomog_mul hh'_hom (isHomog_pow (u 0).2 2)
        have hdeg : k - 2 + 2 * 1 = k := by omega
        rwa [hdeg] at h1
      refine ⟨h', isHomog_sub hg_hom hmul_hom, ?_⟩
      have hproj := proj_of_isHomog hgP_hom
      have hdeg2 : 2 * (n + 1) - 2 + k = (k - 2) + 2 * (n + 1) := by omega
      rw [hh_eq, hdeg2, proj_mul_of_isHomog_right (k - 2) h (isHomog_prodSq u)] at hproj
      rw [sub_mul, mul_assoc, ← hprodSq_u, hproj, ← hh_eq, sub_self]
  obtain ⟨h', hh'_hom, hh'_kill⟩ := hh'_exists
  -- Apply StmtA n k to W = span(u 1, ..., u n) ≤ U
  let W : Submodule K (A1 K) := Submodule.span K (Set.range uTail)
  have hW_le : W ≤ U := Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    change u j.succ ∈ U
    rw [← hvs_eq j]
    exact hvU j.succ)
  have hW_indep : LinearIndependent K uTail := by
    have hcomp : uTail = v ∘ Fin.succ := funext fun j => (hvs_eq j).symm
    rw [hcomp]
    exact hv_indep.comp Fin.succ (Fin.succ_injective n)
  have hW_dim : Module.finrank K W = n := by
    rw [finrank_span_eq_card hW_indep, Fintype.card_fin]
  have : FiniteDimensional K W := Submodule.finiteDimensional_of_le hW_le
  have hW_inIm : InIm W (g - h' * (u 0).1 ^ 2) :=
    hAprev W hW_dim (covers_of_le hW_le hcov) uTail rfl _ hh'_hom hh'_kill
  have hU_sub : InIm U (g - h' * (u 0).1 ^ 2) := inIm_mono hW_le hW_inIm
  have hu0_sq_inIm : InIm U ((u 0).1 ^ 2) := by
    rw [sq_eq_mul_add_X x (u 0).1, ← hv0_eq]
    exact inIm_mul_right (inIm_of_mem (hvU 0)) _
  have hg_inIm : InIm U g := by
    have := inIm_add hU_sub (inIm_mul_left h' hu0_sq_inIm)
    simpa using this
  have := inIm_add hfg_inIm hg_inIm
  simpa using this

/-- Step `A(m+2, k-1)` (and `m+1` cases) imply `B(m+2, k)` (also covers `k = 0`). -/
lemma theorem_7_A_implies_B [Infinite K] [CharP K 3] {m k : ℕ}
    (hBprev : StmtB K (m + 1) (k + 2))
    (hAprev1 : StmtA K (m + 1) (k + 1))
    (hAprev0 : StmtA K (m + 1) k)
    (hAcurr : ∀ k', k' + 1 = k → StmtA K (m + 2) k') :
    StmtB K (m + 2) k := by
  intro U _ hdim hcov b hspan f hf_hom hkill
  -- 1. Extract V ≤ U of dim m + 1 with Covers V (4i + 1 + 2k) via Lemma 6
  obtain ⟨V, hV_le, hV_dim, hV_cov0⟩ := lemma_6 U hdim
    (fun i hi => by omega) (fun i j hi hij => by omega) hcov (m + 1) (by omega)
  have hV_cov : Covers V (fun i => 4 * i + 1 + 2 * k) :=
    covers_mono hV_cov0 (fun i hi => by
      have : m + 2 - (m + 1) + i = i + 1 := by omega
      rw [this]; omega)
  have : FiniteDimensional K V := Submodule.finiteDimensional_of_le hV_le
  -- 2. Choose adapted basis {uV 0 + X x, uV 1, ..., uV m} of V
  obtain ⟨x, uV, hDuV, hvVV, hspan_vV, hvV_indep⟩ :=
    exists_adapted_basis V hV_dim (by omega) hV_cov
  let vV : Fin (m + 1) → A1 K := fun i =>
    if i = 0 then ⟨(uV 0).1 + X x, isHomog_add (uV 0).2 (isHomog_X x)⟩ else uV i
  have hvV0_eq : (vV 0).1 = (uV 0).1 + X x := by simp [vV]
  have hvVs_eq : ∀ j : Fin m, vV j.succ = uV j.succ := fun j => by simp [vV, Fin.succ_ne_zero]
  have hvV0_D : D x (vV 0).1 = 1 := by rw [hvV0_eq, D_add, hDuV 0, D_X_self, zero_add]
  have hvV0_coeff : (vV 0).1.coeff {x} = 1 := by
    have h1 := D_eq_smul_one_of_isHomog_one (vV 0).2 x
    rw [hvV0_D] at h1
    have h2 := congrArg (fun g : SFAlg K => g.coeff ∅) h1
    simp [one_def] at h2
    exact h2.symm
  -- 3. Pick un ∈ U \ V with D x un.1 = 0
  have hV_lt : V < U := by
    refine lt_of_le_of_ne hV_le ?_
    intro heq; rw [heq, hdim] at hV_dim; omega
  obtain ⟨w, hwU, hwV⟩ : ∃ w ∈ U, w ∉ V := by
    by_contra hall; push Not at hall
    exact (ne_of_lt hV_lt) (le_antisymm hV_le hall)
  let un : A1 K := w - (w.1.coeff {x}) • vV 0
  have hunU : un ∈ U := U.sub_mem hwU (U.smul_mem _ (hV_le (hvVV 0)))
  have hun_notV : un ∉ V := by
    intro hmem
    apply hwV
    have : w = un + (w.1.coeff {x}) • vV 0 := by simp [un]
    rw [this]
    exact V.add_mem hmem (V.smul_mem _ (hvVV 0))
  have hDun : D x un.1 = 0 := by
    change D x (w.1 - (w.1.coeff {x}) • (vV 0).1) = 0
    rw [D_sub, D_smul, hvV0_D, D_eq_smul_one_of_isHomog_one w.2 x, sub_self]
  -- 4. Form basis v = Fin.snoc vV un of U and u = Fin.snoc uV un of E_x(U)
  let v : Fin (m + 2) → A1 K := Fin.snoc vV un
  let u : Fin (m + 2) → A1 K := Fin.snoc uV un
  have hvU : ∀ i : Fin (m + 2), v i ∈ U := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [v] using hunU
    · intro j; simpa [v] using hV_le (hvVV j)
  have hDu : ∀ i : Fin (m + 2), D x (u i).1 = 0 := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [u] using hDun
    · intro j; simpa [u] using hDuV j
  have hv_indep : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    simp only [v, Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hclast : c (Fin.last (m + 1)) = 0 := by
      by_contra hne
      apply hun_notV
      have h1 : c (Fin.last (m + 1)) • un = -(∑ j : Fin (m + 1), c j.castSucc • vV j) :=
        eq_neg_of_add_eq_zero_right hc
      have h2 : un = (c (Fin.last (m + 1)))⁻¹ • (-(∑ j : Fin (m + 1), c j.castSucc • vV j)) := by
        rw [← h1, inv_smul_smul₀ hne]
      rw [h2]
      exact V.smul_mem _ (V.neg_mem (V.sum_mem fun j _ => V.smul_mem _ (hvVV j)))
    rw [hclast, zero_smul, add_zero] at hc
    have hcs := Fintype.linearIndependent_iff.mp hvV_indep (fun j => c j.castSucc) hc
    intro i
    refine Fin.lastCases hclast hcs i
  have hspan_v : U = Submodule.span K (Set.range v) := by
    have hle : Submodule.span K (Set.range v) ≤ U :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hvU i)
    have hfin : Module.finrank K ↥(Submodule.span K (Set.range v)) = Module.finrank K U := by
      rw [finrank_span_eq_card hv_indep, Fintype.card_fin, hdim]
    exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm
  have hprodSq_v : prodSq v = prodSq vV * un.1 ^ 2 := by
    rw [prodSq, Fin.prod_univ_castSucc]
    simp only [v, Fin.snoc_castSucc, Fin.snoc_last, prodSq]
  -- Reduce goal to prodSq v
  rw [exists_mul_prodSq_iff hspan hspan_v f]
  -- 5. Apply B(m+1, k+2) to V to get f = g * prodSq vV with IsHomog k g and D x g = 0
  have hV_cov_B : Covers V (fun i => 4 * i - 3 + 2 * (k + 2)) :=
    covers_mono hV_cov (fun i hi => by omega)
  have hf_hom_V : IsHomog (2 * (m + 1) - 2 + (k + 2)) f := by
    have hdeg : 2 * (m + 2) - 2 + k = 2 * (m + 1) - 2 + (k + 2) := by omega
    rwa [← hdeg]
  obtain ⟨g0, hg0_eq⟩ := hBprev V hV_dim hV_cov_B vV hspan_vV f hf_hom_V (fun w hw => hkill w (hV_le hw))
  let g1 : SFAlg K := proj k g0
  have hg1_hom : IsHomog k g1 := isHomog_proj k g0
  have hf_g1 : f = g1 * prodSq vV := by
    have hproj := proj_of_isHomog hf_hom
    have hdeg : 2 * (m + 2) - 2 + k = k + 2 * (m + 1) := by omega
    rw [hg0_eq, hdeg, proj_mul_of_isHomog_right k g0 (isHomog_prodSq vV)] at hproj
    rw [hg0_eq, ← hproj]
  let g : SFAlg K := rem (vV 0).1 x g1
  have hg_hom : IsHomog k g := isHomog_rem (vV 0).2 x hg1_hom
  have hDg : D x g = 0 := D_rem (vV 0).1 x g1
  have hvV0_kill : (vV 0).1 * prodSq vV = 0 := by
    have hsplit := Finset.mul_prod_erase Finset.univ (fun r : Fin (m + 1) => (vV r).1 ^ 2) (Finset.mem_univ 0)
    have hcube : (vV 0).1 * (vV 0).1 ^ 2 = 0 := by
      rw [← pow_succ', linForm_pow_three (vV 0).2]
    change (vV 0).1 * ∏ r : Fin (m + 1), (vV r).1 ^ 2 = 0
    rw [← hsplit, ← mul_assoc, hcube, zero_mul]
  have hf_g : f = g * prodSq vV := by
    have hsub : (g1 - g) * prodSq vV = 0 := by
      rw [sub_rem_eq (vV 0).2 (by rw [hvV0_coeff]; exact one_ne_zero) g1,
          smul_mul_assoc, mul_assoc, hvV0_kill, mul_zero, smul_zero]
    have h1 : g1 * prodSq vV - g * prodSq vV = 0 := by rw [← sub_mul]; exact hsub
    rw [hf_g1]
    exact sub_eq_zero.mp h1
  -- 6. f * un = 0 => (g * un) * prodSq vV = 0; apply A(m+1, k+1) to V
  have hgun_kill : (g * un.1) * prodSq vV = 0 := by
    have h1 : f * un.1 = 0 := hkill un hunU
    rw [hf_g] at h1
    calc (g * un.1) * prodSq vV = g * prodSq vV * un.1 := by ring
      _ = 0 := h1
  have hgun_hom : IsHomog (k + 1) (g * un.1) := isHomog_mul hg_hom un.2
  have hV_cov_A1 : Covers V (fun i => 4 * i - 2 + 2 * (k + 1)) :=
    covers_mono hV_cov (fun i hi => by omega)
  have hgun_inIm : InIm V (g * un.1) :=
    hAprev1 V hV_dim hV_cov_A1 vV hspan_vV (g * un.1) hgun_hom hgun_kill
  obtain ⟨a, ha_hom, hgun_eq0⟩ := inIm_homog_exists_sum hspan_vV hgun_hom hgun_inIm
  have hgun_eq : g * un.1 = ∑ i : Fin (m + 1), a i * (vV i).1 := hgun_eq0
  -- 7. Case split on k
  rcases k with _ | k'
  · -- k = 0: g and a i are scalar multiples of 1; if g ≠ 0 then un ∈ V, contradiction
    have hg_eq_c : g = (g.coeff ∅) • (1 : SFAlg K) := by
      apply SFAlg.ext; apply Finsupp.ext; intro s
      by_cases hs : s = ∅
      · subst hs; simp [coeff, one_def]
      · have hne : s.card ≠ 0 := fun hc => hs (Finset.card_eq_zero.mp hc)
        have h1 : g.coeff s = 0 := by
          by_contra hne_c; exact hne (hg_hom s (Finsupp.mem_support_iff.mpr hne_c))
        change g.coeff s = ((g.coeff ∅) • (1 : SFAlg K)).coeff s
        simp [h1, one_def, Ne.symm hs]
    have ha_eq_c : ∀ i, a i = ((a i).coeff ∅) • (1 : SFAlg K) := by
      intro i; apply SFAlg.ext; apply Finsupp.ext; intro s
      by_cases hs : s = ∅
      · subst hs; simp [coeff, one_def]
      · have hne : s.card ≠ 0 := fun hc => hs (Finset.card_eq_zero.mp hc)
        have h1 : (a i).coeff s = 0 := by
          by_contra hne_c; exact hne (ha_hom i s (Finsupp.mem_support_iff.mpr hne_c))
        change (a i).coeff s = (((a i).coeff ∅) • (1 : SFAlg K)).coeff s
        simp [h1, one_def, Ne.symm hs]
    have hc0 : g.coeff ∅ = 0 := by
      by_contra hne
      apply hun_notV
      have hsub : (g.coeff ∅) • un = ∑ i : Fin (m + 1), ((a i).coeff ∅) • vV i := by
        apply Subtype.ext
        rw [Submodule.coe_smul, Submodule.coe_sum]
        simp only [Submodule.coe_smul]
        calc (g.coeff ∅) • un.1 = g * un.1 := by conv_rhs => rw [hg_eq_c]; rw [smul_mul_assoc, one_mul]
          _ = ∑ i : Fin (m + 1), a i * (vV i).1 := hgun_eq
          _ = ∑ i : Fin (m + 1), ((a i).coeff ∅) • (vV i).1 :=
            Finset.sum_congr rfl fun i _ => by conv_lhs => rw [ha_eq_c i]; rw [smul_mul_assoc, one_mul]
      have hun_eq : un = (g.coeff ∅)⁻¹ • ∑ i : Fin (m + 1), ((a i).coeff ∅) • vV i := by
        rw [← hsub, inv_smul_smul₀ hne]
      rw [hun_eq]
      exact V.smul_mem _ (V.sum_mem fun i _ => V.smul_mem _ (hvVV i))
    have hg0 : g = 0 := by rw [hg_eq_c, hc0, zero_smul]
    exact ⟨0, by rw [hf_g, hg0, zero_mul, zero_mul]⟩
  · -- k = k' + 1
    have hA : StmtA K (m + 2) k' := hAcurr k' rfl
    -- Take E x and D x of g * un.1 = ∑ i, a i * (vV i).1
    have hEvV : ∀ i : Fin (m + 1), E x (vV i).1 = (uV i).1 := by
      intro i
      refine Fin.cases ?_ ?_ i
      · rw [hvV0_eq, E_add, E_eq_self_of_D_eq_zero (hDuV 0), E_X_self, add_zero]
      · intro j; rw [hvVs_eq j, E_eq_self_of_D_eq_zero (hDuV j.succ)]
    have hE_eq : g * un.1 = E x (a 0) * (uV 0).1 + ∑ j : Fin m, E x (a j.succ) * (uV j.succ).1 := by
      have h1 := congrArg (E x) hgun_eq
      rw [E_mul, E_eq_self_of_D_eq_zero hDg, E_eq_self_of_D_eq_zero hDun,
          E_sum, Fin.sum_univ_succ] at h1
      simp only [E_mul, hEvV] at h1
      exact h1
    have hD_eq : 0 = D x (a 0) * (uV 0).1 + E x (a 0) + ∑ j : Fin m, D x (a j.succ) * (uV j.succ).1 := by
      have h1 := congrArg (D x) hgun_eq
      rw [D_mul, hDg, hDun, zero_mul, mul_zero, add_zero, D_sum, Fin.sum_univ_succ] at h1
      have hterm0 : D x (a 0 * (vV 0).1) = D x (a 0) * (uV 0).1 + E x (a 0) := by
        rw [D_mul, hEvV 0, hvV0_D, mul_one]
      have hterms : ∀ j : Fin m, D x (a j.succ * (vV j.succ).1) = D x (a j.succ) * (uV j.succ).1 := by
        intro j
        rw [D_mul, hEvV j.succ, hvVs_eq j, hDuV j.succ, mul_zero, add_zero]
      rw [hterm0, Finset.sum_congr rfl fun j _ => hterms j] at h1
      exact h1
    let uTail : Fin m → A1 K := fun j => uV j.succ
    let W_tail : Submodule K (A1 K) := Submodule.span K (Set.range uTail)
    have hW_tail_le_V : W_tail ≤ V := Submodule.span_le.mpr (by
      rintro _ ⟨j, rfl⟩
      change uV j.succ ∈ V; rw [← hvVs_eq j]; exact hvVV j.succ)
    -- (2): g * un.1 + D x (a 0) * (uV 0).1 ^ 2 ∈ InIm W_tail
    have h_eq2 : InIm W_tail (g * un.1 + D x (a 0) * (uV 0).1 ^ 2) := by
      have hEa0 : E x (a 0) = -(D x (a 0) * (uV 0).1 + ∑ j : Fin m, D x (a j.succ) * (uV j.succ).1) :=
        eq_neg_of_add_eq_zero_left (by rw [← add_assoc, add_comm (E x (a 0)), ← hD_eq])
      have hsum_eq : g * un.1 + D x (a 0) * (uV 0).1 ^ 2 =
          ∑ j : Fin m, (E x (a j.succ) - D x (a j.succ) * (uV 0).1) * (uTail j).1 := by
        rw [hE_eq, hEa0]
        simp only [uTail, sub_mul, Finset.sum_sub_distrib]
        have h1 : -(D x (a 0) * (uV 0).1 + ∑ j : Fin m, D x (a j.succ) * (uV j.succ).1) * (uV 0).1 =
            -(D x (a 0) * (uV 0).1 ^ 2) - ∑ j : Fin m, D x (a j.succ) * (uV 0).1 * (uV j.succ).1 := by
          rw [neg_mul, add_mul, Finset.sum_mul, neg_add, ← sub_eq_add_neg, mul_assoc (D x (a 0)), ← sq]
          exact congrArg (-(D x (a 0) * (uV 0).1 ^ 2) - ·)
            (Finset.sum_congr rfl fun j _ => mul_right_comm (D x (a j.succ)) (uV j.succ).1 (uV 0).1)
        rw [h1]
        abel
      rw [hsum_eq]
      exact (inIm_iff_exists_sum (rfl : W_tail = Submodule.span K (Set.range uTail)) _).mpr
        ⟨fun j => E x (a j.succ) - D x (a j.succ) * (uV 0).1, rfl⟩
    -- Multiply (2) by prodSq uTail * un.1^2 -> D x (a 0) * prodSq u = 0
    have hPtail_kill_W : ∀ z, InIm W_tail z → z * prodSq uTail = 0 := by
      intro z hz
      obtain ⟨c, rfl⟩ := (inIm_iff_exists_sum (rfl : W_tail = Submodule.span K (Set.range uTail)) z).mp hz
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hsplit := Finset.mul_prod_erase Finset.univ (fun r : Fin m => (uTail r).1 ^ 2) (Finset.mem_univ j)
      have hcube : (uTail j).1 * (uTail j).1 ^ 2 = 0 := by
        rw [← pow_succ', linForm_pow_three (uTail j).2]
      calc c j * (uTail j).1 * prodSq uTail
          = c j * ((uTail j).1 * ((uTail j).1 ^ 2 * ∏ r ∈ Finset.univ.erase j, (uTail r).1 ^ 2)) := by
              change c j * (uTail j).1 * (∏ r : Fin m, (uTail r).1 ^ 2) = _
              rw [← hsplit, mul_assoc]
        _ = c j * (((uTail j).1 * (uTail j).1 ^ 2) * ∏ r ∈ Finset.univ.erase j, (uTail r).1 ^ 2) := by
              rw [mul_assoc]
        _ = 0 := by rw [hcube, zero_mul, mul_zero]
    have hprodSq_u : prodSq u = (uV 0).1 ^ 2 * prodSq uTail * un.1 ^ 2 := by
      rw [prodSq, Fin.prod_univ_castSucc]
      simp only [u, Fin.snoc_castSucc, Fin.snoc_last]
      rw [Fin.prod_univ_succ]; rfl
    have hDa0_kill : D x (a 0) * prodSq u = 0 := by
      have h1 := congrArg (fun z => z * un.1 ^ 2) (hPtail_kill_W _ h_eq2)
      simp only [zero_mul] at h1
      have hcube_un : un.1 * un.1 ^ 2 = 0 := by rw [← pow_succ', linForm_pow_three un.2]
      calc D x (a 0) * prodSq u
          = D x (a 0) * ((uV 0).1 ^ 2 * prodSq uTail * un.1 ^ 2) := by rw [hprodSq_u]
        _ = g * (un.1 * un.1 ^ 2) * prodSq uTail + D x (a 0) * (uV 0).1 ^ 2 * prodSq uTail * un.1 ^ 2 := by
              rw [hcube_un, mul_zero, zero_mul, zero_add]; ring
        _ = (g * un.1 + D x (a 0) * (uV 0).1 ^ 2) * prodSq uTail * un.1 ^ 2 := by ring
        _ = 0 := h1
    -- Apply A(m+2, k') to E_x(U)
    have hE_info := map_E_lin_finrank_and_covers (by omega) hcov x
    have hEU_dim : Module.finrank K ↥(U.map (E_lin x)) = m + 2 := by rw [hE_info.1, hdim]
    have hEU_cov : Covers (U.map (E_lin x)) (fun i => 4 * i - 2 + 2 * k') :=
      covers_mono hE_info.2 (fun i hi => by omega)
    have hEv : ∀ i : Fin (m + 2), E_lin x (v i) = u i := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · apply Subtype.ext; simp only [v, u, Fin.snoc_last]; exact E_eq_self_of_D_eq_zero hDun
      · intro j; apply Subtype.ext; simp only [v, u, Fin.snoc_castSucc]; exact hEvV j
    have hEU_span : U.map (E_lin x) = Submodule.span K (Set.range u) := by
      rw [hspan_v, Submodule.map_span, ← Set.range_comp]
      have hcomp : E_lin x ∘ v = u := funext hEv
      rw [hcomp]
    have : FiniteDimensional K ↥(U.map (E_lin x)) := Module.Finite.map U (E_lin x)
    have hDa0_hom : IsHomog k' (D x (a 0)) := isHomog_D x (ha_hom 0)
    have hDa0_inIm : InIm (U.map (E_lin x)) (D x (a 0)) :=
      hA (U.map (E_lin x)) hEU_dim hEU_cov u hEU_span (D x (a 0)) hDa0_hom hDa0_kill
    -- Extract cn such that IsHomog (k'+1) (g + cn * (uV 0).1^2) and (g + cn * (uV 0).1^2) * un.1 ∈ InIm W_tail
    have hcn_exists : ∃ cn : SFAlg K,
        IsHomog (k' + 1) (g + cn * (uV 0).1 ^ 2) ∧
        InIm W_tail ((g + cn * (uV 0).1 ^ 2) * un.1) := by
      rcases k' with _ | k''
      · have hDa0_zero : D x (a 0) = 0 := eq_zero_of_isHomog_zero_of_inIm hDa0_hom hDa0_inIm
        refine ⟨0, by simpa using hg_hom, ?_⟩
        simpa [hDa0_zero] using h_eq2
      · obtain ⟨c, hc_hom, hDa0_sum⟩ := inIm_homog_exists_sum hEU_span hDa0_hom hDa0_inIm
        let cn : SFAlg K := c (Fin.last (m + 1))
        have hcn_mul_hom : IsHomog (k'' + 1 + 1) (cn * (uV 0).1 ^ 2) := by
          have h1 := isHomog_mul (hc_hom (Fin.last (m + 1))) (isHomog_pow (uV 0).2 2)
          have hdeg : k'' + 2 * 1 = k'' + 1 + 1 := by omega
          rwa [hdeg] at h1
        refine ⟨cn, isHomog_add hg_hom hcn_mul_hom, ?_⟩
        -- Split D x (a 0) * (uV 0).1^2 into W_tail part + cn * un.1 * (uV 0).1^2
        have hDa0_sq : D x (a 0) * (uV 0).1 ^ 2 =
            (∑ j : Fin m, (c j.succ.castSucc * (uV 0).1 ^ 2) * (uTail j).1) +
            cn * (uV 0).1 ^ 2 * un.1 := by
          rw [hDa0_sum, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
          simp only [u, Fin.snoc_castSucc, Fin.snoc_last, add_mul, Finset.sum_mul]
          have hcube0 : c (0 : Fin (m + 1)).castSucc * (uV 0).1 * (uV 0).1 ^ 2 = 0 := by
            rw [mul_assoc, ← pow_succ', linForm_pow_three (uV 0).2, mul_zero]
          rw [hcube0, zero_add]
          exact congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun j _ => mul_right_comm (c j.succ.castSucc) (uV j.succ).1 ((uV 0).1 ^ 2))
            (mul_right_comm cn un.1 ((uV 0).1 ^ 2))
        have htail_inIm : InIm W_tail (∑ j : Fin m, (c j.succ.castSucc * (uV 0).1 ^ 2) * (uTail j).1) :=
          (inIm_iff_exists_sum (rfl : W_tail = Submodule.span K (Set.range uTail)) _).mpr
            ⟨fun j => c j.succ.castSucc * (uV 0).1 ^ 2, rfl⟩
        have hdiff : (g + cn * (uV 0).1 ^ 2) * un.1 =
            (g * un.1 + D x (a 0) * (uV 0).1 ^ 2) -
            (∑ j : Fin m, (c j.succ.castSucc * (uV 0).1 ^ 2) * (uTail j).1) := by
          rw [hDa0_sq, add_mul, add_comm (∑ j : Fin m, _), ← add_assoc, add_sub_cancel_right]
        rw [hdiff]
        exact inIm_sub h_eq2 htail_inIm
    obtain ⟨cn, hgc_hom, hgc_inIm⟩ := hcn_exists
    -- Introduce fresh variable y ∉ setSupp U and not appearing in g + cn * (uV 0).1^2
    let z : SFAlg K := g + cn * (uV 0).1 ^ 2
    let usedVars : Finset ℕ := (setSupp_finite U).toFinset ∪ z.support.biUnion id
    let y : ℕ := usedVars.sup id + 1
    have hy_not_used : y ∉ usedVars := by
      intro hmem
      have hle : y ≤ usedVars.sup id := Finset.le_sup (f := id) hmem
      omega
    have hy_not_U : y ∉ setSupp U := fun h =>
      hy_not_used (Finset.mem_union_left _ ((setSupp_finite U).mem_toFinset.mpr h))
    have hy_not_z : ∀ s ∈ z.support, y ∉ s := fun s hs hy =>
      hy_not_used (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs, hy⟩))
    have hDz : D y z = 0 := by
      apply SFAlg.ext
      change (z.toFinsupp.sum fun S a => if y ∈ S then Finsupp.single (S.erase y) a else 0) = 0
      rw [Finsupp.sum]
      exact Finset.sum_eq_zero fun s hs => by simp [hy_not_z s hs]
    have hDy_U : ∀ w ∈ U, D y w.1 = 0 := by
      intro w hw
      have hny : y ∉ linSupp w.1 := fun h => hy_not_U ⟨w, hw, h⟩
      have hcoeff0 : w.1.coeff {y} = 0 := by
        by_contra hne; exact hny ((mem_linSupp_iff_of_isHomog_one w.2 y).mpr hne)
      rw [D_eq_smul_one_of_isHomog_one w.2 y, hcoeff0, zero_smul]
    -- Build Y = span(uTail 0, ..., uTail (m-1), un + X y)
    let un_y : A1 K := ⟨un.1 + X y, isHomog_add un.2 (isHomog_X y)⟩
    let bY : Fin (m + 1) → A1 K := Fin.snoc uTail un_y
    let Y : Submodule K (A1 K) := Submodule.span K (Set.range bY)
    have hbY_indep : LinearIndependent K bY := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_castSucc] at hc
      simp only [bY, Fin.snoc_castSucc, Fin.snoc_last] at hc
      have hval : (∑ j : Fin m, c j.castSucc • (uTail j).1) + c (Fin.last m) • (un.1 + X y) = 0 := by
        have h1 := congrArg Subtype.val hc
        simpa [Submodule.coe_sum, un_y] using h1
      have hclast : c (Fin.last m) = 0 := by
        have hD := congrArg (D y) hval
        rw [D_add, D_sum, D_smul, D_add, hDy_U un hunU, D_X_self, zero_add, D_zero] at hD
        have hsum0 : ∑ j : Fin m, D y (c j.castSucc • (uTail j).1) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            rw [D_smul, hDy_U (uTail j) (hV_le (hW_tail_le_V (Submodule.subset_span ⟨j, rfl⟩))), smul_zero]
        rw [hsum0, zero_add] at hD
        have hcoeff := congrArg (fun q : SFAlg K => q.coeff ∅) hD
        simpa [one_def] using hcoeff
      rw [hclast, zero_smul, add_zero] at hc
      have huTail_indep : LinearIndependent K uTail := by
        have hcomp : uTail = vV ∘ Fin.succ := funext fun j => (hvVs_eq j).symm
        rw [hcomp]
        exact hvV_indep.comp Fin.succ (Fin.succ_injective m)
      have hcs := Fintype.linearIndependent_iff.mp huTail_indep (fun j => c j.castSucc) hc
      intro i
      refine Fin.lastCases hclast hcs i
    have : FiniteDimensional K Y := FiniteDimensional.span_of_finite K (Set.finite_range bY)
    have hY_dim : Module.finrank K Y = m + 1 := by
      rw [finrank_span_eq_card hbY_indep, Fintype.card_fin]
    have hEy_bY : ∀ i : Fin (m + 1), E_lin y (bY i) = (Fin.snoc uTail un : Fin (m + 1) → A1 K) i := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · apply Subtype.ext
        simp only [bY, Fin.snoc_last]
        change E y (un.1 + X y) = un.1
        rw [E_add, E_eq_self_of_D_eq_zero (hDy_U un hunU), E_X_self, add_zero]
      · intro j; apply Subtype.ext
        simp only [bY, Fin.snoc_castSucc]
        change E y (uTail j).1 = (uTail j).1
        exact E_eq_self_of_D_eq_zero (hDy_U (uTail j) (hV_le (hW_tail_le_V (Submodule.subset_span ⟨j, rfl⟩))))
    have hEy_Y_le_U : Y.map (E_lin y) ≤ U := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [hEy_bY i]
      refine Fin.lastCases ?_ ?_ i
      · simpa using hunU
      · intro j; simpa using hV_le (hW_tail_le_V (Submodule.subset_span ⟨j, rfl⟩))
    have hEy_inj_Y : LinearMap.ker (E_lin y) ⊓ Y = ⊥ := by
      rw [eq_bot_iff]
      intro w ⟨hwker, hwY⟩
      rw [Submodule.mem_bot]
      rw [show Y = Submodule.span K (Set.range bY) from rfl, SetLike.mem_coe,
          Finsupp.mem_span_range_iff_exists_finsupp] at hwY
      obtain ⟨c, rfl⟩ := hwY
      have hval : c.sum (fun i a => a • bY i) = ∑ i : Fin (m + 1), c i • bY i :=
        Finsupp.sum_fintype _ _ (fun _ => by simp)
      rw [hval] at hwker ⊢
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum] at hwker
      simp only [map_smul, hEy_bY] at hwker
      -- Fin.snoc uTail un is v ∘ Fin.succ, hence linearly independent
      have hsnoc_indep : LinearIndependent K (Fin.snoc uTail un : Fin (m + 1) → A1 K) := by
        have hcomp : (Fin.snoc uTail un : Fin (m + 1) → A1 K) = v ∘ Fin.succ := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [v, Fin.succ_last]
          · intro j
            simp only [Fin.snoc_castSucc, Function.comp_apply, ← Fin.castSucc_succ, v, hvVs_eq j, uTail]
        rw [hcomp]
        exact hv_indep.comp Fin.succ (Fin.succ_injective (m + 1))
      have hc0 := Fintype.linearIndependent_iff.mp hsnoc_indep c hwker
      exact Finset.sum_eq_zero fun i _ => by rw [hc0 i, zero_smul]
    -- Covers Y (fun i => 4 * i - 2 + 2 * (k' + 1))
    have hY_cov : Covers Y (fun i => 4 * i - 2 + 2 * (k' + 1)) := by
      intro I hIY hI_pos S hIS
      have : FiniteDimensional K I := Submodule.finiteDimensional_of_le hIY
      by_cases hyI : y ∈ setSupp I
      · -- y ∈ setSupp I => E_lin y is injective on I, maps I into U, and drops y from setSupp
        have hyS : y ∈ S := hIS hyI
        have hkerI : LinearMap.ker (E_lin y) ⊓ I = ⊥ :=
          eq_bot_iff.mpr (le_trans (inf_le_inf_left _ hIY) (le_of_eq hEy_inj_Y))
        have hdimI : Module.finrank K ↥(I.map (E_lin y)) = Module.finrank K I := by
          have hinj : Function.Injective ((E_lin y).domRestrict I) := by
            rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
            intro ⟨w, hwI⟩ hwker
            apply Subtype.ext
            have : w ∈ LinearMap.ker (E_lin y) ⊓ I := ⟨hwker, hwI⟩
            rwa [hkerI, Submodule.mem_bot] at this
          have hrange : LinearMap.range ((E_lin y).domRestrict I) = I.map (E_lin y) := by
            ext w; simp [Submodule.mem_map]
          rw [← hrange, LinearMap.finrank_range_of_inj hinj]
        have hIU : I.map (E_lin y) ≤ U := le_trans (Submodule.map_mono hIY) hEy_Y_le_U
        have hsub : setSupp (I.map (E_lin y)) ⊆ ((S.erase y : Finset ℕ) : Set ℕ) := by
          intro t ht
          obtain ⟨_, ⟨w, hwI, rfl⟩, ht_lin⟩ := ht
          rw [Finset.mem_coe, Finset.mem_erase]
          have ht_er : t ∈ (linSupp w.1).erase y := by
            rwa [← linSupp_E_of_isHomog_one w.2 y]
          exact ⟨(Finset.mem_erase.mp ht_er).1, hIS ⟨w, hwI, (Finset.mem_erase.mp ht_er).2⟩⟩
        have hU_lb := hcov (I.map (E_lin y)) hIU (by rw [hdimI]; exact hI_pos) (S.erase y) hsub
        rw [hdimI, Finset.card_erase_of_mem hyS] at hU_lb
        have hpos_card : 1 ≤ S.card := Finset.card_pos.mpr ⟨y, hyS⟩
        dsimp only at hU_lb ⊢; omega
      · -- y ∉ setSupp I => every w ∈ I has D y w.1 = 0 => I ≤ W_tail ≤ V
        have hI_le_V : I ≤ V := by
          intro w hwI
          have hwY : w ∈ Y := hIY hwI
          rw [show Y = Submodule.span K (Set.range bY) from rfl, Finsupp.mem_span_range_iff_exists_finsupp] at hwY
          obtain ⟨c, rfl⟩ := hwY
          have hval : c.sum (fun i a => a • bY i) = ∑ i : Fin (m + 1), c i • bY i :=
            Finsupp.sum_fintype _ _ (fun _ => by simp)
          rw [hval] at hwI ⊢
          have hDy_w : D y (∑ i : Fin (m + 1), c i • bY i).1 = 0 := by
            have hny : y ∉ linSupp (∑ i : Fin (m + 1), c i • bY i).1 :=
              fun h => hyI ⟨_, hwI, h⟩
            have hcoeff0 : (∑ i : Fin (m + 1), c i • bY i).1.coeff {y} = 0 := by
              by_contra hne
              exact hny ((mem_linSupp_iff_of_isHomog_one (∑ i : Fin (m + 1), c i • bY i).2 y).mpr hne)
            rw [D_eq_smul_one_of_isHomog_one (∑ i : Fin (m + 1), c i • bY i).2 y, hcoeff0, zero_smul]
          have hclast : c (Fin.last m) = 0 := by
            rw [Submodule.coe_sum, Fin.sum_univ_castSucc, D_add, D_sum] at hDy_w
            simp only [bY, Fin.snoc_castSucc, Fin.snoc_last, Submodule.coe_smul, D_smul] at hDy_w
            have hsum0 : ∑ j : Fin m, c j.castSucc • D y (uTail j).1 = 0 :=
              Finset.sum_eq_zero fun j _ => by
                rw [hDy_U (uTail j) (hV_le (hW_tail_le_V (Submodule.subset_span ⟨j, rfl⟩))), smul_zero]
            rw [hsum0, zero_add] at hDy_w
            change c (Fin.last m) • D y (un.1 + X y) = 0 at hDy_w
            rw [D_add, hDy_U un hunU, D_X_self, zero_add] at hDy_w
            have hcoeff := congrArg (fun q : SFAlg K => q.coeff ∅) hDy_w
            simpa [one_def] using hcoeff
          rw [Fin.sum_univ_castSucc, hclast, zero_smul, add_zero]
          exact V.sum_mem fun j _ => V.smul_mem _ (hW_tail_le_V (by
            simp only [bY, Fin.snoc_castSucc]; exact Submodule.subset_span ⟨j, rfl⟩))
        have hV_lb := hV_cov I hI_le_V hI_pos S hIS
        dsimp only at hV_lb ⊢; omega
    -- Show z * prodSq bY = 0
    have hz_kill_bY : z * prodSq bY = 0 := by
      have h1 : (z * un.1) * prodSq uTail = 0 := hPtail_kill_W _ hgc_inIm
      have hprodSq_bY : prodSq bY = prodSq uTail * un_y.1 ^ 2 := by
        rw [prodSq, Fin.prod_univ_castSucc]
        simp only [bY, Fin.snoc_castSucc, Fin.snoc_last, prodSq]
      have huny_sq : un_y.1 ^ 2 = un.1 * (un.1 + 2 * X y) := by
        change (un.1 + X y) ^ 2 = un.1 * (un.1 + 2 * X y)
        calc (un.1 + X y) ^ 2 = un.1 ^ 2 + 2 * (un.1 * X y) + X y * X y := by ring
          _ = un.1 ^ 2 + 2 * (un.1 * X y) := by rw [X_mul_X, add_zero]
          _ = un.1 * (un.1 + 2 * X y) := by ring
      rw [hprodSq_bY, huny_sq]
      calc z * (prodSq uTail * (un.1 * (un.1 + 2 * X y)))
          = (z * un.1) * prodSq uTail * (un.1 + 2 * X y) := by ring
        _ = 0 := by rw [h1, zero_mul]
    -- Apply A(m+1, k'+1) to Y -> z ∈ InIm Y -> E y z = z ∈ InIm U -> g ∈ InIm U
    have hz_inIm_Y : InIm Y z := hAprev0 Y hY_dim hY_cov bY rfl z hgc_hom hz_kill_bY
    have hz_inIm_U : InIm U z := by
      have h1 := inIm_E y hz_inIm_Y
      rw [E_eq_self_of_D_eq_zero hDz] at h1
      exact inIm_mono hEy_Y_le_U h1
    have huV0_sq_inIm : InIm U ((uV 0).1 ^ 2) := by
      rw [sq_eq_mul_add_X x (uV 0).1, ← hvV0_eq]
      exact inIm_mul_right (inIm_of_mem (hV_le (hvVV 0))) _
    have hg_inIm_U : InIm U g := by
      have h1 : g = z - cn * (uV 0).1 ^ 2 := by simp [z]
      rw [h1]
      exact inIm_sub hz_inIm_U (inIm_mul_left cn huV0_sq_inIm)
    -- 8. Substitute g ∈ InIm U into f = g * prodSq vV -> f = h * un.1 * prodSq vV
    obtain ⟨β, hβ_hom, hg_sum⟩ := inIm_homog_exists_sum hspan_v hg_hom hg_inIm_U
    have hvV_kill_prodSq : ∀ j : Fin (m + 1), (vV j).1 * prodSq vV = 0 := by
      intro j
      have hsplit := Finset.mul_prod_erase Finset.univ (fun r : Fin (m + 1) => (vV r).1 ^ 2) (Finset.mem_univ j)
      have hcube : (vV j).1 * (vV j).1 ^ 2 = 0 := by
        rw [← pow_succ', linForm_pow_three (vV j).2]
      change (vV j).1 * ∏ r : Fin (m + 1), (vV r).1 ^ 2 = 0
      rw [← hsplit, ← mul_assoc, hcube, zero_mul]
    let h : SFAlg K := β (Fin.last (m + 1))
    have hh_hom : IsHomog k' h := hβ_hom (Fin.last (m + 1))
    have hf_h : f = h * un.1 * prodSq vV := by
      rw [hf_g, hg_sum, Fin.sum_univ_castSucc, add_mul, Finset.sum_mul]
      simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
      have hsum0 : ∑ j : Fin (m + 1), β j.castSucc * (vV j).1 * prodSq vV = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [mul_assoc, hvV_kill_prodSq j, mul_zero]
      rw [hsum0, zero_add]
    -- 9. f * un = 0 => h * prodSq v = 0; apply A(m+2, k') to U -> h ∈ InIm U
    have hh_kill : h * prodSq v = 0 := by
      have h1 : f * un.1 = 0 := hkill un hunU
      rw [hf_h] at h1
      rw [hprodSq_v]
      calc h * (prodSq vV * un.1 ^ 2) = h * un.1 * prodSq vV * un.1 := by ring
        _ = 0 := h1
    have hU_cov_A : Covers U (fun i => 4 * i - 2 + 2 * k') :=
      covers_mono hcov (fun i hi => by omega)
    have hh_inIm : InIm U h := hA U hdim hU_cov_A v hspan_v h hh_hom hh_kill
    -- 10. Substitute h ∈ InIm U into f = h * un.1 * prodSq vV -> f = d * prodSq v
    obtain ⟨γ, hh_sum⟩ := (inIm_iff_exists_sum hspan_v h).mp hh_inIm
    refine ⟨γ (Fin.last (m + 1)), ?_⟩
    rw [hf_h, hh_sum, Fin.sum_univ_castSucc, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
    have hsum0 : ∑ j : Fin (m + 1), γ j.castSucc * (vV j).1 * un.1 * prodSq vV = 0 :=
      Finset.sum_eq_zero fun j _ => by
        calc γ j.castSucc * (vV j).1 * un.1 * prodSq vV
            = γ j.castSucc * un.1 * ((vV j).1 * prodSq vV) := by ring
          _ = 0 := by rw [hvV_kill_prodSq j, mul_zero]
    rw [hsum0, zero_add, hprodSq_v]
    ring

/-- Yang Yu [Yu25], Theorem 7: For every `n ≥ 1` and `k ≥ 0`, both `StmtB K n k` and `StmtA K n k` hold. -/
theorem theorem_7 [Infinite K] [CharP K 3] :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, StmtB K n k ∧ StmtA K n k := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    intro _
    rcases m with _ | m'
    · exact theorem_7_base
    · have ih' := ih (by omega)
      intro k
      induction k with
      | zero =>
        have hB : StmtB K (m' + 2) 0 :=
          theorem_7_A_implies_B (ih' 2).1 (ih' 1).2 (ih' 0).2 (fun _ hk => by omega)
        exact ⟨hB, theorem_7_B_implies_A (by omega) hB (ih' 0).2⟩
      | succ k' ihk =>
        have hB : StmtB K (m' + 2) (k' + 1) :=
          theorem_7_A_implies_B (ih' (k' + 3)).1 (ih' (k' + 2)).2 (ih' (k' + 1)).2
            (fun k'' hk => by rw [Nat.succ.inj hk]; exact ihk.2)
        exact ⟨hB, theorem_7_B_implies_A (by omega) hB (ih' (k' + 1)).2⟩

end

end SFAlg

/-! ### Section 6: From Theorem 7 to Four Cubes in 𝔽₃ⁿ (Yu25) and 100 Cubes (Green #26) -/

section CubesProof

attribute [instance] ZMod.instField

open SFAlg

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma coeff_sum {R : Type*} [Field R] {ι : Type*} (I : Finset ι)
    (f : ι → SFAlg R) (s : Finset ℕ) :
    (∑ i ∈ I, f i).coeff s = ∑ i ∈ I, (f i).coeff s := by
  classical
  induction I using Finset.induction with
  | empty => simp [coeff_zero]
  | @insert a I ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

/-- Ring homomorphism between square-free algebras induced by a ring homomorphism `φ : R →+* S`. -/
noncomputable def SFAlg.mapRing {R S : Type*} [Field R] [Field S] (φ : R →+* S) :
    SFAlg R →+* SFAlg S where
  toFun f := ⟨Finsupp.mapRange φ φ.map_zero f.toFinsupp⟩
  map_one' := by
    apply SFAlg.ext; apply Finsupp.ext; intro s
    change φ ((1 : SFAlg R).coeff s) = (1 : SFAlg S).coeff s
    by_cases hs : s = ∅
    · subst hs; simp [one_def, coeff, single]
    · simp [one_def, coeff, single, Ne.symm hs]
  map_mul' f g := by
    apply SFAlg.ext; apply Finsupp.ext; intro s
    change φ ((f * g).coeff s) = (⟨Finsupp.mapRange φ φ.map_zero f.toFinsupp⟩ *
      ⟨Finsupp.mapRange φ φ.map_zero g.toFinsupp⟩ : SFAlg S).coeff s
    rw [coeff_mul, coeff_mul, map_sum]
    have hsf : (⟨Finsupp.mapRange φ φ.map_zero f.toFinsupp⟩ : SFAlg S).support ⊆ f.support :=
      Finsupp.support_mapRange (hf := φ.map_zero)
    have hsg : (⟨Finsupp.mapRange φ φ.map_zero g.toFinsupp⟩ : SFAlg S).support ⊆ g.support :=
      Finsupp.support_mapRange (hf := φ.map_zero)
    symm
    rw [Finset.sum_subset hsf]
    · refine Finset.sum_congr rfl fun U _ => ?_
      rw [map_sum, Finset.sum_subset hsg]
      · refine Finset.sum_congr rfl fun V _ => ?_
        by_cases hUV : Disjoint U V ∧ U ∪ V = s
        · simp only [hUV.1, hUV.2, and_self, ↓reduceIte, map_mul]; rfl
        · simp only [hUV, ↓reduceIte, map_zero]
      · intro V _ hV
        have h0 : (⟨Finsupp.mapRange φ φ.map_zero g.toFinsupp⟩ : SFAlg S).coeff V = 0 :=
          Finsupp.notMem_support_iff.mp hV
        simp [h0]
    · intro U _ hU
      have h0 : (⟨Finsupp.mapRange φ φ.map_zero f.toFinsupp⟩ : SFAlg S).coeff U = 0 :=
        Finsupp.notMem_support_iff.mp hU
      exact Finset.sum_eq_zero fun V _ => by simp [h0]
  map_zero' := by
    apply SFAlg.ext; apply Finsupp.ext; intro s
    change φ ((0 : SFAlg R).coeff s) = (0 : SFAlg S).coeff s
    simp [coeff]
  map_add' f g := by
    apply SFAlg.ext; apply Finsupp.ext; intro s
    change φ ((f + g).coeff s) = _
    simp [coeff]

lemma SFAlg.mapRing_coeff {R S : Type*} [Field R] [Field S] (φ : R →+* S)
    (f : SFAlg R) (s : Finset ℕ) :
    (SFAlg.mapRing φ f).coeff s = φ (f.coeff s) := by
  simp [SFAlg.mapRing, coeff]

lemma SFAlg.mapRing_X {R S : Type*} [Field R] [Field S] (φ : R →+* S) (x : ℕ) :
    SFAlg.mapRing φ (X x : SFAlg R) = X x := by
  apply SFAlg.ext; apply Finsupp.ext; intro s
  change (SFAlg.mapRing φ (X x : SFAlg R)).coeff s = (X x : SFAlg S).coeff s
  rw [SFAlg.mapRing_coeff]
  by_cases hs : s = {x}
  · subst hs; simp [X, single, coeff]
  · simp [X, single, coeff, Ne.symm hs]

lemma SFAlg.mapRing_smul {R S : Type*} [Field R] [Field S] (φ : R →+* S)
    (c : R) (f : SFAlg R) :
    SFAlg.mapRing φ (c • f) = φ c • SFAlg.mapRing φ f := by
  apply SFAlg.ext; apply Finsupp.ext; intro s
  change (SFAlg.mapRing φ (c • f)).coeff s = (φ c • SFAlg.mapRing φ f).coeff s
  rw [SFAlg.mapRing_coeff, coeff_smul, coeff_smul, SFAlg.mapRing_coeff, map_mul]

/-- Indicator of `T ⊆ A` taking values in `ZMod 3`. -/
private def ind3 (T A : Finset ℕ) : ZMod 3 :=
  if T ⊆ A then 1 else 0

private lemma ind3_mul (T₁ T₂ A : Finset ℕ) :
    ind3 T₁ A * ind3 T₂ A = ind3 (T₁ ∪ T₂) A := by
  simp only [ind3, Finset.union_subset_iff]
  by_cases h₁ : T₁ ⊆ A <;> by_cases h₂ : T₂ ⊆ A <;> simp [h₁, h₂]

private lemma ind3_empty (A : Finset ℕ) : ind3 ∅ A = 1 := by
  simp [ind3]

/-- Möbius alternating sum over all subsets `A ⊆ S`. -/
private def mobiusSum (S : Finset ℕ) (f : Finset ℕ → ZMod 3) : ZMod 3 :=
  ∑ A ∈ S.powerset, (-1 : ZMod 3) ^ (S.card - A.card) * f A

private lemma mobiusSum_add (S : Finset ℕ) (f g : Finset ℕ → ZMod 3) :
    mobiusSum S (fun A => f A + g A) = mobiusSum S f + mobiusSum S g := by
  simp only [mobiusSum, mul_add, Finset.sum_add_distrib]

private lemma mobiusSum_const_mul (S : Finset ℕ) (c : ZMod 3) (f : Finset ℕ → ZMod 3) :
    mobiusSum S (fun A => c * f A) = c * mobiusSum S f := by
  simp only [mobiusSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun A _ => by ring

private lemma mobiusSum_sum {ι : Type*} (I : Finset ι) (S : Finset ℕ)
    (f : ι → Finset ℕ → ZMod 3) :
    mobiusSum S (fun A => ∑ i ∈ I, f i A) = ∑ i ∈ I, mobiusSum S (f i) := by
  classical
  induction I using Finset.induction with
  | empty => simp [mobiusSum]
  | @insert a I ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [mobiusSum_add, ih]

private lemma mobiusSum_congr (S : Finset ℕ) {f g : Finset ℕ → ZMod 3}
    (h : ∀ A ∈ S.powerset, f A = g A) : mobiusSum S f = mobiusSum S g :=
  Finset.sum_congr rfl fun A hA => by rw [h A hA]

private lemma mobiusSum_ind3_of_not_subset {S T : Finset ℕ} (hnot : ¬ S ⊆ T) :
    mobiusSum S (ind3 T) = 0 := by
  obtain ⟨s, hsS, hsT⟩ := Finset.not_subset.mp hnot
  let P0 := S.powerset.filter (fun A => s ∉ A)
  let P1 := S.powerset.filter (fun A => s ∈ A)
  have hsplit : mobiusSum S (ind3 T) =
      (∑ A ∈ P0, (-1 : ZMod 3) ^ (S.card - A.card) * ind3 T A) +
      (∑ A ∈ P1, (-1 : ZMod 3) ^ (S.card - A.card) * ind3 T A) := by
    rw [mobiusSum, ← Finset.sum_filter_add_sum_filter_not S.powerset (fun A => s ∉ A)]
    congr 1
    exact Finset.sum_congr (by ext A; simp [P1]) fun _ _ => rfl
  have hP1 : ∑ A ∈ P1, (-1 : ZMod 3) ^ (S.card - A.card) * ind3 T A =
      ∑ A ∈ P0, (-1 : ZMod 3) ^ (S.card - (insert s A).card) * ind3 T (insert s A) := by
    refine Finset.sum_bij (fun A _ => A.erase s) ?_ ?_ ?_ ?_
    · intro A hA
      simp only [P1, Finset.mem_filter, Finset.mem_powerset] at hA
      simp only [P0, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.Subset.trans (Finset.erase_subset s A) hA.1, Finset.notMem_erase s A⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      simp only [P1, Finset.mem_filter] at hA₁ hA₂
      rw [← Finset.insert_erase hA₁.2, ← Finset.insert_erase hA₂.2, heq]
    · intro A hA
      simp only [P0, Finset.mem_filter, Finset.mem_powerset] at hA
      refine ⟨insert s A, ?_, Finset.erase_insert hA.2⟩
      simp only [P1, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset hsS hA.1, Finset.mem_insert_self s A⟩
    · intro A hA
      simp only [P1, Finset.mem_filter] at hA
      rw [Finset.insert_erase hA.2]
  rw [hsplit, hP1, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun A hA => ?_
  simp only [P0, Finset.mem_filter, Finset.mem_powerset] at hA
  have hind : ind3 T (insert s A) = ind3 T A := by
    have hiff : T ⊆ insert s A ↔ T ⊆ A := by
      constructor
      · intro h t ht
        have := h ht
        rcases Finset.mem_insert.mp this with rfl | htA
        · exact absurd ht hsT
        · exact htA
      · exact fun h => Finset.Subset.trans h (Finset.subset_insert s A)
    simp only [ind3, hiff]
  have hcard : (insert s A).card = A.card + 1 := Finset.card_insert_of_notMem hA.2
  have hle : A.card + 1 ≤ S.card := by
    rw [← hcard]
    exact Finset.card_le_card (Finset.insert_subset hsS hA.1)
  have hsub : S.card - A.card = (S.card - (insert s A).card) + 1 := by omega
  rw [hind, hsub, pow_succ]
  ring

private lemma mobiusSum_ind3_self (S : Finset ℕ) : mobiusSum S (ind3 S) = 1 := by
  rw [mobiusSum, Finset.sum_eq_single S]
  · simp [ind3]
  · intro A hA hne
    have hsub : A ⊆ S := Finset.mem_powerset.mp hA
    have hnot : ¬ S ⊆ A := fun h => hne (Finset.Subset.antisymm hsub h)
    simp [ind3, hnot]
  · intro hnot; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl S)) hnot

/-- A function `Finset ℕ → ZMod 3` has multilinear degree `≤ d`. -/
private def HasDegLe (d : ℕ) (f : Finset ℕ → ZMod 3) : Prop :=
  ∃ (L : Finset (Finset ℕ)) (c : Finset ℕ → ZMod 3),
    (∀ T ∈ L, T.card ≤ d) ∧ ∀ A, f A = ∑ T ∈ L, c T * ind3 T A

private lemma hasDegLe_const (c : ZMod 3) : HasDegLe 0 (fun _ => c) := by
  refine ⟨{∅}, fun _ => c, fun T hT => by simp [Finset.mem_singleton.mp hT], fun A => ?_⟩
  simp [ind3_empty]

private lemma hasDegLe_lin (S : Finset ℕ) (w : ℕ → ZMod 3) :
    HasDegLe 1 (fun A => ∑ t ∈ S, w t * ind3 {t} A) := by
  refine ⟨S.image (fun t => ({t} : Finset ℕ)),
    fun T => ∑ t ∈ S, if ({t} : Finset ℕ) = T then w t else 0,
    fun T hT => ?_, fun A => ?_⟩
  · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hT
    simp
  · rw [Finset.sum_image (by intro a _ b _ h; exact Finset.singleton_injective h)]
    refine Finset.sum_congr rfl fun t ht => ?_
    dsimp only
    rw [Finset.sum_eq_single t]
    · simp
    · intro u _ hne
      have : ({u} : Finset ℕ) ≠ {t} := fun h => hne (Finset.singleton_injective h)
      simp [this]
    · intro hnot; exact absurd ht hnot

private lemma hasDegLe_smul {d : ℕ} {f : Finset ℕ → ZMod 3} (c : ZMod 3) (hf : HasDegLe d f) :
    HasDegLe d (fun A => c * f A) := by
  obtain ⟨L, w, hL, hEq⟩ := hf
  refine ⟨L, fun T => c * w T, hL, fun A => ?_⟩
  dsimp only
  rw [hEq A, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ => by ring

private lemma hasDegLe_mul {d₁ d₂ : ℕ} {f₁ f₂ : Finset ℕ → ZMod 3}
    (h₁ : HasDegLe d₁ f₁) (h₂ : HasDegLe d₂ f₂) :
    HasDegLe (d₁ + d₂) (fun A => f₁ A * f₂ A) := by
  obtain ⟨L₁, w₁, hL₁, hEq₁⟩ := h₁
  obtain ⟨L₂, w₂, hL₂, hEq₂⟩ := h₂
  let L := (L₁ ×ˢ L₂).image (fun p => p.1 ∪ p.2)
  refine ⟨L, fun T => ∑ p ∈ L₁ ×ˢ L₂, if p.1 ∪ p.2 = T then w₁ p.1 * w₂ p.2 else 0, ?_, ?_⟩
  · intro T hT
    obtain ⟨⟨T₁, T₂⟩, hp, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hT₁, hT₂⟩ := Finset.mem_product.mp hp
    exact le_trans (Finset.card_union_le T₁ T₂) (Nat.add_le_add (hL₁ T₁ hT₁) (hL₂ T₂ hT₂))
  · intro A
    dsimp only
    rw [hEq₁ A, hEq₂ A, Finset.sum_mul_sum, ← Finset.sum_product']
    have h1 : ∀ p ∈ L₁ ×ˢ L₂, w₁ p.1 * ind3 p.1 A * (w₂ p.2 * ind3 p.2 A) =
        (w₁ p.1 * w₂ p.2) * ind3 (p.1 ∪ p.2) A := fun p _ => by
      rw [← ind3_mul]; ring
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_eq_single (p.1 ∪ p.2)]
    · simp
    · intro T _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_image.mpr ⟨p, hp, rfl⟩) hnot

private lemma hasDegLe_prod {ι : Type*} (I : Finset ι) (d : ι → ℕ)
    (f : ι → Finset ℕ → ZMod 3) (hf : ∀ i ∈ I, HasDegLe (d i) (f i)) :
    HasDegLe (∑ i ∈ I, d i) (fun A => ∏ i ∈ I, f i A) := by
  classical
  induction I using Finset.induction with
  | empty => simpa using hasDegLe_const 1
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha]
    have hprod : (fun A => ∏ i ∈ insert a I, f i A) = fun A => f a A * ∏ i ∈ I, f i A :=
      funext fun A => Finset.prod_insert ha
    rw [hprod]
    exact hasDegLe_mul (hf a (Finset.mem_insert_self a I))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma mobiusSum_eq_zero_of_hasDegLe {S : Finset ℕ} {d : ℕ} {f : Finset ℕ → ZMod 3}
    (hf : HasDegLe d f) (hd : d < S.card) : mobiusSum S f = 0 := by
  obtain ⟨L, w, hL, hEq⟩ := hf
  have : mobiusSum S f = mobiusSum S (fun A => ∑ T ∈ L, w T * ind3 T A) :=
    mobiusSum_congr S fun A _ => hEq A
  rw [this, mobiusSum_sum]
  refine Finset.sum_eq_zero fun T hT => ?_
  rw [mobiusSum_const_mul]
  have hnot : ¬ S ⊆ T := by
    intro hsub
    have := Finset.card_le_card hsub
    have := hL T hT
    omega
  rw [mobiusSum_ind3_of_not_subset hnot, mul_zero]

/-- Product of `X (φ p)` in `SFAlg K` is `single (image φ univ) 1` if `φ` is injective, else `0`. -/
private lemma prod_X_eq {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → ℕ) :
    (∏ p : ι, (X (φ p) : SFAlg K)) =
      if Function.Injective φ then ⟨Finsupp.single (Finset.univ.image φ) 1⟩ else 0 := by
  have hgen : ∀ (s : Finset ι), (∏ p ∈ s, (X (φ p) : SFAlg K)) =
      if Set.InjOn φ (s : Set ι) then ⟨Finsupp.single (s.image φ) 1⟩ else 0 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.coe_empty, Set.injOn_empty, ↓reduceIte]
      rfl
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih]
      by_cases hInj : Set.InjOn φ (s : Set ι)
      · simp only [hInj, ↓reduceIte]
        have hmul_single : (X (φ a) : SFAlg K) * (⟨Finsupp.single (s.image φ) 1⟩ : SFAlg K) =
            if φ a ∈ s.image φ then 0 else ⟨Finsupp.single (insert (φ a) (s.image φ)) 1⟩ := by
          change single {φ a} (1 : K) * single (s.image φ) (1 : K) = _
          rw [single_mul_single, one_mul]
          by_cases hmem : φ a ∈ s.image φ
          · have hnd : ¬ Disjoint ({φ a} : Finset ℕ) (s.image φ) := by
              rw [Finset.disjoint_singleton_left]; exact not_not.mpr hmem
            simp only [hnd, hmem, ↓reduceIte]
          · have hd : Disjoint ({φ a} : Finset ℕ) (s.image φ) :=
              Finset.disjoint_singleton_left.mpr hmem
            simp only [hd, hmem, ↓reduceIte, Finset.singleton_union]
            rfl
        rw [hmul_single]
        by_cases hmem : φ a ∈ s.image φ
        · have hnot : ¬ Set.InjOn φ ((insert a s : Finset ι) : Set ι) := by
            intro hI
            obtain ⟨b, hbs, hba⟩ := Finset.mem_image.mp hmem
            have heq := hI (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
              (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hbs)) hba.symm
            exact ha (heq ▸ hbs)
          simp only [hmem, hnot, ↓reduceIte]
        · have hI' : Set.InjOn φ ((insert a s : Finset ι) : Set ι) := by
            intro x hx y hy hxy
            rw [Finset.mem_coe, Finset.mem_insert] at hx hy
            rcases hx with rfl | hxs <;> rcases hy with rfl | hys
            · rfl
            · exact absurd (Finset.mem_image.mpr ⟨y, hys, hxy.symm⟩) hmem
            · exact absurd (Finset.mem_image.mpr ⟨x, hxs, hxy⟩) hmem
            · exact hInj hxs hys hxy
          simp only [hmem, hI', ↓reduceIte, Finset.image_insert]
      · simp only [hInj, ↓reduceIte, mul_zero]
        have hnot : ¬ Set.InjOn φ ((insert a s : Finset ι) : Set ι) :=
          fun hI => hInj (hI.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        simp only [hnot, ↓reduceIte]
  simpa [Set.injOn_univ] using hgen Finset.univ

/-- Combinatorial Nullstellensatz over `ZMod 3` on `{0, 1}^S` directly from a nonzero `prodSq` coefficient! -/
private lemma exists_subset_sum_eq_of_prodSq_coeff_ne_zero {n : ℕ}
    (T_all : Finset ℕ) (M : Fin n → ℕ → ZMod 3) (v : Fin n → ZMod 3)
    (S : Finset ℕ) (hST : S ⊆ T_all) (hScard : S.card = 2 * n)
    (hcoeff : (∏ i : Fin n, (∑ t ∈ T_all, M i t • (X t : SFAlg (ZMod 3))) ^ 2).coeff S ≠ 0) :
    ∃ A ⊆ S, ∀ i : Fin n, ∑ t ∈ A, M i t = v i := by
  -- 1. Compute mobiusSum S of F(A) = ∏ i, (1 - (∑ t ∈ A, M i t - v i)^2)
  let F : Finset ℕ → ZMod 3 := fun A => ∏ i : Fin n, (1 - (∑ t ∈ A, M i t - v i) ^ 2)
  let L_i : Fin n → Finset ℕ → ZMod 3 := fun i A => ∑ t ∈ S, M i t * ind3 {t} A
  let term : Fin n → Fin 3 → Finset ℕ → ZMod 3 := fun i r A =>
    match r with
    | ⟨0, _⟩ => 1 - v i ^ 2
    | ⟨1, _⟩ => (2 * v i) * L_i i A
    | ⟨2, _⟩ => -(L_i i A ^ 2)
  have hF_eq : ∀ A ∈ S.powerset, F A = ∏ i : Fin n, ∑ r : Fin 3, term i r A := by
    intro A hA
    have hAS : A ⊆ S := Finset.mem_powerset.mp hA
    refine Finset.prod_congr rfl fun i _ => ?_
    have hL : L_i i A = ∑ t ∈ A, M i t := by
      simp only [L_i, ind3, Finset.singleton_subset_iff, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext t; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hAS h, h⟩⟩
    rw [Fin.sum_univ_three]
    change 1 - (∑ t ∈ A, M i t - v i) ^ 2 = (1 - v i ^ 2) + (2 * v i) * L_i i A + -(L_i i A ^ 2)
    rw [hL]; ring
  have hmob_F : mobiusSum S F =
      ∑ c : Fin n → Fin 3, mobiusSum S (fun A => ∏ i : Fin n, term i (c i) A) := by
    rw [mobiusSum_congr S hF_eq]
    have hexp : ∀ A, (∏ i : Fin n, ∑ r : Fin 3, term i r A) =
        ∑ c : Fin n → Fin 3, ∏ i : Fin n, term i (c i) A := fun A =>
      Fintype.prod_sum (fun i r => term i r A)
    rw [mobiusSum_congr S fun A _ => hexp A, mobiusSum_sum]
  have hterm_deg : ∀ i (r : Fin 3), HasDegLe r.1 (term i r) := by
    intro i r
    fin_cases r
    · exact hasDegLe_const (1 - v i ^ 2)
    · exact hasDegLe_smul (2 * v i) (hasDegLe_lin S (M i))
    · have hsq : term i 2 = fun A => (-1 : ZMod 3) * (L_i i A * L_i i A) := by
        funext A; simp only [term]; ring
      rw [hsq]
      exact hasDegLe_smul (-1) (hasDegLe_mul (hasDegLe_lin S (M i)) (hasDegLe_lin S (M i)))
  have hmob_only2 : mobiusSum S F =
      mobiusSum S (fun A => ∏ i : Fin n, term i 2 A) := by
    rw [hmob_F, Finset.sum_eq_single (fun _ : Fin n => (2 : Fin 3))]
    · intro c _ hne
      have hex : ∃ i : Fin n, (c i).1 < 2 := by
        by_contra hall; push Not at hall
        apply hne; funext i
        have hlt := (c i).2
        have hge := hall i
        exact Fin.ext (by omega)
      obtain ⟨i₀, hi₀⟩ := hex
      have hsum_lt : ∑ i : Fin n, (c i).1 < S.card := by
        have h1 : ∑ i : Fin n, (c i).1 < ∑ _i : Fin n, 2 :=
          Finset.sum_lt_sum (fun i _ => by have := (c i).2; omega) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
        omega
      exact mobiusSum_eq_zero_of_hasDegLe
        (hasDegLe_prod Finset.univ (fun i => (c i).1) (fun i => term i (c i))
          (fun i _ => hterm_deg i (c i))) hsum_lt
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  -- 2. Relate mobiusSum of ∏ i, -(L_i i A)^2 to (-1)^n * (prodSq coeff S)
  have hprod_neg : (fun A => ∏ i : Fin n, term i 2 A) =
      fun A => (-1 : ZMod 3) ^ n * ∏ p : Fin n × Fin 2, L_i p.1 A := by
    funext A
    have h1 : ∀ i : Fin n, term i 2 A = (-1 : ZMod 3) * (L_i i A * L_i i A) := fun i => by
      simp only [term]; ring
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Fintype.prod_prod_type]
    simp_rw [Fin.prod_univ_two, Finset.prod_mul_distrib]
  rw [hprod_neg, mobiusSum_const_mul] at hmob_only2
  -- Expand ∏ p : Fin n × Fin 2, ∑ t ∈ S, M p.1 t * ind3 {t} A
  have hprod_L : ∀ A, (∏ p : Fin n × Fin 2, L_i p.1 A) =
      ∑ φ : Fin n × Fin 2 → S, (∏ p : Fin n × Fin 2, M p.1 (φ p).1) *
        ind3 (Finset.univ.image (fun p => (φ p).1)) A := by
    intro A
    have hL' : ∀ p : Fin n × Fin 2, L_i p.1 A = ∑ t : S, M p.1 t.1 * ind3 {t.1} A := fun p => by
      simp only [L_i, ← Finset.sum_coe_sort S]
    simp_rw [hL', Fintype.prod_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    have hind_prod : ∀ (I : Finset (Fin n × Fin 2)),
        (∏ p ∈ I, ind3 {(φ p).1} A) = ind3 (I.image (fun p => (φ p).1)) A := by
      intro I
      induction I using Finset.induction with
      | empty => simp [ind3_empty]
      | @insert a I ha ih =>
        rw [Finset.prod_insert ha, ih, ind3_mul, Finset.image_insert, Finset.singleton_union]
    exact hind_prod Finset.univ
  have hmob_L : mobiusSum S (fun A => ∏ p : Fin n × Fin 2, L_i p.1 A) =
      ∑ φ : Fin n × Fin 2 → S,
        if Finset.univ.image (fun p => (φ p).1) = S then ∏ p : Fin n × Fin 2, M p.1 (φ p).1 else 0 := by
    rw [mobiusSum_congr S fun A _ => hprod_L A, mobiusSum_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [mobiusSum_const_mul]
    have hsub : Finset.univ.image (fun p => (φ p).1) ⊆ S := by
      intro t ht; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht; exact (φ p).2
    by_cases heq : Finset.univ.image (fun p => (φ p).1) = S
    · simp only [heq, ↓reduceIte, mobiusSum_ind3_self, mul_one]
    · simp only [heq, ↓reduceIte]
      have hnot : ¬ S ⊆ Finset.univ.image (fun p => (φ p).1) :=
        fun h => heq (Finset.Subset.antisymm hsub h)
      rw [mobiusSum_ind3_of_not_subset hnot, mul_zero]
  -- 3. Expand (∏ i, (∑ t ∈ T_all, M i t • X t)^2).coeff S identically
  have hsf_exp : (∏ i : Fin n, (∑ t ∈ T_all, M i t • (X t : SFAlg (ZMod 3))) ^ 2) =
      ∑ φ : Fin n × Fin 2 → T_all,
        (∏ p : Fin n × Fin 2, M p.1 (φ p).1) • (∏ p : Fin n × Fin 2, (X (φ p).1 : SFAlg (ZMod 3))) := by
    have hsq : ∀ i : Fin n, (∑ t ∈ T_all, M i t • (X t : SFAlg (ZMod 3))) ^ 2 =
        ∏ _k : Fin 2, ∑ t : T_all, M i t.1 • (X t.1 : SFAlg (ZMod 3)) := fun i => by
      rw [sq, Fin.prod_univ_two, ← Finset.sum_coe_sort T_all]
    simp_rw [hsq]
    have hprod : (∏ i : Fin n, ∏ _k : Fin 2, ∑ t : T_all, M i t.1 • (X t.1 : SFAlg (ZMod 3))) =
        ∏ p : Fin n × Fin 2, ∑ t : T_all, M p.1 t.1 • (X t.1 : SFAlg (ZMod 3)) :=
      (Fintype.prod_prod_type (fun p : Fin n × Fin 2 =>
        ∑ t : T_all, M p.1 t.1 • (X t.1 : SFAlg (ZMod 3)))).symm
    rw [hprod, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    have hpull : ∀ (I : Finset (Fin n × Fin 2)),
        (∏ p ∈ I, M p.1 (φ p).1 • (X (φ p).1 : SFAlg (ZMod 3))) =
          (∏ p ∈ I, M p.1 (φ p).1) • (∏ p ∈ I, (X (φ p).1 : SFAlg (ZMod 3))) := by
      intro I
      induction I using Finset.induction with
      | empty => simp
      | @insert a I ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih,
            smul_mul_assoc, mul_smul_comm, smul_smul]
    exact hpull Finset.univ
  have hsf_coeff : (∏ i : Fin n, (∑ t ∈ T_all, M i t • (X t : SFAlg (ZMod 3))) ^ 2).coeff S =
      ∑ φ : Fin n × Fin 2 → T_all,
        if Finset.univ.image (fun p => (φ p).1) = S then ∏ p : Fin n × Fin 2, M p.1 (φ p).1 else 0 := by
    rw [hsf_exp, coeff_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [coeff_smul, prod_X_eq (fun p => (φ p).1)]
    by_cases hImg : Finset.univ.image (fun p => (φ p).1) = S
    · have hInj : Function.Injective (fun p : Fin n × Fin 2 => (φ p).1) := by
        have hcard : (Finset.univ.image (fun p : Fin n × Fin 2 => (φ p).1)).card =
            Fintype.card (Fin n × Fin 2) := by
          rw [hImg, hScard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
        exact fun p₁ p₂ h => (Finset.injOn_of_card_image_eq hcard) (Finset.mem_univ p₁) (Finset.mem_univ p₂) h
      simp only [hImg, hInj, ↓reduceIte, coeff, Finsupp.single_eq_same, mul_one]
    · simp only [hImg, ↓reduceIte]
      by_cases hInj : Function.Injective (fun p : Fin n × Fin 2 => (φ p).1)
      · simp only [hInj, ↓reduceIte, coeff, Finsupp.single_apply, hImg, mul_zero]
      · simp only [hInj, ↓reduceIte, coeff_zero, mul_zero]
  have hsum_eq :
      (∑ φ : Fin n × Fin 2 → S,
        if Finset.univ.image (fun p => (φ p).1) = S then ∏ p : Fin n × Fin 2, M p.1 (φ p).1 else 0) =
      (∑ φ : Fin n × Fin 2 → T_all,
        if Finset.univ.image (fun p => (φ p).1) = S then ∏ p : Fin n × Fin 2, M p.1 (φ p).1 else 0) := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun φ _ p => ⟨(φ p).1, hST (φ p).2⟩) ?_ ?_ ?_ ?_
    · intro φ hφ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
      exact hφ
    · intro φ₁ _ φ₂ _ heq
      funext p
      exact Subtype.ext (congrArg (Subtype.val : T_all → ℕ) (congrFun heq p))
    · intro ψ hψ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ
      have hmemS : ∀ p, (ψ p).1 ∈ S := fun p => by
        rw [← hψ]; exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
      refine ⟨fun p => ⟨(ψ p).1, hmemS p⟩, ?_, by funext p; exact Subtype.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hψ
    · intro _ _; rfl
  -- 4. Conclude mobiusSum S F ≠ 0, hence ∃ A ⊆ S with F A ≠ 0
  have hmob_ne : mobiusSum S F ≠ 0 := by
    rw [hmob_only2, hmob_L, hsum_eq, ← hsf_coeff]
    have hsign : (-1 : ZMod 3) ^ n ≠ 0 := pow_ne_zero n (by decide)
    exact mul_ne_zero hsign hcoeff
  have hexA : ∃ A ∈ S.powerset, F A ≠ 0 := by
    by_contra hall; push Not at hall
    apply hmob_ne
    rw [mobiusSum]
    exact Finset.sum_eq_zero fun A hA => by rw [hall A hA, mul_zero]
  obtain ⟨A, hA, hFA⟩ := hexA
  refine ⟨A, Finset.mem_powerset.mp hA, fun i => ?_⟩
  have hfi : 1 - (∑ t ∈ A, M i t - v i) ^ 2 ≠ 0 := by
    intro h0
    apply hFA
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  have hsub0 : ∑ t ∈ A, M i t - v i = 0 := by
    have hz : ∀ z : ZMod 3, 1 - z ^ 2 ≠ 0 → z = 0 := by decide
    exact hz _ hfi
  exact sub_eq_zero.mp hsub0

/-- Core theorem (Yu25 Theorem 3 + CN): for `n ≥ 1` and 4 linear automorphisms of `𝔽₃ n`,
their 4 standard cubes sum to all of `𝔽₃ n`. -/
private lemma four_cubes_cover_pos {n : ℕ} (hn : 1 ≤ n)
    (φ : Fin 4 → 𝔽₃ n ≃ₗ[ZMod 3] 𝔽₃ n) (v : 𝔽₃ n) :
    ∃ x : Fin 4 → 𝔽₃ n, (∀ r, x r ∈ StandardCube n) ∧ ∑ r : Fin 4, φ r (x r) = v := by
  -- Work over the infinite field K = FractionRing (Polynomial (ZMod 3)) of characteristic 3
  let K := FractionRing (Polynomial (ZMod 3))
  let ι : ZMod 3 →+* K := (algebraMap (Polynomial (ZMod 3)) K).comp Polynomial.C
  have hι_inj : Function.Injective ι :=
    (IsFractionRing.injective (Polynomial (ZMod 3)) K).comp Polynomial.C_injective
  have : CharP K 3 := ⟨fun k => by
    rw [← map_natCast ι, ← map_zero ι, hι_inj.eq_iff, ZMod.natCast_eq_zero_iff]⟩
  have : Infinite K := Infinite.of_injective (algebraMap (Polynomial (ZMod 3)) K)
    (IsFractionRing.injective (Polynomial (ZMod 3)) K)
  -- Encode (r, j) : Fin 4 × Fin n as r.1 * n + j.1 : ℕ
  let enc : Fin 4 × Fin n → ℕ := fun p => p.1.1 * n + p.2.1
  have henc_inj : Function.Injective enc := by
    intro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ h
    dsimp only [enc] at h
    have hr : r₁.1 = r₂.1 := by
      have h1 := j₁.2; have h2 := j₂.2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (r₁.1 + 1) * n ≤ r₂.1 * n := Nat.mul_le_mul_right n hlt
        nlinarith
      · have : (r₂.1 + 1) * n ≤ r₁.1 * n := Nat.mul_le_mul_right n hgt
        nlinarith
    have hj : j₁.1 = j₂.1 := by rw [hr] at h; omega
    exact Prod.ext (Fin.ext hr) (Fin.ext hj)
  -- Matrix M : Fin n → ℕ → ZMod 3 with M i (enc (r, j)) = φ r (Pi.single j 1) i
  let B : Fin 4 → Fin n → Fin n → ZMod 3 := fun r i j => φ r (Pi.single j 1) i
  let T_all : Finset ℕ := Finset.univ.image enc
  let M : Fin n → ℕ → ZMod 3 := fun i t =>
    if h : ∃ p : Fin 4 × Fin n, enc p = t then
      B (Classical.choose h).1 i (Classical.choose h).2
    else 0
  have hM_enc : ∀ r i j, M i (enc (r, j)) = B r i j := by
    intro r i j
    have hex : ∃ p : Fin 4 × Fin n, enc p = enc (r, j) := ⟨(r, j), rfl⟩
    simp only [M, hex, ↓reduceDIte]
    have hp : Classical.choose hex = (r, j) := henc_inj (Classical.choose_spec hex)
    rw [hp]
  -- Linear forms over ZMod 3 and over K
  let u3 : Fin n → SFAlg (ZMod 3) := fun i =>
    ∑ t ∈ T_all, M i t • (X t : SFAlg (ZMod 3))
  let uK_alg : Fin n → SFAlg K := fun i => SFAlg.mapRing ι (u3 i)
  have huK_hom : ∀ i : Fin n, IsHomog 1 (uK_alg i) := by
    intro i
    have hsum : uK_alg i = ∑ t ∈ T_all, ι (M i t) • (X t : SFAlg K) := by
      simp only [uK_alg, u3, map_sum, SFAlg.mapRing_smul, SFAlg.mapRing_X]
    rw [hsum]
    exact isHomog_sum T_all _ fun t _ => isHomog_smul _ (isHomog_X t)
  let uK : Fin n → A1 K := fun i => ⟨uK_alg i, huK_hom i⟩
  have huK_coeff : ∀ i r j, (uK i).1.coeff {enc (r, j)} = ι (B r i j) := by
    intro i r j
    change (SFAlg.mapRing ι (u3 i)).coeff {enc (r, j)} = ι (B r i j)
    rw [SFAlg.mapRing_coeff, ← hM_enc r i j]
    congr 1
    simp only [u3, coeff_sum, coeff_smul]
    rw [Finset.sum_eq_single (enc (r, j))]
    · simp [X, coeff]
    · intro t _ hne
      have hne' : ({t} : Finset ℕ) ≠ {enc (r, j)} := fun h => hne (Finset.singleton_injective h)
      simp [X, coeff, hne']
    · intro hnot
      exact absurd (Finset.mem_image.mpr ⟨(r, j), Finset.mem_univ _, rfl⟩) hnot
  -- Key invertibility lemma: for each block r, if ∑ i, c i * ι (B r i j) = 0 for all j, then c = 0
  have hblock_inj : ∀ (r : Fin 4) (c : Fin n → K),
      (∀ j : Fin n, ∑ i : Fin n, c i * ι (B r i j) = 0) → ∀ i : Fin n, c i = 0 := by
    intro r c hc k
    -- Use inverse of φ r: for any k : Fin n, φ r ((φ r).symm (Pi.single k 1)) = Pi.single k 1
    -- Let d k j = ((φ r).symm (Pi.single k 1)) j. Then ∑ j, B r i j * d k j = (Pi.single k 1) i!
    let w : 𝔽₃ n := (φ r).symm (Pi.single k 1)
    have hphi_w : ∀ i : Fin n, ∑ j : Fin n, B r i j * w j = (Pi.single k (1 : ZMod 3) : 𝔽₃ n) i := by
      intro i
      have h1 : φ r w = Pi.single k 1 := (φ r).apply_symm_apply _
      have hw_sum : w = ∑ j : Fin n, w j • Pi.single j (1 : ZMod 3) := by
        ext j; simp [Pi.single_apply]
      have h2 := congrFun (h1 ▸ congrArg (φ r) hw_sum) i
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
      rw [h2]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hsum0 : ∑ j : Fin n, (∑ i : Fin n, c i * ι (B r i j)) * ι (w j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hc j, zero_mul]
    simp_rw [Finset.sum_mul] at hsum0
    rw [Finset.sum_comm] at hsum0
    have hsum1 : ∑ i : Fin n, c i * ι (∑ j : Fin n, B r i j * w j) = 0 := by
      rw [← hsum0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
    simp_rw [hphi_w] at hsum1
    rw [Finset.sum_eq_single k] at hsum1
    · simpa [Pi.single_eq_same] using hsum1
    · intro i _ hik
      simp [Pi.single_eq_of_ne hik]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  -- Show uK is linearly independent and U = span(range uK) has dim n and Covers U (4i - 2)
  have huK_indep : LinearIndependent K uK := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply hblock_inj 0 c
    intro j
    have hval := congrArg (fun q : A1 K => q.1.coeff {enc (0, j)}) hc
    rw [Submodule.coe_sum, coeff_sum] at hval
    simp only [Submodule.coe_smul, coeff_smul, huK_coeff, Submodule.coe_zero,
      coeff_zero] at hval
    exact hval
  let U : Submodule K (A1 K) := Submodule.span K (Set.range uK)
  have : FiniteDimensional K U := FiniteDimensional.span_of_finite K (Set.finite_range uK)
  have hU_dim : Module.finrank K U = n := by
    rw [finrank_span_eq_card huK_indep, Fintype.card_fin]
  have hU_cov : Covers U (fun i => 4 * i - 2 + 2 * 0) := by
    intro W hWU hW_pos S hWS
    have : FiniteDimensional K W := Submodule.finiteDimensional_of_le hWU
    -- For each block r : Fin 4, define π_r : A1 K →ₗ[K] (Fin n → K) by π_r(w)(j) = w.1.coeff {enc (r, j)}
    have hblock_card : ∀ r : Fin 4, Module.finrank K W ≤
        (Finset.univ.filter fun j : Fin n => enc (r, j) ∈ S).card := by
      intro r
      let Sr := Finset.univ.filter fun j : Fin n => enc (r, j) ∈ S
      let π : W →ₗ[K] (Sr → K) :=
        { toFun := fun w j => w.1.1.coeff {enc (r, j.1)}
          map_add' := fun w₁ w₂ => by funext j; simp
          map_smul' := fun c w => by funext j; simp [coeff_smul] }
      have hπ_inj : Function.Injective π := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro ⟨w, hwW⟩ hwker
        apply Subtype.ext
        have hwU : w ∈ U := hWU hwW
        rw [show U = Submodule.span K (Set.range uK) from rfl,
            Finsupp.mem_span_range_iff_exists_finsupp] at hwU
        obtain ⟨c, rfl⟩ := hwU
        have hsum_c : c.sum (fun i a => a • uK i) = ∑ i : Fin n, c i • uK i :=
          Finsupp.sum_fintype _ _ (fun _ => by simp)
        have hwker' : ∀ j : Sr, (∑ i : Fin n, c i • uK i).1.coeff {enc (r, j.1)} = 0 := fun j => by
          rw [← hsum_c]; exact congrFun hwker j
        have hwW' : ∑ i : Fin n, c i • uK i ∈ W := hsum_c ▸ hwW
        have hc0 : ∀ i : Fin n, c i = 0 := by
          apply hblock_inj r c
          intro j
          have hcoeff_eq : (∑ i : Fin n, c i • uK i).1.coeff {enc (r, j)} =
              ∑ i : Fin n, c i * ι (B r i j) := by
            rw [Submodule.coe_sum, coeff_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Submodule.coe_smul, coeff_smul, huK_coeff]
          rw [← hcoeff_eq]
          by_cases hjS : enc (r, j) ∈ S
          · have hmem : j ∈ Sr := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjS⟩
            exact hwker' ⟨j, hmem⟩
          · by_contra hne
            have hlin : enc (r, j) ∈ linSupp (∑ i : Fin n, c i • uK i).1 :=
              (mem_linSupp_iff_of_isHomog_one (∑ i : Fin n, c i • uK i).2 _).mpr hne
            exact hjS (hWS ⟨_, hwW', hlin⟩)
        change c.sum (fun i a => a • uK i) = 0
        rw [hsum_c]
        exact Finset.sum_eq_zero fun i _ => by rw [hc0 i, zero_smul]
      have hle := LinearMap.finrank_le_finrank_of_injective hπ_inj
      simpa [Module.finrank_pi_fintype] using hle
    -- Sum over r : Fin 4 and inject into S
    let blk : Fin 4 → Finset ℕ := fun r =>
      (Finset.univ.filter fun j : Fin n => enc (r, j) ∈ S).image (fun j => enc (r, j))
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 4)) blk := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp ht₁
      obtain ⟨j₂, _, hEq⟩ := Finset.mem_image.mp ht₂
      have := Prod.mk.inj (henc_inj hEq)
      exact hne this.1.symm
    have hbiUnion_sub : Finset.univ.biUnion blk ⊆ S := by
      intro t ht
      obtain ⟨r, _, ht'⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht'
      exact (Finset.mem_filter.mp hj).2
    have hcard_sum : ∑ r : Fin 4, (blk r).card ≤ S.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hbiUnion_sub
    have hblk_card : ∀ r : Fin 4, (blk r).card =
        (Finset.univ.filter fun j : Fin n => enc (r, j) ∈ S).card := fun r =>
      Finset.card_image_of_injective _ (fun j₁ j₂ h => (Prod.mk.inj (henc_inj h)).2)
    have h4 : 4 * Module.finrank K W ≤ S.card := by
      calc 4 * Module.finrank K W
          = ∑ _r : Fin 4, Module.finrank K W := by simp
        _ ≤ ∑ r : Fin 4, (blk r).card := Finset.sum_le_sum fun r _ => by rw [hblk_card r]; exact hblock_card r
        _ ≤ S.card := hcard_sum
    dsimp only; omega
  -- Apply Theorem 7 (A) with k = 0 to f = 1 => prodSq uK ≠ 0
  have hprodSq_K_ne : prodSq uK ≠ 0 := by
    intro h0
    have h1_inIm : InIm U (1 : SFAlg K) :=
      (theorem_7 n hn 0).2 U hU_dim hU_cov uK rfl 1 isHomog_one (by rw [h0, mul_zero])
    have h10 : (1 : SFAlg K) = 0 := eq_zero_of_isHomog_zero_of_inIm isHomog_one h1_inIm
    have hc1 := congrArg (fun q : SFAlg K => q.coeff ∅) h10
    simp [one_def, single, coeff] at hc1
  -- Pull back to SFAlg (ZMod 3): prodSq u3 ≠ 0
  let P3 : SFAlg (ZMod 3) := ∏ i : Fin n, (u3 i) ^ 2
  have hmap_P3 : SFAlg.mapRing ι P3 = prodSq uK := by
    simp only [P3, prodSq, map_prod, map_pow]
    rfl
  have hP3_ne : P3 ≠ 0 := by
    intro h0
    apply hprodSq_K_ne
    rw [← hmap_P3, h0, map_zero]
  have hsupp_ne : P3.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hP3_ne
    apply SFAlg.ext; apply Finsupp.ext; intro s
    change P3.coeff s = 0
    by_contra hne
    have hmem : s ∈ P3.support := Finsupp.mem_support_iff.mpr hne
    rw [hemp] at hmem; exact Finset.notMem_empty s hmem
  obtain ⟨S, hS⟩ := hsupp_ne
  have hcoeff_ne : P3.coeff S ≠ 0 := Finsupp.mem_support_iff.mp hS
  -- Verify S ⊆ T_all and S.card = 2 * n
  have hS_hom : S.card = 2 * n := by
    have hu3_hom : ∀ i : Fin n, IsHomog 1 (u3 i) := fun i =>
      isHomog_sum T_all _ fun t _ => isHomog_smul _ (isHomog_X t)
    have hP3_hom : IsHomog (2 * n) P3 :=
      isHomog_prodSq (fun i : Fin n => (⟨u3 i, hu3_hom i⟩ : A1 (ZMod 3)))
    exact hP3_hom S hS
  have hS_sub : S ⊆ T_all := by
    -- Every variable appearing in P3 is in T_all
    have hvar : ∀ (f g : SFAlg (ZMod 3)),
        (∀ U ∈ f.support, U ⊆ T_all) → (∀ V ∈ g.support, V ⊆ T_all) →
        ∀ W ∈ (f * g).support, W ⊆ T_all := by
      intro f g hf hg W hW
      have hne : (f * g).coeff W ≠ 0 := Finsupp.mem_support_iff.mp hW
      rw [coeff_mul] at hne
      obtain ⟨U, _, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨V, _, hne''⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      split_ifs at hne'' with hUV
      · have hU : U ∈ f.support := Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hne'')
        have hV : V ∈ g.support := Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne'')
        rw [← hUV.2]
        exact Finset.union_subset (hf U hU) (hg V hV)
      · exact absurd rfl hne''
    have hu3_sub : ∀ i : Fin n, ∀ U ∈ (u3 i).support, U ⊆ T_all := by
      intro i U hU
      have hne : (u3 i).coeff U ≠ 0 := Finsupp.mem_support_iff.mp hU
      simp only [u3, coeff_sum, coeff_smul] at hne
      obtain ⟨t, ht, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hUt : U = {t} := by
        by_contra hneU
        simp [X, single, coeff, Ne.symm hneU] at hne'
      rw [hUt, Finset.singleton_subset_iff]; exact ht
    have hP3_sub : ∀ (I : Finset (Fin n)), ∀ W ∈ (∏ i ∈ I, (u3 i) ^ 2).support, W ⊆ T_all := by
      intro I
      induction I using Finset.induction with
      | empty =>
        intro W hW
        have hne : (1 : SFAlg (ZMod 3)).coeff W ≠ 0 := Finsupp.mem_support_iff.mp hW
        have hW0 : W = ∅ := by
          by_contra hneW; simp [one_def, single, coeff, Ne.symm hneW] at hne
        rw [hW0]; exact Finset.empty_subset _
      | @insert a I ha ih =>
        rw [Finset.prod_insert ha]
        exact hvar _ _ (by rw [sq]; exact hvar _ _ (hu3_sub a) (hu3_sub a)) ih
    exact hP3_sub Finset.univ S hS
  -- Apply Combinatorial Nullstellensatz!
  obtain ⟨A, hAS, hAsum⟩ := exists_subset_sum_eq_of_prodSq_coeff_ne_zero T_all M v S hS_sub hS_hom hcoeff_ne
  -- Decode A ⊆ S ⊆ T_all into x : Fin 4 → 𝔽₃ n in StandardCube n
  let x : Fin 4 → 𝔽₃ n := fun r j => if enc (r, j) ∈ A then 1 else 0
  refine ⟨x, fun r j => by by_cases h : enc (r, j) ∈ A <;> simp [x, h], ?_⟩
  ext i
  rw [Finset.sum_apply]
  have hphi_x : ∀ r : Fin 4, φ r (x r) i = ∑ j : Fin n, if enc (r, j) ∈ A then B r i j else 0 := by
    intro r
    have hx_sum : x r = ∑ j : Fin n, x r j • Pi.single j (1 : ZMod 3) := by
      ext j; simp [Pi.single_apply]
    have h1 := congrFun (congrArg (φ r) hx_sum) i
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : enc (r, j) ∈ A <;> simp [x, B, h]
  simp_rw [hphi_x]
  rw [← Fintype.sum_prod_type', ← hAsum i]
  have hAT : A ⊆ T_all := Finset.Subset.trans hAS hS_sub
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => enc p) ?_ ?_ ?_ ?_
  · intro p hp; exact (Finset.mem_filter.mp hp).2
  · intro p₁ _ p₂ _ h; exact henc_inj h
  · intro t ht
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (hAT ht)
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ht⟩, rfl⟩
  · intro p _; exact (hM_enc p.1 i p.2).symm

private lemma mem_finset_sum_iff {ι α : Type*} [AddCommMonoid α]
    (I : Finset ι) (A : ι → Set α) (x : α) :
    x ∈ ∑ i ∈ I, A i ↔ ∃ f : ι → α, (∀ i ∈ I, f i ∈ A i) ∧ ∑ i ∈ I, f i = x := by
  classical
  induction I using Finset.induction generalizing x with
  | empty =>
    simp only [Finset.sum_empty, Set.mem_zero]
    exact ⟨fun hx => ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), hx.symm⟩,
      fun ⟨_, _, h⟩ => h.symm⟩
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha, Set.mem_add]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨f, hf, rfl⟩ := (ih z).mp hz
      refine ⟨Function.update f a y, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiI
        · simp [hy]
        · have hne : i ≠ a := fun h => ha (h ▸ hiI)
          simp [hne, hf i hiI]
      · rw [Finset.sum_insert ha, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        simp [hne]
    · rintro ⟨f, hf, rfl⟩
      refine ⟨f a, hf a (Finset.mem_insert_self a I), ∑ i ∈ I, f i, ?_, ?_⟩
      · exact (ih _).mpr ⟨f, fun i hi => hf i (Finset.mem_insert_of_mem hi), rfl⟩
      · rw [Finset.sum_insert ha]

end CubesProof

attribute [-instance] ZMod.instField

/-- [Yu25] has solved the original problem (with 100 replaced by 4) -/
theorem green_26.variants.yu25 :
    ∀ n : ℕ,
    ∀ A : Fin 4 → Set (𝔽₃ n), (∀ i, IsCube (A i)) →
      ∑ i, A i = univ := by
  intro n A hA
  choose φ hφ using hA
  ext v
  simp only [mem_univ, iff_true]
  rw [mem_finset_sum_iff]
  rcases n with _ | n'
  · -- n = 0: 𝔽₃ 0 is a subsingleton and 0 ∈ StandardCube 0
    refine ⟨fun _ => 0, fun r _ => ?_, Subsingleton.elim _ _⟩
    rw [hφ r]
    exact ⟨0, fun j => Fin.elim0 j, map_zero (φ r)⟩
  · obtain ⟨x, hx_cube, hsum⟩ := four_cubes_cover_pos (Nat.succ_pos n') φ v
    refine ⟨fun r => φ r (x r), fun r _ => ?_, hsum⟩
    rw [hφ r]; exact ⟨x r, hx_cube r, rfl⟩

/--
Let $A_1, \dots, A_{100}$ be "cubes" in $\mathbb{F}^n_3$.
Is it true that $A_1 + \dots + A_{100} = \mathbb{F}^n_3$?
-/
theorem green_26 :
    ∀ n : ℕ,
      ∀ A : Fin 100 → Set (𝔽₃ n), (∀ i, IsCube (A i)) →
      ∑ i, A i = univ := by
  intro n A hA
  have h4 := green_26.variants.yu25 n (fun r : Fin 4 => A ⟨r.1, by omega⟩) (fun r => hA ⟨r.1, by omega⟩)
  have h0_mem : ∀ k : Fin 100, (0 : 𝔽₃ n) ∈ A k := by
    intro k
    obtain ⟨φ, hφ⟩ := hA k
    rw [hφ]
    exact ⟨0, fun _ => Or.inl rfl, map_zero φ⟩
  ext v
  simp only [mem_univ, iff_true]
  have hv4 : v ∈ ∑ r : Fin 4, A ⟨r.1, by omega⟩ := by rw [h4]; exact mem_univ v
  rw [mem_finset_sum_iff] at hv4 ⊢
  obtain ⟨y, hy, hysum⟩ := hv4
  let z : Fin 100 → 𝔽₃ n := fun k => if hk : k.1 < 4 then y ⟨k.1, hk⟩ else 0
  refine ⟨z, ?_, ?_⟩
  · intro k _
    by_cases hk : k.1 < 4
    · simp only [z, hk, ↓reduceDIte]
      exact hy ⟨k.1, hk⟩ (Finset.mem_univ _)
    · simp only [z, hk, ↓reduceDIte]
      exact h0_mem k
  · rw [← hysum]
    have hfilt : ∑ k : Fin 100, z k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin 100 => k.1 < 4), z k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnot => ?_
      have hk : ¬ k.1 < 4 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
      simp [z, hk]
    rw [hfilt]
    refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ _ k₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)
    · intro r _
      exact ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, Fin.ext rfl⟩
    · intro k hk
      simp [z, (Finset.mem_filter.mp hk).2]

end Green26
