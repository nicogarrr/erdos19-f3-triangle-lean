module

public import EFLF3.SmallPot
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic

namespace EFLF3

/-- Oriented conflict polynomial; each entry `(i,j)` contributes `Xⱼ - Xᵢ`. -/
@[expose] public noncomputable def conflictPolynomial {ι : Type*} (E : List (ι × ι)) :
    MvPolynomial ι ℤ := (E.map fun e => MvPolynomial.X e.2 - MvPolynomial.X e.1).prod

public theorem conflictPolynomial_totalDegree_le {ι : Type*} (E : List (ι × ι)) :
    (conflictPolynomial E).totalDegree ≤ E.length := by
  induction E with
  | nil => simp [conflictPolynomial]
  | cons e E ih =>
    change ((MvPolynomial.X e.2 - MvPolynomial.X e.1) * conflictPolynomial E).totalDegree ≤ E.length + 1
    have hfac : (MvPolynomial.X e.2 - (MvPolynomial.X e.1 : MvPolynomial ι ℤ)).totalDegree ≤ 1 := by
      simpa using MvPolynomial.totalDegree_sub (MvPolynomial.X e.2) (MvPolynomial.X e.1 : MvPolynomial ι ℤ)
    have hmul := MvPolynomial.totalDegree_mul
      (MvPolynomial.X e.2 - MvPolynomial.X e.1) (conflictPolynomial E)
    omega

private theorem conflictPolynomial_eval_ne {ι : Type*} (E : List (ι × ι)) (v : ι → ℤ)
    (h : MvPolynomial.eval v (conflictPolynomial E) ≠ 0) :
    ∀ e ∈ E, v e.1 ≠ v e.2 := by
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [conflictPolynomial, List.map_cons, List.prod_cons,
      map_mul, map_sub, MvPolynomial.eval_X, mul_ne_zero_iff] at h
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hm
    · exact fun he => h.1 (sub_eq_zero.mpr he.symm)
    · exact ih h.2 _ hm

/-- The top-degree nonzero-coefficient criterion for list-colouring. Extra
factors are harmless; every required conflict must occur in one orientation. -/
public theorem listColouring_of_coeff {ι α : Type*} [Finite ι] [DecidableEq α] (G : ι → ι → Prop)
    (E : List (ι × ι)) (hCover : ∀ i j, G i j → (i,j) ∈ E ∨ (j,i) ∈ E)
    (d : ι →₀ ℕ) (hdegree : d.degree = E.length) (hcoeff : (conflictPolynomial E).coeff d ≠ 0)
    (enc : α ↪ ℤ) (L : ι → Finset α) (hL : ∀ i, d i < (L i).card) : HasListColouring G L := by
  classical
  have hUpper : (conflictPolynomial E).totalDegree ≤ d.degree :=
    hdegree ▸ conflictPolynomial_totalDegree_le E
  have hLower : d.degree ≤ (conflictPolynomial E).totalDegree :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)
  obtain ⟨v, hv, hvNZ⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
    (conflictPolynomial E) d hcoeff (Nat.le_antisymm hUpper hLower)
    (fun i => (L i).map enc) (by simpa using hL)
  have hex (i : ι) : ∃ a ∈ L i, enc a = v i := Finset.mem_map.mp (hv i)
  choose c hc hcv using hex
  refine ⟨c, hc, ?_⟩
  intro i j hij hEq
  have he : v i = v j := by rw [← hcv i, ← hcv j, hEq]
  rcases hCover i j hij with heij | heji
  · exact conflictPolynomial_eval_ne E v hvNZ (i,j) heij he
  · exact conflictPolynomial_eval_ne E v hvNZ (j,i) heji he.symm

/-- Computable recursion for the coefficient of the monomial with exponents
`d`. Choosing one term of each factor decrements its exponent and tracks its sign. -/
@[expose] public def conflictCoefficient {ι : Type*} [DecidableEq ι] [Fintype ι] :
    List (ι × ι) → (ι → ℕ) → ℤ
  | [], d => if ∀ i, d i = 0 then 1 else 0
  | (i,j) :: E, d =>
      (if d j = 0 then 0 else conflictCoefficient E (Function.update d j (d j - 1))) -
      (if d i = 0 then 0 else conflictCoefficient E (Function.update d i (d i - 1)))

private theorem exponent_sub_eq_update {ι : Type*} [DecidableEq ι] (d : ι →₀ ℕ) (i : ι) :
    ((d - Finsupp.single i 1 : ι →₀ ℕ) : ι → ℕ) = Function.update d i (d i - 1) := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

/-- The executable signed recurrence computes the actual polynomial coefficient. -/
public theorem conflictCoefficient_eq_coeff {ι : Type*} [DecidableEq ι] [Fintype ι]
    (E : List (ι × ι)) (d : ι →₀ ℕ) :
    conflictCoefficient E d = (conflictPolynomial E).coeff d := by
  induction E generalizing d with
  | nil =>
    simp only [conflictCoefficient, conflictPolynomial, List.map_nil, List.prod_nil, MvPolynomial.coeff_one]
    have he : (∀ i, d i = 0) ↔ d = 0 := by
      rw [Finsupp.ext_iff]; rfl
    simp only [he]
  | cons e E ih =>
    rcases e with ⟨i,j⟩
    change conflictCoefficient ((i,j) :: E) d =
      ((MvPolynomial.X j - MvPolynomial.X i) * conflictPolynomial E).coeff d
    rw [sub_mul, AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul']
    simp only [conflictCoefficient, Finsupp.mem_support_iff, ite_not, ← exponent_sub_eq_update, ih]

end EFLF3
