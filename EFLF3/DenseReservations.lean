module

public import EFLF3.DenseExceptional
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace EFLF3

/-- Number of private transversals through a given coordinate. -/
@[expose] public def coreDegree (F : Finset CoreTriple) (part point : Fin 3) : Nat :=
  (F.filter fun t => coord t part = point).card

/-- The three fictitious transversals used for the three reserved colours. -/
@[expose] public def reserveTransversal (r : Fin 3) : CoreTriple :=
  (r, r, perm3 4 r)

/-- Each private point occurs in exactly one fictitious transversal. -/
public theorem reserveTransversal_part_bijective (i : Fin 3) :
    Function.Bijective (fun r => coord (reserveTransversal r) i) := by
  have hinj : ∀ i a b : Fin 3, coord (reserveTransversal a) i =
      coord (reserveTransversal b) i → a = b := by decide +kernel
  have hsurj : ∀ i x : Fin 3, ∃ r : Fin 3, coord (reserveTransversal r) i = x := by decide +kernel
  exact ⟨fun _ _ => hinj i _ _, hsurj i⟩

public theorem reserveTransversal_not_modular : ∀ r : Fin 3, reserveTransversal r ∉ modularCore := by
  decide +kernel

/-- Each real modular triple contains a pair in one of the fictitious transversals,
and it cannot contain pairs from two distinct fictitious transversals. -/
public theorem reserveTransversal_pair_cover (t : CoreTriple) (ht : t ∈ modularCore) :
    ∃ r, ¬ CoreCompatible t (reserveTransversal r) ∧
      ∀ j, ¬ CoreCompatible t (reserveTransversal j) → j = r := by
  have h : ∀ a : CoreTriple, a ∈ modularCore →
      ∃ r, ¬ CoreCompatible a (reserveTransversal r) ∧
        ∀ j, ¬ CoreCompatible a (reserveTransversal j) → j = r := by decide +kernel
  exact h t ht

public theorem reserveTransversal_not_all_zero (r : Fin 3) :
    ∃ i : Fin 3, coord (reserveTransversal r) i ≠ 0 := by
  have h : ∀ r : Fin 3, ∃ i : Fin 3, coord (reserveTransversal r) i ≠ 0 := by decide +kernel
  exact h r

public theorem core_degree_dense2 (i x : Fin 3) :
    coreDegree (denseRepresentative 2) i x = if x = 0 then 3 else 2 := by
  have h : ∀ i x : Fin 3, coreDegree (denseRepresentative 2) i x = if x = 0 then 3 else 2 := by
    decide +kernel
  exact h i x

public theorem core_degree_dense4 (i x : Fin 3) :
    coreDegree (denseRepresentative 4) i x = if x = 0 then 2 else 3 := by
  have h : ∀ i x : Fin 3, coreDegree (denseRepresentative 4) i x = if x = 0 then 2 else 3 := by
    decide +kernel
  exact h i x

public theorem core_degree_dense5 (i x : Fin 3) : coreDegree (denseRepresentative 5) i x = 3 := by
  have h : ∀ i x : Fin 3, coreDegree (denseRepresentative 5) i x = 3 := by decide +kernel
  exact h i x

/-- An unspent cross-private pair in the eight-triple representative must be
one of the three pairs of the omitted triple `(0,0,0)`. -/
public theorem dense4_pair_covered_iff (i j x y : Fin 3) (hij : i ≠ j) :
    (∃ t ∈ denseRepresentative 4, coord t i = x ∧ coord t j = y) ↔ x ≠ 0 ∨ y ≠ 0 := by
  have h : ∀ i j x y : Fin 3, i ≠ j →
      ((∃ t ∈ denseRepresentative 4, coord t i = x ∧ coord t j = y) ↔ x ≠ 0 ∨ y ≠ 0) := by
    decide +kernel
  exact h i j x y hij

public theorem dense5_pair_covered (i j x y : Fin 3) (hij : i ≠ j) :
    ∃ t ∈ denseRepresentative 5, coord t i = x ∧ coord t j = y := by
  have h : ∀ i j x y : Fin 3, i ≠ j →
      ∃ t ∈ denseRepresentative 5, coord t i = x ∧ coord t j = y := by decide +kernel
  exact h i j x y hij

/-- The double Pasch representative has no transversal of three unspent pairs. -/
public theorem dense2_no_free_triangle : ∀ a : CoreTriple,
    ∃ t ∈ denseRepresentative 2, ¬ CoreCompatible a t := by decide +kernel

/-- The private list size sufficient in a canonical dense representative. -/
@[expose] public def denseListSize (r : Fin 6) (t : CoreTriple) : ℕ :=
  if r = 0 ∨ r = 1 then 3 else if r = 2 then (if t = (0,0,0) then 7 else 3)
  else if r = 3 then (if t = (0,0,0) then 4 else 3) else 4

/-- All six dense private graphs can be coloured once the canonical list-size
bounds required by the exterior reservation argument have been established. -/
public theorem chooseDenseLists {α : Type*} [DecidableEq α] (enc : α ↪ ℤ) (r : Fin 6)
    (L : (denseRepresentative r) → Finset α) (hL : ∀ x, denseListSize r x.val ≤ (L x).card) :
    CoreListColouring (denseRepresentative r) L := by
  fin_cases r
  · exact dense0_choose3 L (fun x => by simpa [denseListSize] using hL x)
  · exact dense1_choose3 L (fun x => by simpa [denseListSize] using hL x)
  · apply dense2_chooseBoosted L
    · intro x
      by_cases h : x.val = (0,0,0)
      · have h' : 7 ≤ (L x).card := by simpa [denseListSize, h] using hL x
        omega
      · simpa [denseListSize, h] using hL x
    · intro x h
      simpa [denseListSize, h] using hL x
  · apply dense3_chooseBoosted enc L
    · intro x
      by_cases h : x.val = (0,0,0)
      · have h' : 4 ≤ (L x).card := by simpa [denseListSize, h] using hL x
        omega
      · simpa [denseListSize, h] using hL x
    · intro x h
      simpa [denseListSize, h] using hL x
  · exact dense4_choose4 L (fun x => by simpa [denseListSize] using hL x)
  · exact dense5_choose4 L (fun x => by simpa [denseListSize] using hL x)

/-- Codes 0,1,2 refer to an exterior row, while 3 means no reservation. -/
public abbrev RowCode := Fin 4

/-- A menu of exterior rows is a three-bit mask. -/
public abbrev RowMenu := Fin 8

@[expose] public def rowAllowed (m : RowMenu) (j : RowCode) : Prop :=
  j = 3 ∨ m.val.testBit j.val = true

private instance (m : RowMenu) (j : RowCode) : Decidable (rowAllowed m j) := by
  unfold rowAllowed
  infer_instance

/-- Valid menus for degree 1 (none), degree 2 (one), or degree 3 (all). -/
@[expose] public def admissibleRowMenu (m : RowMenu) : Prop :=
  m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 7

private instance (m : RowMenu) : Decidable (admissibleRowMenu m) := by
  unfold admissibleRowMenu
  infer_instance

@[expose] public def oneRowMenu (m : RowMenu) : Prop := m = 1 ∨ m = 2 ∨ m = 4

private instance (m : RowMenu) : Decidable (oneRowMenu m) := by
  unfold oneRowMenu
  infer_instance

@[expose] public def rowDegree (m : RowMenu) : ℕ := if m = 0 then 1 else if m = 7 then 3 else 2

@[expose] public def reserveSavings (p : Fin 3 → RowCode) : ℕ :=
  ((Finset.univ : Finset (Fin 3)).filter fun i => p i ≠ 3).card - 1

@[expose] public def permittedReservation (m : Fin 3 → RowMenu) (p : Fin 3 → RowCode) : Prop :=
  (∀ i, rowAllowed (m i) (p i)) ∧ (∀ i j, p i = p j → p i ≠ 3 → i = j)

private instance (m : Fin 3 → RowMenu) (p : Fin 3 → RowCode) : Decidable (permittedReservation m p) := by
  unfold permittedReservation
  infer_instance

-- Each entry packs two base-four row plans indexed by the three menu masks.
private def reserveTable : Array Nat :=
  #[4095, 4047, 4063, 0, 4079, 0, 0, 1999, 4083, 0, 4051, 0, 4067, 0, 0, 979,
   4087, 4039, 0, 0, 4071, 0, 0, 1991, 0, 0, 0, 0, 0, 0, 0, 0,
   4091, 4043, 4059, 0, 0, 0, 0, 1995, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 3571, 3271, 3539, 0, 3555, 0, 0, 467,
   4092, 0, 4060, 0, 4076, 0, 0, 988, 0, 0, 0, 0, 0, 0, 0, 0,
   4084, 0, 0, 0, 4068, 0, 0, 996, 0, 0, 0, 0, 0, 0, 0, 0,
   4088, 0, 4056, 0, 0, 0, 0, 984, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 3316, 0, 3288, 0, 3300, 0, 0, 1252,
   4093, 4045, 0, 0, 4077, 0, 0, 1997, 4081, 0, 0, 0, 4065, 0, 0, 993,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   4089, 4041, 0, 0, 0, 0, 0, 1993, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 3569, 3273, 0, 0, 3553, 0, 0, 481,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   4094, 4046, 4062, 0, 0, 0, 0, 1998, 4082, 0, 4050, 0, 0, 0, 0, 978,
   4086, 4038, 0, 0, 0, 0, 0, 1990, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 3570, 3270, 3538, 0, 0, 0, 0, 466,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   3964, 3853, 3932, 0, 3948, 0, 0, 860, 3889, 0, 3858, 0, 3873, 0, 0, 1825,
   3956, 3846, 0, 0, 3940, 0, 0, 868, 0, 0, 0, 0, 0, 0, 0, 0,
   3960, 3849, 3928, 0, 0, 0, 0, 856, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 3188, 3337, 3160, 0, 3172, 0, 0, 612]

private def reservePlan (m : Fin 3 → RowMenu) (half : Nat) (i : Fin 3) : RowCode :=
  let packed := reserveTable[64 * (m 0).val + 8 * (m 1).val + (m 2).val]!
  ⟨packed / (64 ^ half * 4 ^ i.val) % 4, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem reserveTable_ok : ∀ m : Fin 3 → RowMenu, (∀ i, admissibleRowMenu (m i)) →
    (∀ i j, i ≠ j → oneRowMenu (m i) → m i ≠ m j) →
    permittedReservation m (reservePlan m 0) ∧ permittedReservation m (reservePlan m 1) ∧
      (∀ i, reservePlan m 0 i ≠ 3 → reservePlan m 1 i ≠ 3 → reservePlan m 0 i ≠ reservePlan m 1 i) ∧
      rowDegree (m 0) + rowDegree (m 1) + rowDegree (m 2) ≤
        5 + reserveSavings (reservePlan m 0) + reserveSavings (reservePlan m 1) := by
  decide +kernel

/-- The two-reserve table for the central double Pasch triple. Each reserve
is a partial matching of its three points to rows. Distinct reserved colours
never try to assign the same line, and at most five colours remain after
subtracting the two guaranteed savings. -/
public theorem doublePasch_reserve_plan (m : Fin 3 → RowMenu)
    (h : ∀ i, admissibleRowMenu (m i))
    (hne : ∀ i j, i ≠ j → oneRowMenu (m i) → m i ≠ m j) :
    ∃ p q : Fin 3 → RowCode, permittedReservation m p ∧ permittedReservation m q ∧
      (∀ i, p i ≠ 3 → q i ≠ 3 → p i ≠ q i) ∧
      rowDegree (m 0) + rowDegree (m 1) + rowDegree (m 2) ≤
        5 + reserveSavings p + reserveSavings q := by
  exact ⟨reservePlan m 0, reservePlan m 1, reserveTable_ok m h hne⟩

/-- If each of the three unspent pairs of the omitted triple either has an
exterior row or has code 3, and exactly two pairs cannot be spent in one row,
then two low-degree private points have distinct candidate reservation rows. -/
public theorem eightCore_two_reserve_rows (xy xz yz : RowCode)
    (h : ∀ i : Fin 3, [xy, xz, yz].count i.castSucc ≠ 2) :
    ∃ a b : Fin 3, a ≠ b ∧ a.castSucc ≠ xy ∧ a.castSucc ≠ xz ∧
      b.castSucc ≠ xy ∧ b.castSucc ≠ yz := by
  have hw : ∀ xy xz yz : RowCode, (∀ i : Fin 3, [xy, xz, yz].count i.castSucc ≠ 2) →
      ∃ a b : Fin 3, a ≠ b ∧ a.castSucc ≠ xy ∧ a.castSucc ≠ xz ∧
        b.castSucc ≠ xy ∧ b.castSucc ≠ yz := by decide +kernel
  exact hw xy xz yz h

end EFLF3
