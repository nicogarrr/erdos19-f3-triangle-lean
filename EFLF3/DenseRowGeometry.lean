module

public import EFLF3.DenseNineIntegration
import Mathlib.Tactic

namespace EFLF3.Triangle

open scoped BigOperators

variable {S : LinearSpace} (tr : Triangle S)

@[expose] public def interior : Finset Point := Finset.univ \ tr.outside

@[simp] public theorem mem_interior {x : Point} : x ∈ tr.interior ↔ x ∉ tr.outside := by
  simp [interior]

@[simp] public theorem card_interior : tr.interior.card = 12 := by
  rw [interior, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, tr.card_outside]

@[simp] public theorem inter_interior (L : Line) : L ∩ tr.interior = L \ tr.outside := by
  ext x
  simp

/-- Lines joining the exterior to the interior, either long or genuine pairs. -/
@[expose] public def exteriorCoreFamily : Finset Line :=
  S.lines.filter fun L => (L ∩ tr.outside).Nonempty ∧ (L ∩ tr.interior).Nonempty

public theorem mem_exteriorCoreFamily {L : Line} : L ∈ tr.exteriorCoreFamily ↔
    L ∈ S.lines ∧ (L ∩ tr.outside).Nonempty ∧ (L ∩ tr.interior).Nonempty := by
  simp [exteriorCoreFamily]

public theorem exteriorCoreLong_iff {L : Line} : L ∈ tr.exteriorCoreLong ↔
    L ∈ tr.exteriorCoreFamily ∧ 3 ≤ L.card := by
  constructor
  · intro h
    obtain ⟨hE,hI⟩ := Finset.mem_filter.mp h
    obtain ⟨hS,hc,ho⟩ := tr.mem_exteriorLongLines.mp hE
    exact ⟨tr.mem_exteriorCoreFamily.mpr ⟨hS,ho,tr.inter_interior L ▸ hI⟩, by omega⟩
  · rintro ⟨h,h3⟩
    obtain ⟨hS,hE,hI⟩ := tr.mem_exteriorCoreFamily.mp h
    have hne (i : Fin 3) : L ≠ tr.anchorAt i := by
      intro he
      obtain ⟨x,hx⟩ := hE
      exact Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i)
        (he ▸ (Finset.mem_inter.mp hx).1) (Finset.mem_inter.mp hx).2
    have hc := tr.other_line_card_le_four hS (hne 0) (hne 1) (hne 2)
    exact Finset.mem_filter.mpr ⟨tr.mem_exteriorLongLines.mpr ⟨hS,by omega,hE⟩,
      tr.inter_interior L ▸ hI⟩

/-- The already-coloured lines through a particular exterior center. -/
@[expose] public def rowCentres (D : Finset Line) (p : Point) : Finset Line :=
  D.filter fun L => p ∈ L

/-- The interior leaves reached by the lines already coloured at a row. -/
@[expose] public def rowSpanned (tr : Triangle S) (D : Finset Line) (p : Point) : Finset Point :=
  (rowCentres D p).biUnion fun L => L ∩ tr.interior

private theorem spanned_sub_interior (D : Finset Line) (p : Point) :
    tr.rowSpanned D p ⊆ tr.interior := by
  apply Finset.biUnion_subset.mpr
  exact fun _ _ => Finset.inter_subset_right

@[expose] public def rowFresh (D : Finset Line) (p : Point) : Finset Point :=
  tr.interior \ tr.rowSpanned D p

public theorem card_rowFresh (D : Finset Line) (p : Point) :
    (tr.rowFresh D p).card = 12 - (tr.rowSpanned D p).card := by
  rw [rowFresh, Finset.card_sdiff_of_subset (tr.spanned_sub_interior D p), tr.card_interior]

public theorem rowSpanned_card_sum (D : Finset Line) (hD : D ⊆ S.lines) (p : Point)
    (hp : p ∈ tr.outside) :
    (tr.rowSpanned D p).card = ∑ L ∈ rowCentres D p, (L ∩ tr.interior).card := by
  exact S.contact_card_eq_sum _ p tr.interior ((Finset.filter_subset ..).trans hD)
    (fun L hL => (Finset.mem_filter.mp hL).2) (fun hin => tr.mem_interior.mp hin hp)

/-- A true count of row contacts. If the gap between points and already
coloured lines is at most one, at most three longs plus the fixed pairs
can be present in that row. -/
public theorem dense_row_counts (D : Finset Line) (hD : D ⊆ tr.exteriorCoreFamily)
    (p : Point) (hp : p ∈ tr.outside) (k : ℕ)
    (hPairs : ((rowCentres D p).filter fun L => L.card = 2).card ≤ k) :
    (rowCentres D p).card ≤ (tr.rowSpanned D p).card ∧ (tr.rowSpanned D p).card ≤ 12 ∧
      ((tr.rowSpanned D p).card - (rowCentres D p).card ≤ 1 →
        (rowCentres D p).card ≤ 3+k) := by
  classical
  let C := rowCentres D p
  let K := (tr.rowSpanned D p).card
  let w (L : Line) := (L ∩ tr.interior).card
  have hC (L) (hL : L ∈ C) := tr.mem_exteriorCoreFamily.mp (hD (Finset.mem_filter.mp hL).1)
  have hSi : D ⊆ S.lines := fun _ h => (tr.mem_exteriorCoreFamily.mp (hD h)).1
  have hK : K = ∑ L ∈ C, w L := tr.rowSpanned_card_sum D hSi p hp
  have h1 (L) (hL : L ∈ C) : 1 ≤ w L := Finset.card_pos.mpr (hC L hL).2.2
  have hgK : C.card ≤ K := by
    rw [hK, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum h1
  have hK12 : K ≤ 12 := by
    simpa only [tr.card_interior] using Finset.card_le_card (tr.spanned_sub_interior D p)
  refine ⟨hgK,hK12,?_⟩
  intro hGap
  change K - C.card ≤ 1 at hGap
  change C.card ≤ 3+k
  let B := C.filter fun L => 2 ≤ w L
  let A := C.filter fun L => 3 ≤ L.card ∧ w L = 1
  let Q := C.filter fun L => L.card = 2
  have hSmall (L) (hL : L ∈ C) : w L = 1 + (w L - 1) := by have := h1 L hL; omega
  have hSum : K = C.card + ∑ L ∈ C, (w L-1) := by
    calc
      K = ∑ L ∈ C, w L := hK
      _ = ∑ L ∈ C, (1 + (w L - 1)) := Finset.sum_congr rfl hSmall
      _ = _ := by simp [Finset.sum_add_distrib]
  have hB : B.card ≤ 1 := by
    have hLE : B.card ≤ ∑ L ∈ B, (w L - 1) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun L hL => by have := (Finset.mem_filter.mp hL).2; omega
    have hBD := Finset.sum_le_sum_of_subset (Finset.filter_subset (s := C) (fun L => 2 ≤ w L))
      (f := fun L => w L - 1)
    change (∑ L ∈ B, (w L - 1)) ≤ ∑ L ∈ C, (w L - 1) at hBD
    omega
  have hA : A.card ≤ 2 := by
    apply tr.multiOutside_at_row_le_two A p
    · exact fun L hL => (hC L (Finset.mem_filter.mp hL).1).1
    · exact fun L hL => (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2
    · exact hp
    · intro L hL
      obtain ⟨_,hc,hw⟩ := Finset.mem_filter.mp hL
      have hpart := Finset.card_sdiff_add_card_inter L tr.outside
      rw [← tr.inter_interior] at hpart
      change w L + (L ∩ tr.outside).card = L.card at hpart
      omega
  have hSub : C ⊆ B ∪ A ∪ Q := by
    intro L hL
    by_cases h2 : 2 ≤ w L
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hL,h2⟩))))
    by_cases h3 : 3 ≤ L.card
    · have hw := h1 L hL
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hL,h3,by omega⟩))))
    · have hlen := S.line_card_min (hC L hL).1
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hL,by omega⟩))
  have hTot := (Finset.card_le_card hSub).trans (Finset.card_union_le (B ∪ A) Q)
  have hBA := Finset.card_union_le B A
  change Q.card ≤ k at hPairs
  omega

end EFLF3.Triangle
