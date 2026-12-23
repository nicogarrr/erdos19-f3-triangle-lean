module

public import EFLF3.DenseNineIntegration
public import EFLF3.DenseRowIteration
import Mathlib.Tactic

namespace EFLF3.Triangle

variable {S : LinearSpace} (tr : Triangle S)

public theorem nine_threeInteriorLines_empty (hT : tr.T = 9) : tr.threeInteriorLines = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro L hL
  obtain ⟨hFam,h3⟩ := Finset.mem_filter.mp hL
  obtain ⟨hS,hE,_⟩ := tr.mem_exteriorCoreFamily.mp hFam
  obtain ⟨x,hx⟩ := hE
  have hne (i : Fin 3) : L ≠ tr.anchorAt i := by
    intro he
    exact Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i)
      (he ▸ (Finset.mem_inter.mp hx).1) (Finset.mem_inter.mp hx).2
  have h4 := tr.other_line_card_le_four hS (hne 0) (hne 1) (hne 2)
  have hsplit := Finset.card_sdiff_add_card_inter L tr.outside
  have hpos := Finset.card_pos.mpr (show (L ∩ tr.outside).Nonempty from ⟨x,hx⟩)
  have h3' : 3 ≤ (L \ tr.outside).card := tr.inter_interior L ▸ h3
  have hOne : (L ∩ tr.outside).card = 1 := by omega
  have hn := tr.nine_no_single_quad hT hS hOne
  omega

private theorem nineReserve_sub_exteriorCore (p : CoreAction) :
    tr.nineReserveFamily p ⊆ tr.exteriorCoreFamily := by
  intro L hL
  obtain ⟨⟨r,i⟩,_,rfl⟩ := Finset.mem_image.mp hL
  obtain ⟨hs,hx,hi⟩ := tr.nineReserve_spec p r i
  have hxi : tr.privatePoint i (reserveLabel p r i) ∈ tr.interior := tr.mem_interior.mpr
    (Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i)
      (tr.privatePart_subset_anchorAt i (tr.privatePoint_mem i _)))
  exact tr.mem_exteriorCoreFamily.mpr ⟨hs,⟨_,Finset.mem_inter.mpr ⟨hi,tr.exteriorPoint_mem i⟩⟩,
    ⟨_,Finset.mem_inter.mpr ⟨hx,hxi⟩⟩⟩

/-- All core-touching exterior lines can be coloured with twelve colours,
while keeping the prescriptions required by the nine-core private phase. -/
public theorem nine_colour_exterior {α : Type*} [DecidableEq α]
    (hT : tr.T = 9) (p : CoreAction) (P : Finset α) (hP : P.card = 12)
    (reserveColour : Fin 3 ↪ α) (hResP : ∀ r, reserveColour r ∈ P) :
    ∃ f : Line → α, ProperOn tr.exteriorCoreFamily f ∧
      (∀ L ∈ tr.exteriorCoreFamily, f L ∈ P) ∧
      ∀ r i, tr.allRowsSeparate (tr.privatePoint i (reserveLabel p r i)) →
        tr.nineReserveLine p r i ∈ tr.exteriorCoreFamily ∧
          f (tr.nineReserveLine p r i) = reserveColour r := by
  classical
  let D := tr.nineReserveFamily p ∪ tr.exteriorCoreLong
  have hLong : tr.exteriorCoreLong ⊆ D := Finset.subset_union_right
  have hD : D ⊆ tr.exteriorCoreFamily := Finset.union_subset (tr.nineReserve_sub_exteriorCore p)
    (fun L hL => (tr.exteriorCoreLong_iff.mp hL).1)
  have hPair i : ((rowCentres D (tr.exteriorPoint i)).filter fun L => L.card = 2).card ≤ 3 := by
    apply le_trans (Finset.card_le_card (t := (tr.nineReserveFamily p).filter fun L => tr.exteriorPoint i ∈ L) ?_)
      (tr.nineReserve_row_bound p i)
    intro L hL
    obtain ⟨hRow,h2⟩ := Finset.mem_filter.mp hL
    obtain ⟨hDL,hi⟩ := Finset.mem_filter.mp hRow
    apply Finset.mem_filter.mpr
    refine ⟨?_, hi⟩
    rcases Finset.mem_union.mp hDL with hR | hLongL
    · exact hR
    · have h3 := (tr.exteriorCoreLong_iff.mp hLongL).2
      omega
  have hBig : tr.threeInteriorLines.card ≤ 1 := by rw [tr.nine_threeInteriorLines_empty hT]; simp
  obtain ⟨pre,hPre,hInP,hFixed⟩ := tr.nine_initial_exterior_colour hT p P hP reserveColour hResP
  obtain ⟨f,hf,hfP,hKeep⟩ := tr.complete_dense_exterior P hP D hD hLong pre hPre hInP hPair hBig
  refine ⟨f,hf,hfP,?_⟩
  intro r i hEligible
  have hR : tr.nineReserveLine p r i ∈ tr.nineReserveFamily p :=
    Finset.mem_image.mpr ⟨(r,i),(tr.mem_nineReserveTags p (r,i)).mpr hEligible,rfl⟩
  have hRD : tr.nineReserveLine p r i ∈ D := Finset.mem_union_left _ hR
  exact ⟨hD hRD,(hKeep _ hRD).trans (hFixed r i hEligible)⟩

/-- The full nine-core exterior and private-triple phases, on the same palette. -/
public theorem nine_colour_exterior_and_private {α : Type*} [DecidableEq α] (enc : α ↪ ℤ)
    (hT : tr.T = 9) (P : Finset α) (hP : P.card = 12)
    (reserveColour : Fin 3 ↪ α) (hResP : ∀ r, reserveColour r ∈ P) :
    ∃ f : Line → α, ProperOn (tr.exteriorCoreFamily ∪ tr.privateTriples) f ∧
      ∀ L ∈ tr.exteriorCoreFamily ∪ tr.privateTriples, f L ∈ P := by
  obtain ⟨p,hNorm⟩ := tr.nine_normal_form hT
  obtain ⟨pre,hPre,hInP,hRes⟩ := tr.nine_colour_exterior hT p P hP reserveColour hResP
  obtain ⟨f,hf,hKeep,hfP⟩ := tr.nine_extend_exterior_over_private enc hT p hNorm P hP.ge
    tr.exteriorCoreFamily (fun _ hL => (tr.mem_exteriorCoreFamily.mp hL).1)
    (fun _ hL => (tr.mem_exteriorCoreFamily.mp hL).2.1) pre hPre reserveColour hRes
  refine ⟨f,hf,?_⟩
  intro L hL
  rcases Finset.mem_union.mp hL with hE | hPL
  · rw [hKeep L hE]; exact hInP L hE
  · exact hfP L hPL

end EFLF3.Triangle
