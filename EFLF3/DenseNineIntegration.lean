module

public import EFLF3.DenseNineInitial
import Mathlib.Tactic

namespace EFLF3.Triangle

variable {S : LinearSpace} (tr : Triangle S)

/-- The dense classification selects the full modular representative when `T=9`. -/
public theorem nine_normal_form (hT : tr.T = 9) :
    ∃ p : CoreAction, tr.privateCore = (denseRepresentative 5).image (actCore p) := by
  obtain ⟨r,p,hr⟩ := tr.classify_privateCore (by omega)
  have hc : (denseRepresentative r).card = 9 := by
    have hh := congrArg Finset.card hr
    rw [tr.card_privateCore, hT, Finset.card_image_of_injective _ (actCore_injective p)] at hh
    exact hh.symm
  have onlyFull : ∀ r : Fin 6, (denseRepresentative r).card = 9 → r = 5 := by decide +kernel
  obtain rfl := onlyFull r hc
  exact ⟨p,hr⟩

/-- In the nine-core case every line with just one exterior point has at
most three points. In the dense Hall step this removes the exceptional colour. -/
public theorem nine_no_single_quad (hT : tr.T = 9) {L : Line} (hL : L ∈ S.lines)
    (hOne : (L ∩ tr.outside).card = 1) : L.card ≤ 3 := by
  by_cases hlen : 3 ≤ L.card
  · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (L ∩ tr.outside).card by omega)
    obtain ⟨hxL,hxE⟩ := Finset.mem_inter.mp hx
    have hUnique : ∀ y ∈ L, y ≠ x → y ∉ tr.outside := by
      intro y hy hyx hyE
      exact hyx (Finset.card_le_one.mp (by omega) y (Finset.mem_inter.mpr ⟨hy,hyE⟩) x hx)
    obtain ⟨s,hs⟩ := tr.nine_oneExterior_has_secant hT hL hlen hxL hxE hUnique
    exact tr.oneExterior_card_le_three_of_secant hL hxL hxE hUnique
      (Finset.mem_inter.mp hs).1 (Finset.mem_inter.mp hs).2
  · omega

/-- A complete exterior colouring that respects the three nine-core reserves
always extends over the actual private triples. This drops the abstract
available-list hypothesis from `extend_dense_private_colour` in this case. -/
public theorem nine_extend_exterior_over_private {α : Type*} [DecidableEq α]
    (enc : α ↪ ℤ) (hT : tr.T = 9) (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 5).image (actCore p))
    (P : Finset α) (hP : 12 ≤ P.card) (D : Finset Line) (hD : D ⊆ S.lines)
    (hExterior : ∀ L ∈ D, (L ∩ tr.outside).Nonempty)
    (pre : Line → α) (hProper : ProperOn D pre) (reserveColour : Fin 3 → α)
    (hRes : ∀ r i, tr.allRowsSeparate (tr.privatePoint i (reserveLabel p r i)) →
      tr.nineReserveLine p r i ∈ D ∧ pre (tr.nineReserveLine p r i) = reserveColour r) :
    ∃ f : Line → α, ProperOn (D ∪ tr.privateTriples) f ∧
      (∀ L ∈ D, f L = pre L) ∧ (∀ L ∈ tr.privateTriples, f L ∈ P) := by
  have hDis : Disjoint D tr.privateTriples := by
    rw [Finset.disjoint_left]
    intro L hDL hPL
    obtain ⟨a,rfl⟩ := tr.exists_coreLine L hPL
    obtain ⟨x,hx⟩ := hExterior _ hDL
    obtain ⟨i,rfl⟩ := tr.mem_coreLine.mp (Finset.mem_inter.mp hx).1
    exact Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i)
      (tr.privatePart_subset_anchorAt i (tr.privatePoint_mem i _)) (Finset.mem_inter.mp hx).2
  apply tr.extend_dense_private_colour enc 5 p hNorm P D pre hProper hDis
  intro a
  rw [tr.denseGeometricEquiv_apply_val]
  have hm : a.val ∈ modularCore := a.property
  exact tr.nine_private_list_bound hT p P hP D hD hExterior pre reserveColour hRes a.val hm

end EFLF3.Triangle
