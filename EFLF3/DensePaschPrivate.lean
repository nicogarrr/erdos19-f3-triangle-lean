module

public import EFLF3.DensePaschReserves
import Mathlib.Tactic

namespace EFLF3.Triangle

open scoped BigOperators
variable {S : LinearSpace} (tr : Triangle S)

private theorem corePointOut (i a : Fin 3) : tr.privatePoint i a ∉ tr.outside :=
  Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i)
    (tr.privatePart_subset_anchorAt i (tr.privatePoint_mem i a))

public theorem coreLine_blockers_eq (D : Finset Line) (a : CoreTriple) :
    (D.filter fun M => (tr.coreLine a ∩ M).Nonempty) =
      Finset.univ.biUnion (fun i => D.filter fun M => tr.privatePoint i (coord a i) ∈ M) := by
  ext M
  constructor
  · intro hM
    obtain ⟨hMD,⟨x,hx⟩⟩ := Finset.mem_filter.mp hM
    obtain ⟨hxC,hxM⟩ := Finset.mem_inter.mp hx
    obtain ⟨i,rfl⟩ := tr.mem_coreLine.mp hxC
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hMD,hxM⟩⟩
  · intro hM
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hM
    obtain ⟨hMD,hiM⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hMD,⟨_, Finset.mem_inter.mpr ⟨tr.point_mem_coreLine a i,hiM⟩⟩⟩

/-- Unreserved private triples always retain at least three of the twelve colours. -/
public theorem exterior_private_list_three {α : Type*} [DecidableEq α]
    (P : Finset α) (hP : 12 ≤ P.card) (D : Finset Line) (hD : D ⊆ tr.exteriorCoreFamily)
    (pre : Line → α) (a : CoreTriple) : 3 ≤ (remainingColours P D pre (tr.coreLine a)).card := by
  have hN : (D.filter fun M => (tr.coreLine a ∩ M).Nonempty).card ≤ 9 := by
    rw [tr.coreLine_blockers_eq D a]
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => ?_).trans (show (∑ _ : Fin 3, 3) ≤ 9 by simp))
    exact tr.exterior_incidence_le_three D (fun _ hL => (tr.mem_exteriorCoreFamily.mp (hD hL)).1)
      (fun _ hL => (tr.mem_exteriorCoreFamily.mp (hD hL)).2.1) _ (tr.corePointOut i _)
  rw [remainingColours,Finset.card_sdiff]
  have h : (((D.filter fun M => (tr.coreLine a ∩ M).Nonempty).image pre) ∩ P).card ≤ 9 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_image_le.trans hN)
  omega

/-- The reserved repetitions leave at least seven colours for the centre. -/
public theorem pasch_central_private_list_seven {α : Type*} [DecidableEq α]
    (P : Finset α) (hP : 12 ≤ P.card) (p : CoreAction) (pre : Line → α) (reserved : Fin 2 ↪ α)
    (sel alt : Fin 3 → RowCode)
    (hSave : rowDegree (tr.paschMenu p 0) + rowDegree (tr.paschMenu p 1) + rowDegree (tr.paschMenu p 2) ≤
        5 + ((tr.paschFixed p sel).card - 1) + ((tr.paschFixed p alt).card - 1))
    (hSel : ∀ L ∈ tr.paschFixed p sel, pre L = reserved 0)
    (hAlt : ∀ L ∈ tr.paschFixed p alt, pre L = reserved 1) :
    7 ≤ (remainingColours P tr.exteriorCoreFamily pre (tr.coreLine (actCore p (0,0,0)))).card := by
  classical
  let D := tr.exteriorCoreFamily
  let Q := tr.coreLine (actCore p (0,0,0))
  let U := D.filter fun M => (Q ∩ M).Nonempty
  have hCard (i : Fin 3) :
      (D.filter fun M => tr.paschCentral p i ∈ M).card ≤ rowDegree (tr.paschMenu p i) := by
    rw [tr.paschMenu_card]
    apply Finset.card_le_card
    intro L hL
    obtain ⟨hLD,hLx⟩ := Finset.mem_filter.mp hL
    obtain ⟨hS,hE,_⟩ := tr.mem_exteriorCoreFamily.mp hLD
    obtain ⟨a,ha⟩ := tr.rowLine_cover (tr.corePointOut i _) hS hLx hE
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ha⟩
  have hU : U.card ≤ (∑ i : Fin 3, rowDegree (tr.paschMenu p i)) := by
    change (D.filter fun M => (tr.coreLine (actCore p (0,0,0)) ∩ M).Nonempty).card ≤ _
    rw [tr.coreLine_blockers_eq]
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => hCard i)
  rw [Fin.sum_univ_three] at hU
  have hFix (s : Fin 3 → RowCode) : tr.paschFixed p s ⊆ U := by
    intro L hL
    obtain ⟨⟨i,a⟩,hI,rfl⟩ := Finset.mem_image.mp hL
    have hx := tr.rowLine_spec (tr.corePointOut i (coord (actCore p (0,0,0)) i)) a
    have hxP : tr.paschCentral p i ∈ Q := tr.point_mem_coreLine _ _
    exact Finset.mem_filter.mpr ⟨tr.paschFixed_sub p s (Finset.mem_image.mpr ⟨(i,a),hI,rfl⟩),
      ⟨_,Finset.mem_inter.mpr ⟨hxP,hx.2.1⟩⟩⟩
  have hFibre (s : Fin 3 → RowCode) (r : Fin 2) (hS : ∀ L ∈ tr.paschFixed p s, pre L = reserved r) :
      (tr.paschFixed p s).card ≤ (U.filter fun L => pre L = reserved r).card :=
    Finset.card_le_card (fun L hL => Finset.mem_filter.mpr ⟨hFix s hL,hS L hL⟩)
  have hc₀ := hFibre sel 0 hSel
  have hc₁ := hFibre alt 1 hAlt
  have hUsed := used_colours_plus_savings_le U pre (Finset.univ.map reserved)
  rw [Finset.sum_map,Fin.sum_univ_two] at hUsed
  have hBlock : (U.image pre).card ≤ 5 := by omega
  change 7 ≤ (P \ U.image pre).card
  rw [Finset.card_sdiff]
  have h : ((U.image pre) ∩ P).card ≤ 5 := (Finset.card_le_card Finset.inter_subset_left).trans hBlock
  omega

/-- Complete the double-Pasch exterior and the private triples. -/
public theorem pasch_colour_exterior_and_private {α : Type*} [DecidableEq α] (enc : α ↪ ℤ)
    (p : CoreAction) (hNorm : tr.privateCore = (denseRepresentative 2).image (actCore p))
    (P : Finset α) (hP : P.card = 12) (reserved : Fin 2 ↪ α) (hRP : ∀ i, reserved i ∈ P) :
    ∃ f : Line → α, ProperOn (tr.exteriorCoreFamily ∪ tr.privateTriples) f ∧
      ∀ L ∈ tr.exteriorCoreFamily ∪ tr.privateTriples, f L ∈ P := by
  obtain ⟨sel,alt,pre,hPre,hPreP,hSave,hSel,hAlt⟩ := tr.pasch_colour_exterior p hNorm P hP reserved hRP
  have hDis : Disjoint tr.exteriorCoreFamily tr.privateTriples := by
    rw [Finset.disjoint_left]
    intro L hDL hPL
    obtain ⟨a,rfl⟩ := tr.exists_coreLine L hPL
    obtain ⟨x,hx⟩ := (tr.mem_exteriorCoreFamily.mp hDL).2.1
    obtain ⟨i,rfl⟩ := tr.mem_coreLine.mp (Finset.mem_inter.mp hx).1
    exact tr.corePointOut i _ (Finset.mem_inter.mp hx).2
  obtain ⟨f,hf,hKeep,hfP⟩ := tr.extend_dense_private_colour enc 2 p hNorm P tr.exteriorCoreFamily pre hPre hDis
    (fun a => by
      rw [tr.denseGeometricEquiv_apply_val]
      by_cases ha : a.val = (0,0,0)
      · rw [ha]
        simpa [denseListSize] using tr.pasch_central_private_list_seven P hP.ge p pre reserved sel alt hSave hSel hAlt
      · simpa [denseListSize,ha] using tr.exterior_private_list_three P hP.ge tr.exteriorCoreFamily
          (Finset.Subset.refl _) pre (actCore p a.val))
  refine ⟨f,hf,?_⟩
  intro L hL
  rcases Finset.mem_union.mp hL with hE | hPL
  · rw [hKeep L hE]; exact hPreP L hE
  · exact hfP L hPL

end EFLF3.Triangle
