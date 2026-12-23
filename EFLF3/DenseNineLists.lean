module

public import EFLF3.DenseNineReservations
import Mathlib.Tactic

namespace EFLF3

open scoped BigOperators

/-- Two triples use the same pair iff their labels agree at two coordinates. -/
public theorem not_compatible_iff_coordPair (a b : CoreTriple) :
    ¬ CoreCompatible a b ↔ ∃ i j : Fin 3, i ≠ j ∧ coord a i = coord b i ∧ coord a j = coord b j := by
  have h : ∀ a b : CoreTriple, ¬ CoreCompatible a b ↔
      ∃ i j : Fin 3, i ≠ j ∧ coord a i = coord b i ∧ coord a j = coord b j := by decide +kernel
  exact h a b

private def symPermAt (p : CoreAction) (i : Fin 3) : Fin 6 :=
  if i = 0 then p.2.1 else if i = 1 then p.2.2.1 else p.2.2.2

private theorem coord_actCore (p : CoreAction) (a : CoreTriple) (i : Fin 3) :
    coord (actCore p a) i = perm3 (symPermAt p i) (coord a (perm3 p.1 i)) := by
  fin_cases i <;> rfl

public theorem actCore_preserves_shared_pair (p : CoreAction) (a b : CoreTriple)
    (h : ¬ CoreCompatible a b) : ¬ CoreCompatible (actCore p a) (actCore p b) := by
  obtain ⟨i,j,hij,hi,hj⟩ := (not_compatible_iff_coordPair a b).mp h
  have hsurj : ∀ (p : Fin 6) (i : Fin 3), ∃ j, perm3 p j = i := by decide +kernel
  obtain ⟨i',hi'⟩ := hsurj p.1 i
  obtain ⟨j',hj'⟩ := hsurj p.1 j
  apply (not_compatible_iff_coordPair _ _).mpr
  refine ⟨i',j',fun h => hij (hi'.symm.trans (h ▸ hj')),?_,?_⟩
  · rw [coord_actCore, coord_actCore, hi', hi]
  · rw [coord_actCore, coord_actCore, hj', hj]

namespace Triangle

variable {S : LinearSpace} (tr : Triangle S)

set_option maxHeartbeats 2000000 in
/-- Strengthened private lists after the exterior colouring of the full core.
The hypothesis about the already coloured family precisely records the three
reserve prescriptions; other exterior colours are unconstrained here. -/
public theorem nine_private_list_bound {α : Type*} [DecidableEq α]
    (hT : tr.T = 9) (p : CoreAction) (P : Finset α) (hP : 12 ≤ P.card)
    (D : Finset Line) (hD : D ⊆ S.lines) (hExterior : ∀ L ∈ D, (L ∩ tr.outside).Nonempty)
    (pre : Line → α) (reserveColour : Fin 3 → α)
    (hRes : ∀ r i, tr.allRowsSeparate (tr.privatePoint i (reserveLabel p r i)) →
      tr.nineReserveLine p r i ∈ D ∧ pre (tr.nineReserveLine p r i) = reserveColour r)
    (t : CoreTriple) (ht : t ∈ modularCore) :
    4 ≤ (remainingColours P D pre (tr.coreLine (actCore p t))).card := by
  classical
  let q := actCore p t
  let L := tr.coreLine q
  let U := D.filter fun M => (L ∩ M).Nonempty
  let through (x : Point) := D.filter fun M => x ∈ M
  have hU : U = L.biUnion through := by
    ext M
    simp only [U, through, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hD,⟨x,hx⟩⟩
      exact ⟨x,(Finset.mem_inter.mp hx).1,hD,(Finset.mem_inter.mp hx).2⟩
    · rintro ⟨x,hx,hD,hxM⟩
      exact ⟨hD,⟨x,Finset.mem_inter.mpr ⟨hx,hxM⟩⟩⟩
  have hxOut (x : Point) (hx : x ∈ L) : x ∉ tr.outside := by
    obtain ⟨i,rfl⟩ := tr.mem_coreLine.mp hx
    exact Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i)
      (tr.privatePart_subset_anchorAt i (tr.privatePoint_mem i _))
  have h3 (x : Point) (hx : x ∈ L) : (through x).card ≤ 3 :=
    tr.exterior_incidence_le_three D hD hExterior x (hxOut x hx)
  have hL3 : L.card = 3 := tr.card_coreLine q
  have hU9 : U.card ≤ 9 := by
    rw [hU]
    refine (Finset.card_biUnion_le.trans (Finset.sum_le_sum h3)).trans ?_
    simp [hL3]
  have hblocked : (U.image pre).card ≤ 8 := by
    by_cases hs : ∀ i : Fin 3, tr.allRowsSeparate (tr.privatePoint i (coord q i))
    · obtain ⟨r,hr,_⟩ := reserveTransversal_pair_cover t ht
      have hr' := actCore_preserves_shared_pair p t (reserveTransversal r) hr
      obtain ⟨i,j,hij,hi,hj⟩ := (not_compatible_iff_coordPair _ _).mp hr'
      have hiEq : coord q i = reserveLabel p r i := hi
      have hjEq : coord q j = reserveLabel p r j := hj
      obtain ⟨hri,hci⟩ := hRes r i (hiEq ▸ hs i)
      obtain ⟨hrj,hcj⟩ := hRes r j (hjEq ▸ hs j)
      have hIn (i : Fin 3) (hh : coord q i = reserveLabel p r i) (hd : tr.nineReserveLine p r i ∈ D) :
          tr.nineReserveLine p r i ∈ U := by
        apply Finset.mem_filter.mpr
        refine ⟨hd, ⟨tr.privatePoint i (coord q i), Finset.mem_inter.mpr ⟨tr.point_mem_coreLine q i, ?_⟩⟩⟩
        have hx := hxOut (tr.privatePoint i (coord q i)) (tr.point_mem_coreLine q i)
        have hq := (tr.rowLine_spec hx i).2.1
        rw [hh] at hq
        exact hh.symm ▸ hq
      have hu := hIn i hiEq hri
      have hv := hIn j hjEq hrj
      have hne : tr.nineReserveLine p r i ≠ tr.nineReserveLine p r j :=
        fun he => by
          have hh : (r,i) = (r,j) := tr.nineReserve_injective hT p he
          exact hij (congrArg Prod.snd hh)
      have heq : pre (tr.nineReserveLine p r i) = pre (tr.nineReserveLine p r j) := hci.trans hcj.symm
      have hlt : (U.image pre).card < U.card := by
        apply lt_of_le_of_ne Finset.card_image_le
        intro he
        exact hne ((Finset.card_image_iff.mp he) hu hv heq)
      omega
    · push Not at hs
      obtain ⟨i, hi⟩ := hs
      let x := tr.privatePoint i (coord q i)
      have hx : x ∈ L := tr.point_mem_coreLine q i
      have h2 : (through x).card ≤ 2 := tr.exterior_through_not_separate_le_two (hxOut x hx) hi _
        ((Finset.filter_subset ..).trans hD) (fun M hm => (Finset.mem_filter.mp hm).2)
        (fun M hm => hExterior M (Finset.mem_filter.mp hm).1)
      have hSum : (∑ y ∈ L, (through y).card) ≤ 8 := by
        rw [← Finset.sum_erase_add _ _ hx]
        calc
          _ ≤ (∑ _ ∈ L.erase x, 3) + 2 := Nat.add_le_add
            (Finset.sum_le_sum (fun y hy => h3 y (Finset.mem_of_mem_erase hy))) h2
          _ = 8 := by simp [Finset.card_erase_of_mem hx, hL3]
      exact Finset.card_image_le.trans ((congrArg Finset.card hU).le.trans (Finset.card_biUnion_le.trans hSum))
  have hk : ((U.image pre) ∩ P).card ≤ 8 := (Finset.card_le_card Finset.inter_subset_left).trans hblocked
  change 4 ≤ (P \ U.image pre).card
  rw [Finset.card_sdiff]
  omega

end Triangle
end EFLF3
