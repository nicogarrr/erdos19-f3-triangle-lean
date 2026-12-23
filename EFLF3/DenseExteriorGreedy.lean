module

public import EFLF3.DenseExteriorCounts
public import EFLF3.DensePrivatePhase
import Mathlib.Tactic

namespace EFLF3

open scoped BigOperators

/-- A line's conflict neighbours, excluding the line itself. -/
@[expose] public def lineNeighbours (F : Finset Line) (L : Line) : Finset Line :=
  F.filter fun M => M ≠ L ∧ (L ∩ M).Nonempty

/-- The standard deletion-order greedy argument, with the deletion property
stated on every residual family instead of as a particular ordering. -/
public theorem colour_by_line_deletion {α : Type*} [DecidableEq α]
    (P : Finset α) (F : Finset Line) (hne : P.Nonempty)
    (hdel : ∀ H : Finset Line, H ⊆ F → H.Nonempty →
      ∃ L ∈ H, (lineNeighbours H L).card < P.card) :
    ∃ f : Line → α, ProperOn F f ∧ ∀ L ∈ F, f L ∈ P := by
  classical
  obtain ⟨a, ha⟩ := hne
  suffices hAll : ∀ H : Finset Line, H ⊆ F → ∃ f : Line → α, ProperOn H f ∧ ∀ L ∈ H, f L ∈ P from
    hAll F (Finset.Subset.refl _)
  intro H
  induction H using Finset.strongInduction with
  | H H ih =>
    intro hHF
    by_cases hH : H.Nonempty
    · obtain ⟨L, hL, hlow⟩ := hdel H hHF hH
      have hs : H.erase L ⊂ H := Finset.erase_ssubset hL
      obtain ⟨f, hf, hp⟩ := ih (H.erase L) hs ((Finset.erase_subset ..).trans hHF)
      have hcnt : ((lineNeighbours H L).image f).card < P.card :=
        lt_of_le_of_lt Finset.card_image_le hlow
      obtain ⟨c, hc, hcn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcnt
      let g : Line → α := fun M => if M = L then c else f M
      have hGood (M : Line) (hM : M ∈ H) (hML : M ≠ L) (hI : (L ∩ M).Nonempty) : c ≠ f M :=
        fun he => hcn (he.symm ▸ Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hM, hML, hI⟩))
      refine ⟨g, ?_, ?_⟩
      · intro M hM N hN hMN hI
        by_cases hML : M = L <;> by_cases hNL : N = L
        · exact (hMN (hML.trans hNL.symm)).elim
        · subst M
          simpa [g, hNL] using hGood N hN hNL hI
        · subst N
          simpa [g, hML] using (hGood M hM hML (by simpa [Finset.inter_comm] using hI)).symm
        · simpa [g, hML, hNL] using hf M (Finset.mem_erase.mpr ⟨hML,hM⟩)
            N (Finset.mem_erase.mpr ⟨hNL,hN⟩) hMN hI
      · intro M hM
        by_cases h : M = L
        · simpa [g,h] using hc
        · simpa [g,h] using hp M (Finset.mem_erase.mpr ⟨h,hM⟩)
    · have he : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH
      exact ⟨fun _ => a, by simp [he, ProperOn], by simp [he]⟩

/-- Degree is bounded by the sum, over the line's points, of the numbers of
other lines through those points. -/
public theorem lineNeighbours_card_le_incidence_sum (F : Finset Line) (L : Line) :
    (lineNeighbours F L).card ≤ ∑ x ∈ L, (F.filter fun M => M ≠ L ∧ x ∈ M).card := by
  classical
  have h : lineNeighbours F L = L.biUnion fun x => F.filter fun M => M ≠ L ∧ x ∈ M := by
    ext M
    simp only [lineNeighbours, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hF,hne,⟨x,hx⟩⟩
      exact ⟨x,(Finset.mem_inter.mp hx).1,hF,hne,(Finset.mem_inter.mp hx).2⟩
    · rintro ⟨x,hx,hF,hne,hxM⟩
      exact ⟨hF,hne,⟨x,Finset.mem_inter.mpr ⟨hx,hxM⟩⟩⟩
  rw [h]
  exact Finset.card_biUnion_le

/-- The number of other lines through a point on a given line is the degree
of that point in the family, minus one. -/
public theorem incidence_others_card (F : Finset Line) (L : Line) (hL : L ∈ F)
    (x : Point) (hx : x ∈ L) :
    (F.filter fun M => M ≠ L ∧ x ∈ M).card = (F.filter fun M => x ∈ M).card - 1 := by
  classical
  have h : (F.filter fun M => M ≠ L ∧ x ∈ M) = (F.filter fun M => x ∈ M).erase L := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [h, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hL,hx⟩)]

namespace Triangle

variable {S : LinearSpace} (tr : Triangle S)

/-- Only three lines meeting the exterior can pass through a given interior
point. The chosen family can be any residual subfamily. -/
public theorem exterior_incidence_le_three (F : Finset Line) (hF : F ⊆ S.lines)
    (he : ∀ L ∈ F, (L ∩ tr.outside).Nonempty) (x : Point) (hx : x ∉ tr.outside) :
    (F.filter fun L => x ∈ L).card ≤ 3 := by
  classical
  exact tr.outside_contact_card_le_three _ x ((Finset.filter_subset ..).trans hF)
    (fun L hL => (Finset.mem_filter.mp hL).2) hx (fun L hL => he L (Finset.mem_filter.mp hL).1)

/-- For one-exterior lines the standard degree bound is the number of other
lines at its row plus twice the number of interior points. -/
public theorem oneExterior_line_degree_le (F : Finset Line) (hF : F ⊆ S.lines)
    (he : ∀ L ∈ F, (L ∩ tr.outside).Nonempty) (L : Line) (hL : L ∈ F)
    (p : Point) (hp : p ∈ L) (hUnique : ∀ x ∈ L, x ≠ p → x ∉ tr.outside) :
    (lineNeighbours F L).card ≤ ((F.filter fun M => p ∈ M).card - 1) + 2 * (L.card - 1) := by
  classical
  let d (x : Point) := (F.filter fun M => M ≠ L ∧ x ∈ M).card
  have hleaf (x : Point) (hx : x ∈ L.erase p) : d x ≤ 2 := by
    obtain ⟨hn, hmem⟩ := Finset.mem_erase.mp hx
    rw [show d x = _ from incidence_others_card F L hL x hmem]
    have := tr.exterior_incidence_le_three F hF he x (hUnique x hmem hn)
    omega
  calc
    _ ≤ ∑ x ∈ L, d x := lineNeighbours_card_le_incidence_sum F L
    _ = d p + ∑ x ∈ L.erase p, d x := by rw [← Finset.sum_erase_add _ _ hp, Nat.add_comm]
    _ ≤ d p + ∑ _ ∈ L.erase p, 2 := Nat.add_le_add_left (Finset.sum_le_sum hleaf) _
    _ = _ := by simp [d, incidence_others_card F L hL p hp, Finset.card_erase_of_mem hp, Nat.mul_comm]

/-- With a saturated interior point incident with at most two residual
exterior lines, one-exterior triples have one fewer conflict. -/
public theorem oneExterior_triple_degree_le_boost (F : Finset Line) (hF : F ⊆ S.lines)
    (he : ∀ L ∈ F, (L ∩ tr.outside).Nonempty) (L : Line) (hL : L ∈ F) (hLc : L.card = 3)
    (p v : Point) (hp : p ∈ L) (hv : v ∈ L) (hn : v ≠ p)
    (hUnique : ∀ x ∈ L, x ≠ p → x ∉ tr.outside)
    (hSat : (F.filter fun M => v ∈ M).card ≤ 2) :
    (lineNeighbours F L).card ≤ ((F.filter fun M => p ∈ M).card - 1) + 3 := by
  classical
  let d (x : Point) := (F.filter fun M => M ≠ L ∧ x ∈ M).card
  have hv' : v ∈ L.erase p := Finset.mem_erase.mpr ⟨hn,hv⟩
  have hleaf (x : Point) (hx : x ∈ (L.erase p).erase v) : d x ≤ 2 := by
    obtain ⟨hn, hmem⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)
    rw [show d x = _ from incidence_others_card F L hL x hmem]
    have := tr.exterior_incidence_le_three F hF he x (hUnique x hmem hn)
    omega
  have hOne : ((L.erase p).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hp, hLc]
  have hdv : d v ≤ 1 := by
    rw [show d v = _ from incidence_others_card F L hL v hv]
    omega
  calc
    _ ≤ ∑ x ∈ L, d x := lineNeighbours_card_le_incidence_sum F L
    _ = (∑ x ∈ (L.erase p).erase v, d x) + d v + d p := by
      rw [Finset.sum_erase_add _ _ hv', Finset.sum_erase_add _ _ hp]
    _ ≤ (∑ _ ∈ (L.erase p).erase v, 2) + 1 + d p := by
      exact Nat.add_le_add_right (Nat.add_le_add (Finset.sum_le_sum hleaf) hdv) _
    _ = _ := by
      simp only [Finset.sum_const_nat (fun _ _ => rfl), hOne, d, incidence_others_card F L hL p hp]
      omega

/-- If all one-exterior lines in a residual family have at most the allowed
conflict degree, any residual consisting only of multi-exterior lines is
also colourable greedily, since there are at most three of them. -/
public theorem colour_exterior_deletion {α : Type*} [DecidableEq α]
    (F : Finset Line) (hF : F ⊆ S.lines) (hTouch : ∀ L ∈ F, (L ∩ tr.outside).Nonempty)
    (P : Finset α) (hP : 3 ≤ P.card)
    (hDel : ∀ H ⊆ F, (∃ L ∈ H, (L ∩ tr.outside).card = 1) →
      ∃ L ∈ H, (lineNeighbours H L).card < P.card) :
    ∃ f : Line → α, ProperOn F f ∧ ∀ L ∈ F, f L ∈ P := by
  classical
  apply colour_by_line_deletion P F (Finset.card_pos.mp (lt_of_lt_of_le (show 0 < 3 by decide) hP))
  intro H hH hn
  by_cases hs : ∃ L ∈ H, (L ∩ tr.outside).card = 1
  · exact hDel H hH hs
  · have hmulti (L) (hL : L ∈ H) : 2 ≤ (L ∩ tr.outside).card := by
      have hh : 0 < (L ∩ tr.outside).card := Finset.card_pos.mpr (hTouch L (hH hL))
      have hne : (L ∩ tr.outside).card ≠ 1 := fun he => hs ⟨L,hL,he⟩
      omega
    have hh := tr.multiOutside_card_le_three H (hH.trans hF) hmulti
    obtain ⟨L,hL⟩ := hn
    have hsub : lineNeighbours H L ⊆ H.erase L := by
      intro M hM
      obtain ⟨hMH, hne, _⟩ := Finset.mem_filter.mp hM
      exact Finset.mem_erase.mpr ⟨hne,hMH⟩
    have hcnt := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hL] at hcnt
    exact ⟨L,hL,by omega⟩

end Triangle
end EFLF3
