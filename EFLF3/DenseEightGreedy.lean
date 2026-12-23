module

public import EFLF3.DenseEightGeometry
import Mathlib.Tactic

namespace EFLF3.Triangle

open scoped BigOperators
variable {S : LinearSpace} (tr : Triangle S)

private theorem secant_anchors :
    (tr.ab ∈ tr.A ∧ tr.ab ∈ tr.B) ∧ (tr.bc ∈ tr.B ∧ tr.bc ∈ tr.C) ∧
      (tr.ca ∈ tr.C ∧ tr.ca ∈ tr.A) := by
  constructor
  · apply Finset.mem_inter.mp; rw [tr.AB_inter]; simp
  constructor
  · apply Finset.mem_inter.mp; rw [tr.BC_inter]; simp
  · apply Finset.mem_inter.mp; rw [tr.CA_inter]; simp

private theorem secants_on_ext_unique {L : Line} (hL : L ∈ S.lines) {e : Point}
    (heL : e ∈ L) (he : e ∈ tr.outside) : (L ∩ tr.secants).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxL,hxs⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyL,hys⟩ := Finset.mem_inter.mp hy
  have hAnchor (i) (ha : x ∈ tr.anchorAt i) (hb : y ∈ tr.anchorAt i) : x = y := by
    by_contra hn
    have hEq := S.pair_unique hn hL (tr.anchorAt_mem i) hxL hyL ha hb
    exact Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i) (hEq ▸ heL) he
  obtain ⟨hab,hbc,hca⟩ := tr.secant_anchors
  simp only [secants, Finset.mem_insert, Finset.mem_singleton] at hxs hys
  rcases hxs with rfl | rfl | rfl <;> rcases hys with rfl | rfl | rfl
  · rfl
  · exact hAnchor 1 hab.2 hbc.1
  · exact hAnchor 0 hab.1 hca.2
  · exact hAnchor 1 hbc.1 hab.2
  · rfl
  · exact hAnchor 2 hbc.2 hca.1
  · exact hAnchor 0 hca.2 hab.1
  · exact hAnchor 2 hca.1 hbc.2
  · rfl

public theorem private_secant_lines_unique {x : Point} {i : Fin 3} (hx : x ∈ tr.privatePart i)
    {L M : Line} (hLS : L ∈ S.lines) (hMS : M ∈ S.lines) (hxL : x ∈ L) (hxM : x ∈ M)
    (hLE : (L ∩ tr.outside).Nonempty) (hME : (M ∩ tr.outside).Nonempty)
    (hLJ : (L ∩ tr.secants).Nonempty) (hMJ : (M ∩ tr.secants).Nonempty) : L = M := by
  let s := if i = 0 then tr.bc else if i = 1 then tr.ca else tr.ab
  have hOther (N : Line) (hNS : N ∈ S.lines) (hxN : x ∈ N)
      (hNE : (N ∩ tr.outside).Nonempty) (hNJ : (N ∩ tr.secants).Nonempty) : s ∈ N := by
    obtain ⟨e,he⟩ := hNE
    obtain ⟨u,hu⟩ := hNJ
    obtain ⟨huN,huS⟩ := Finset.mem_inter.mp hu
    have hNo (huA : u ∈ tr.anchorAt i) (huOther : u ∈ (tr.A ∪ tr.B) ∪ tr.C) (hnu : x ≠ u) : False := by
      have hEq := S.pair_unique hnu hNS (tr.anchorAt_mem i) hxN huN
        (tr.privatePart_subset_anchorAt i hx) huA
      exact Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i)
        (hEq ▸ (Finset.mem_inter.mp he).1) (Finset.mem_inter.mp he).2
    obtain ⟨hab,hbc,hca⟩ := tr.secant_anchors
    simp only [secants, Finset.mem_insert, Finset.mem_singleton] at huS
    fin_cases i <;> rcases huS with rfl | rfl | rfl
    · exact (hNo hab.1 (by simp [hab.1]) (fun h => (Finset.mem_sdiff.mp hx).2 (by simp [h, hab.2]))).elim
    · simpa [s] using huN
    · exact (hNo hca.2 (by simp [hca.1]) (fun h => (Finset.mem_sdiff.mp hx).2 (by simp [h, hca.1]))).elim
    · exact (hNo hab.2 (by simp [hab.1]) (fun h => (Finset.mem_sdiff.mp hx).2 (by simp [h, hab.1]))).elim
    · exact (hNo hbc.1 (by simp [hbc.2]) (fun h => (Finset.mem_sdiff.mp hx).2 (by simp [h, hbc.2]))).elim
    · simpa [s] using huN
    · simpa [s] using huN
    · exact (hNo hbc.2 (by simp [hbc.1]) (fun h => (Finset.mem_sdiff.mp hx).2 (by simp [h, hbc.1]))).elim
    · exact (hNo hca.1 (by simp [hca.2]) (fun h => (Finset.mem_sdiff.mp hx).2 (by simp [h, hca.2]))).elim
  have hne : x ≠ s := by
    obtain ⟨hab,hbc,hca⟩ := tr.secant_anchors
    fin_cases i <;> intro h
    · exact (Finset.mem_sdiff.mp hx).2 (by simp [h,s,hbc.1])
    · exact (Finset.mem_sdiff.mp hx).2 (by simp [h,s,hca.1])
    · exact (Finset.mem_sdiff.mp hx).2 (by simp [h,s,hab.1])
  exact S.pair_unique hne hLS hMS hxL (hOther L hLS hxL hLE hLJ) hxM (hOther M hMS hxM hME hMJ)

public theorem ext_through_le_two_if_single_unique (H : Finset Line) (hH : H ⊆ tr.exteriorCoreLong)
    (x : Point) (hx : x ∉ tr.outside)
    (hUnique : ∀ L ∈ H, ∀ M ∈ H, x ∈ L → x ∈ M →
      (L ∩ tr.outside).card = 1 → (M ∩ tr.outside).card = 1 → L = M) :
    (H.filter fun L => x ∈ L).card ≤ 2 := by
  classical
  let F := H.filter fun L => x ∈ L
  have hL (L : Line) (hL : L ∈ F) := tr.mem_exteriorCoreFamily.mp
    (tr.exteriorCoreLong_iff.mp (hH (Finset.mem_filter.mp hL).1)).1
  have hsum := S.contact_sum_le F x tr.outside (fun L hLF => (hL L hLF).1)
    (fun L hLF => (Finset.mem_filter.mp hLF).2) hx
  rw [tr.card_outside] at hsum
  have hpos (L : Line) (hLF : L ∈ F) : 1 ≤ (L ∩ tr.outside).card := Finset.card_pos.mpr (hL L hLF).2.1
  by_cases hm : ∃ L ∈ F, 2 ≤ (L ∩ tr.outside).card
  · obtain ⟨L,hLF,h2⟩ := hm
    have hs : (F.erase L).card ≤ ∑ M ∈ F.erase L, (M ∩ tr.outside).card := by
      calc
        _ = ∑ _ ∈ F.erase L, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun M hMF => hpos M (Finset.mem_of_mem_erase hMF))
    rw [Finset.card_erase_of_mem hLF] at hs
    rw [← Finset.sum_erase_add _ _ hLF] at hsum
    change F.card ≤ 2
    omega
  · apply (Finset.card_le_one.mpr ?_).trans (by decide)
    intro L hLF M hMF
    exact hUnique L (Finset.mem_filter.mp hLF).1 M (Finset.mem_filter.mp hMF).1
      (Finset.mem_filter.mp hLF).2 (Finset.mem_filter.mp hMF).2
      (by have := hpos L hLF; have : ¬ 2 ≤ (L ∩ tr.outside).card := fun hn => hm ⟨L,hLF,hn⟩; omega)
      (by have := hpos M hMF; have : ¬ 2 ≤ (M ∩ tr.outside).card := fun hn => hm ⟨M,hMF,hn⟩; omega)


private theorem ext_through_le_two_of_multi (H : Finset Line) (hH : H ⊆ tr.exteriorCoreLong)
    (x : Point) (hx : x ∉ tr.outside) (L : Line) (hLH : L ∈ H) (hxL : x ∈ L)
    (h2 : 2 ≤ (L ∩ tr.outside).card) : (H.filter fun L => x ∈ L).card ≤ 2 := by
  let F := H.filter fun L => x ∈ L
  have hL (L : Line) (hL : L ∈ F) := tr.mem_exteriorCoreFamily.mp
    (tr.exteriorCoreLong_iff.mp (hH (Finset.mem_filter.mp hL).1)).1
  have hsum := S.contact_sum_le F x tr.outside (fun L hLF => (hL L hLF).1)
    (fun L hLF => (Finset.mem_filter.mp hLF).2) hx
  rw [tr.card_outside] at hsum
  have hLF : L ∈ F := Finset.mem_filter.mpr ⟨hLH,hxL⟩
  have hs : (F.erase L).card ≤ ∑ M ∈ F.erase L, (M ∩ tr.outside).card := by
    calc
      _ = ∑ _ ∈ F.erase L, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun M hMF => Finset.card_pos.mpr (hL M (Finset.mem_of_mem_erase hMF)).2.1)
  rw [Finset.card_erase_of_mem hLF] at hs
  rw [← Finset.sum_erase_add _ _ hLF] at hsum
  change F.card ≤ 2
  omega

private theorem highPoint_long_bound (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 4).image (actCore p))
    (H : Finset Line) (hH : H ⊆ tr.exteriorCoreLong) {x : Point} {i : Fin 3}
    (hx : x ∈ tr.privatePart i) (hHigh : x ∉ Finset.univ.image (tr.eightLowPoint p)) :
    (H.filter fun L => x ∈ L).card ≤ 2 := by
  have hxE := Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i) (tr.privatePart_subset_anchorAt i hx)
  apply tr.ext_through_le_two_if_single_unique H hH x hxE
  intro L hLH M hMH hxL hxM hLO hMO
  have hJ (N : Line) (hNH : N ∈ H) (hxN : x ∈ N) (hOne : (N ∩ tr.outside).card = 1) :
      (N ∩ tr.secants).Nonempty := by
    obtain ⟨hFam,h3⟩ := tr.exteriorCoreLong_iff.mp (hH hNH)
    obtain ⟨hS,hE,_⟩ := tr.mem_exteriorCoreFamily.mp hFam
    obtain ⟨e,he⟩ := hE
    by_contra hn
    exact hHigh (tr.eight_cross_line_interior_low p hNorm hS h3 (Finset.mem_inter.mp he).1
      (Finset.mem_inter.mp he).2 hOne.le hn (Finset.mem_inter.mpr ⟨hxN,tr.mem_interior.mpr hxE⟩))
  have hFam (N : Line) (hNH : N ∈ H) := tr.mem_exteriorCoreFamily.mp (tr.exteriorCoreLong_iff.mp (hH hNH)).1
  exact tr.private_secant_lines_unique hx (hFam L hLH).1 (hFam M hMH).1 hxL hxM
    (hFam L hLH).2.1 (hFam M hMH).2.1 (hJ L hLH hxL hLO) (hJ M hMH hxM hMO)

private theorem eight_quad_leaf_bound (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 4).image (actCore p))
    (H : Finset Line) (hH : H ⊆ tr.exteriorCoreLong) {Q : Line} (hQ : Q ∈ H)
    (hFour : Q.card = 4) (hQOne : (Q ∩ tr.outside).card = 1)
    {x : Point} (hxQ : x ∈ Q ∩ tr.interior) : (H.filter fun L => x ∈ L).card ≤ 2 := by
  classical
  obtain ⟨hxL,hxi⟩ := Finset.mem_inter.mp hxQ
  have hxE := tr.mem_interior.mp hxi
  let F := H.filter fun L => x ∈ L
  have hLong (L : Line) (hL : L ∈ H) := tr.exteriorCoreLong_iff.mp (hH hL)
  have hFam (L : Line) (hL : L ∈ H) := tr.mem_exteriorCoreFamily.mp (hLong L hL).1
  by_cases hm : ∃ L ∈ F, 2 ≤ (L ∩ tr.outside).card
  · obtain ⟨L,hLF,h2⟩ := hm
    exact tr.ext_through_le_two_of_multi H hH x hxE L (Finset.mem_filter.mp hLF).1 (Finset.mem_filter.mp hLF).2 h2
  · have hQF : Q ∈ F := Finset.mem_filter.mpr ⟨hQ,hxL⟩
    have hQSplit := Finset.card_sdiff_add_card_inter Q tr.outside
    rw [← tr.inter_interior] at hQSplit
    have hNoQ : ¬ (Q ∩ tr.secants).Nonempty := by
      rintro ⟨s,hs⟩
      obtain ⟨e,he⟩ := (hFam Q hQ).2.1
      obtain ⟨heL,heE⟩ := Finset.mem_inter.mp he
      have hUniq (y) (hy : y ∈ Q) (hn : y ≠ e) : y ∉ tr.outside := by
        intro hye
        exact hn (Finset.card_le_one.mp hQOne.le y (Finset.mem_inter.mpr ⟨hy,hye⟩) e he)
      have hh := tr.oneExterior_card_le_three_of_secant (hFam Q hQ).1 heL heE hUniq
        (Finset.mem_inter.mp hs).1 (Finset.mem_inter.mp hs).2
      omega
    have hxeS : x ∉ tr.secants := fun hs => hNoQ ⟨x,Finset.mem_inter.mpr ⟨hxL,hs⟩⟩
    obtain ⟨i,hi⟩ := tr.exists_privatePart_of_not_outside_of_not_secant hxE hxeS
    have hLowQ : Q ∩ tr.interior = Finset.univ.image (tr.eightLowPoint p) := by
      obtain ⟨e,he⟩ := (hFam Q hQ).2.1
      apply Finset.eq_of_subset_of_card_le
      · exact tr.eight_cross_line_interior_low p hNorm (hFam Q hQ).1 (hLong Q hQ).2
          (Finset.mem_inter.mp he).1 (Finset.mem_inter.mp he).2 hQOne.le hNoQ
      · rw [Finset.card_image_of_injective _ (tr.eightLowPoint_injective p), Finset.card_univ, Fintype.card_fin]
        omega
    have hJ (M : Line) (hMF : M ∈ F.erase Q) : (M ∩ tr.secants).Nonempty := by
      obtain ⟨hn,hMF⟩ := Finset.mem_erase.mp hMF
      obtain ⟨hMH,hxM⟩ := Finset.mem_filter.mp hMF
      obtain ⟨e,he⟩ := (hFam M hMH).2.1
      have h1 : (M ∩ tr.outside).card = 1 := by
        have hpos := Finset.card_pos.mpr (hFam M hMH).2.1
        have hlt : ¬ 2 ≤ (M ∩ tr.outside).card := fun hh => hm ⟨M,hMF,hh⟩
        omega
      by_contra heSec
      have hSub := tr.eight_cross_line_interior_low p hNorm (hFam M hMH).1 (hLong M hMH).2
        (Finset.mem_inter.mp he).1 (Finset.mem_inter.mp he).2 h1.le heSec
      have hsplit := Finset.card_sdiff_add_card_inter M tr.outside
      rw [← tr.inter_interior] at hsplit
      have hM3 := (hLong M hMH).2
      obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < (M ∩ tr.interior).card by omega)
      have haQ : a ∈ Q ∩ tr.interior := hLowQ.symm ▸ hSub ha
      have hbQ : b ∈ Q ∩ tr.interior := hLowQ.symm ▸ hSub hb
      exact hn (S.pair_unique hab (hFam M hMH).1 (hFam Q hQ).1
        (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp haQ).1 (Finset.mem_inter.mp hbQ).1)
    have hc : (F.erase Q).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro L hLF M hMF
      obtain ⟨hLH,hxL⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hLF)
      obtain ⟨hMH,hxM⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hMF)
      exact tr.private_secant_lines_unique hi (hFam L hLH).1 (hFam M hMH).1 hxL hxM
        (hFam L hLH).2.1 (hFam M hMH).2.1 (hJ L hLF) (hJ M hMF)
    rw [Finset.card_erase_of_mem hQF] at hc
    change F.card ≤ 2
    omega


/-- In the eight-core case, after fixing three reserves, nine other
colours suffice for any subfamily of the long exterior core lines. -/
public theorem eight_precolour_longs {α : Type*} [DecidableEq α]
    (p : CoreAction) (hNorm : tr.privateCore = (denseRepresentative 4).image (actCore p))
    (F : Finset Line) (hF : F ⊆ tr.exteriorCoreLong) (P : Finset α) (hP : 9 ≤ P.card) :
    ∃ f : Line → α, ProperOn F f ∧ ∀ L ∈ F, f L ∈ P := by
  classical
  have long (L) (hLF : L ∈ F) := tr.exteriorCoreLong_iff.mp (hF hLF)
  have fam (L) (hLF : L ∈ F) := tr.mem_exteriorCoreFamily.mp (long L hLF).1
  apply tr.colour_exterior_deletion F (fun L hLF => (fam L hLF).1) (fun L hLF => (fam L hLF).2.1) P (by omega)
  intro H hHF hSingle
  have hH : H ⊆ tr.exteriorCoreLong := hHF.trans hF
  have hS (L) (hLH : L ∈ H) := (fam L (hHF hLH)).1
  have hE (L) (hLH : L ∈ H) := (fam L (hHF hLH)).2.1
  have h3 (L) (hLH : L ∈ H) := (long L (hHF hLH)).2
  have hUniq {L : Line} {e : Point} (hOne : (L ∩ tr.outside).card = 1) (he : e ∈ L ∩ tr.outside)
      (x : Point) (hx : x ∈ L) (hn : x ≠ e) : x ∉ tr.outside := by
    intro heX
    exact hn (Finset.card_le_one.mp hOne.le x (Finset.mem_inter.mpr ⟨hx,heX⟩) e he)
  have rowStructure (e : Point) (he : e ∈ tr.outside) :
      let R := H.filter fun L => e ∈ L
      let M := R.filter fun L => 2 ≤ (L ∩ tr.outside).card
      let J := R.filter fun L => (L ∩ tr.outside).card = 1 ∧ (L ∩ tr.secants).Nonempty
      let C := R.filter fun L => (L ∩ tr.outside).card = 1 ∧ ¬ (L ∩ tr.secants).Nonempty
      R.card ≤ 6 ∧ (R.card = 6 → J.card = 3 ∧ C.card = 1) := by
    intro R M J C
    have hM : M.card ≤ 2 := tr.multiOutside_at_row_le_two M e
      (fun L hL => hS L ((Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1))
      (fun L hL => (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2) he (fun L hL => (Finset.mem_filter.mp hL).2)
    have hJ : J.card ≤ 3 := by
      rw [← tr.card_secants]
      exact S.through_point_card_le_contacts J e tr.secants
        (fun L hL => hS L (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1)
        (fun L hL => (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2)
        (fun h => tr.not_outside_of_mem_secants h he) (fun L hL => (Finset.mem_filter.mp hL).2.2)
    have hC : C.card ≤ 1 := by
      have hc := tr.eight_cross_row_le_one p hNorm H hH e he
      simpa [C,R,Finset.filter_filter, and_assoc, and_left_comm, and_comm] using hc
    have hPart : R = M ∪ (J ∪ C) := by
      ext L
      simp only [M,J,C,Finset.mem_filter,Finset.mem_union]
      constructor
      · intro hL
        have hp := Finset.card_pos.mpr (hE L (Finset.mem_filter.mp hL).1)
        by_cases h2 : 2 ≤ (L ∩ tr.outside).card
        · exact Or.inl ⟨hL,h2⟩
        · by_cases hJ : (L ∩ tr.secants).Nonempty
          · exact Or.inr (Or.inl ⟨hL,by omega,hJ⟩)
          · exact Or.inr (Or.inr ⟨hL,by omega,hJ⟩)
      · tauto
    have hCard : R.card ≤ M.card + (J.card + C.card) := by
      rw [hPart]
      exact (Finset.card_union_le M (J ∪ C)).trans (Nat.add_le_add_left (Finset.card_union_le J C) _)
    exact ⟨by omega, fun h => ⟨by omega,by omega⟩⟩
  by_cases hQuad : ∃ Q ∈ H, (Q ∩ tr.outside).card = 1 ∧ Q.card = 4
  · obtain ⟨Q,hQ,hOne,hFour⟩ := hQuad
    obtain ⟨e,he⟩ := hE Q hQ
    obtain ⟨heQ,heE⟩ := Finset.mem_inter.mp he
    have hRow := (rowStructure e heE).1
    let d (x : Point) := (H.filter fun L => L ≠ Q ∧ x ∈ L).card
    have hd (x) (hx : x ∈ Q.erase e) : d x ≤ 1 := by
      obtain ⟨hne,hxQ⟩ := Finset.mem_erase.mp hx
      have hc := tr.eight_quad_leaf_bound p hNorm H hH hQ hFour hOne
        (show x ∈ Q ∩ tr.interior from Finset.mem_inter.mpr ⟨hxQ,tr.mem_interior.mpr (hUniq hOne he x hxQ hne)⟩)
      rw [show d x = _ from incidence_others_card H Q hQ x hxQ]
      omega
    have hdE : d e ≤ 5 := by
      rw [show d e = _ from incidence_others_card H Q hQ e heQ]
      omega
    have hc : (Q.erase e).card = 3 := by rw [Finset.card_erase_of_mem heQ,hFour]
    refine ⟨Q,hQ,?_⟩
    have hh : (lineNeighbours H Q).card ≤ 8 := calc
      _ ≤ ∑ x ∈ Q, d x := lineNeighbours_card_le_incidence_sum H Q
      _ = (∑ x ∈ Q.erase e, d x) + d e := (Finset.sum_erase_add _ _ heQ).symm
      _ ≤ (∑ _ ∈ Q.erase e, 1) + 5 := Nat.add_le_add (Finset.sum_le_sum hd) hdE
      _ = 8 := by simp [hc]
    omega
  · obtain ⟨L,hL,hOne⟩ := hSingle
    obtain ⟨e,he⟩ := hE L hL
    obtain ⟨heL,heE⟩ := Finset.mem_inter.mp he
    let R := H.filter fun N => e ∈ N
    let J := R.filter fun N => (N ∩ tr.outside).card = 1 ∧ (N ∩ tr.secants).Nonempty
    let C := R.filter fun N => (N ∩ tr.outside).card = 1 ∧ ¬ (N ∩ tr.secants).Nonempty
    obtain ⟨hMax,hSat⟩ := rowStructure e heE
    change R.card ≤ 6 at hMax
    change R.card = 6 → J.card = 3 ∧ C.card = 1 at hSat
    have hOne3 (N : Line) (hNH : N ∈ H) (hNE : e ∈ N) (hNO : (N ∩ tr.outside).card = 1) : N.card = 3 := by
      have hNot : N.card ≠ 4 := fun h => hQuad ⟨N,hNH,hNO,h⟩
      have hne (i : Fin 3) : N ≠ tr.anchorAt i := fun eq =>
        Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i) (eq ▸ hNE) heE
      have h4 := tr.other_line_card_le_four (hS N hNH) (hne 0) (hne 1) (hne 2)
      have hMin := h3 N hNH
      omega
    by_cases hR : R.card ≤ 5
    · have hd := tr.oneExterior_line_degree_le H hS hE L hL e heL (hUniq hOne he)
      change (lineNeighbours H L).card ≤ R.card - 1 + 2 * (L.card - 1) at hd
      have hc := hOne3 L hL heL hOne
      exact ⟨L,hL,by omega⟩
    · have hEq : R.card = 6 := by omega
      obtain ⟨hJ3,hC1⟩ := hSat hEq
      obtain ⟨B,hB⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
      obtain ⟨hBR,hBO,hBN⟩ := Finset.mem_filter.mp hB
      obtain ⟨hBH,heB⟩ := Finset.mem_filter.mp hBR
      let W := Finset.univ.image (tr.eightLowPoint p)
      have hBW : B ∩ tr.interior ⊆ W :=
        tr.eight_cross_line_interior_low p hNorm (hS B hBH) (h3 B hBH) heB heE hBO.le hBN
      have hWC : W.card = 3 := by simp [W, Finset.card_image_of_injective _ (tr.eightLowPoint_injective p)]
      have hBB : (B ∩ tr.interior).card = 2 := by
        have hsplit := Finset.card_sdiff_add_card_inter B tr.outside
        rw [← tr.inter_interior] at hsplit
        have hc := hOne3 B hBH heB hBO
        omega
      have hPick (N : J) : ∃ x ∈ N.val ∩ tr.interior, x ∉ tr.secants := by
        obtain ⟨hNR,hNO,_⟩ := Finset.mem_filter.mp N.property
        obtain ⟨hNH,heN⟩ := Finset.mem_filter.mp hNR
        have h1 := tr.secants_on_ext_unique (hS N.val hNH) heN heE
        have hsplit := Finset.card_sdiff_add_card_inter N.val tr.outside
        rw [← tr.inter_interior] at hsplit
        have htr := hOne3 N.val hNH heN hNO
        obtain ⟨x,hx,hBad⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (N.val ∩ tr.secants).card < (N.val ∩ tr.interior).card by omega)
        exact ⟨x,hx,fun hs => hBad (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,hs⟩)⟩
      choose x hx hxs using hPick
      have hExist : ∃ N : J, x N ∉ W := by
        by_contra! hAll
        let U := Finset.univ.image x
        have hUInj : Function.Injective x := by
          intro N M h
          apply Subtype.ext
          obtain ⟨hNR,_,_⟩ := Finset.mem_filter.mp N.property
          obtain ⟨hMR,_,_⟩ := Finset.mem_filter.mp M.property
          have hn : x N ≠ e := fun h => tr.mem_interior.mp (Finset.mem_inter.mp (hx N)).2 (h.symm ▸ heE)
          exact S.pair_unique hn (hS N.val (Finset.mem_filter.mp hNR).1) (hS M.val (Finset.mem_filter.mp hMR).1)
            (Finset.mem_inter.mp (hx N)).1 (Finset.mem_filter.mp hNR).2
            (h.symm ▸ (Finset.mem_inter.mp (hx M)).1) (Finset.mem_filter.mp hMR).2
        have hUC : U.card = 3 := by rw [Finset.card_image_of_injective _ hUInj, Finset.card_univ, Fintype.card_coe,hJ3]
        have hUW : U ⊆ W := by
          intro y hy
          obtain ⟨N,_,rfl⟩ := Finset.mem_image.mp hy
          exact hAll N
        have hDis : Disjoint U (B ∩ tr.interior) := by
          apply Finset.disjoint_left.mpr
          intro y hy hyB
          obtain ⟨N,_,rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨hNR,_,hNJ⟩ := Finset.mem_filter.mp N.property
          have hn : x N ≠ e := fun h => tr.mem_interior.mp (Finset.mem_inter.mp (hx N)).2 (h.symm ▸ heE)
          have h := S.pair_unique hn (hS N.val (Finset.mem_filter.mp hNR).1) (hS B hBH)
            (Finset.mem_inter.mp (hx N)).1 (Finset.mem_filter.mp hNR).2 (Finset.mem_inter.mp hyB).1 heB
          exact hBN (h ▸ hNJ)
        have hn := Finset.card_le_card (Finset.union_subset hUW hBW)
        rw [Finset.card_union_of_disjoint hDis,hUC,hBB,hWC] at hn
        omega
      obtain ⟨N,hHigh⟩ := hExist
      obtain ⟨hNR,hNO,_⟩ := Finset.mem_filter.mp N.property
      obtain ⟨hNH,heN⟩ := Finset.mem_filter.mp hNR
      have hxOut := tr.mem_interior.mp (Finset.mem_inter.mp (hx N)).2
      obtain ⟨i,hi⟩ := tr.exists_privatePart_of_not_outside_of_not_secant hxOut (hxs N)
      have hBound := tr.highPoint_long_bound p hNorm H hH hi hHigh
      have hd := tr.oneExterior_triple_degree_le_boost H hS hE N.val hNH (hOne3 N.val hNH heN hNO)
        e (x N) heN (Finset.mem_inter.mp (hx N)).1 (fun h => hxOut (h.symm ▸ heE))
        (hUniq hNO (Finset.mem_inter.mpr ⟨heN,heE⟩)) hBound
      change (lineNeighbours H N.val).card ≤ R.card - 1 + 3 at hd
      exact ⟨N.val,hNH,by omega⟩

end EFLF3.Triangle
