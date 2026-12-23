module

public import EFLF3.DenseEightExterior
import Mathlib.Tactic

namespace EFLF3.Triangle

open scoped BigOperators
variable {S : LinearSpace} (tr : Triangle S)

private theorem privOut (i : Fin 3) {x : Point} (hx : x ∈ tr.privatePart i) : x ∉ tr.outside :=
  Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i) (tr.privatePart_subset_anchorAt i hx)

public theorem privParts_distinct {L : Line} (hS : L ∈ S.lines) {x y e : Point} (hne : x ≠ y)
    (hxL : x ∈ L) (hyL : y ∈ L) (heL : e ∈ L) (he : e ∈ tr.outside)
    {i j : Fin 3} (hx : x ∈ tr.privatePart i) (hy : y ∈ tr.privatePart j) : i ≠ j := by
  rintro rfl
  have heq := S.pair_unique hne hS (tr.anchorAt_mem i) hxL hyL
    (tr.privatePart_subset_anchorAt i hx) (tr.privatePart_subset_anchorAt i hy)
  exact Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i) (heq ▸ heL) he

public theorem exterior_cannot_meet_core_pair {L : Line} (hS : L ∈ S.lines) {x y e : Point}
    (hne : x ≠ y) (hxL : x ∈ L) (hyL : y ∈ L) (heL : e ∈ L) (he : e ∈ tr.outside)
    {t : CoreTriple} (ht : t ∈ tr.privateCore) (hxC : x ∈ tr.coreLine t) (hyC : y ∈ tr.coreLine t) : False := by
  have hCoreS := (tr.mem_privateTriples.mp (tr.mem_privateCore.mp ht)).1
  have heq := S.pair_unique hne hS hCoreS hxL hyL hxC hyC
  obtain ⟨k,hk⟩ := tr.mem_coreLine.mp (heq ▸ heL)
  exact tr.privOut k (hk ▸ tr.privatePoint_mem k _) he

@[expose] public noncomputable def paschCentral (p : CoreAction) (i : Fin 3) : Point :=
  tr.privatePoint i (coord (actCore p (0,0,0)) i)

private theorem paschCentral_inj (p : CoreAction) : Function.Injective (tr.paschCentral p) := by
  intro i j h
  exact ((tr.privatePoint_eq_iff i j ..).mp h).1

private theorem pasch_cross_centre (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 2).image (actCore p))
    (i j : Fin 3) (hij : i ≠ j) {y : Point} (hy : y ∈ tr.privatePart j) :
    ∃ t ∈ tr.privateCore, tr.paschCentral p i ∈ tr.coreLine t ∧ y ∈ tr.coreLine t := by
  obtain ⟨b,hb⟩ := (tr.privateLabel j).surjective ⟨y,hy⟩
  have hby : tr.privatePoint j b = y := congrArg Subtype.val hb
  have hsur := Finite.injective_iff_surjective.mp (perm3_injective (symAt p j))
  obtain ⟨v,hv⟩ := hsur b
  have hc : ∀ i j v : Fin 3, i ≠ j → ∃ t ∈ denseRepresentative 2, coord t i = 0 ∧ coord t j = v := by decide +kernel
  have hIJ : perm3 p.1 i ≠ perm3 p.1 j := fun h => hij (perm3_injective _ h)
  obtain ⟨t,ht,hti,htj⟩ := hc _ _ v hIJ
  have hzero : ∀ k : Fin 3, coord ((0,0,0) : CoreTriple) k = 0 := by decide +kernel
  have hiC : coord (actCore p t) i = coord (actCore p (0,0,0)) i := by rw [coord_sym,coord_sym,hti,hzero]
  have hjC : coord (actCore p t) j = b := by rw [coord_sym,htj,hv]
  refine ⟨actCore p t, ?_, ?_, ?_⟩
  · rw [hNorm]; exact Finset.mem_image_of_mem _ ht
  · rw [paschCentral,← hiC]; exact tr.point_mem_coreLine _ _
  · rw [← hby,← hjC]; exact tr.point_mem_coreLine _ _

/-- Every central private point of the double Pasch is saturated: every
exterior contact through it contains no second private point. -/
public theorem pasch_centre_unique_private (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 2).image (actCore p))
    {L : Line} (hS : L ∈ S.lines) {e : Point} (heL : e ∈ L) (he : e ∈ tr.outside)
    (i : Fin 3) (hxL : tr.paschCentral p i ∈ L) (j : Fin 3) {y : Point}
    (hy : y ∈ tr.privatePart j) (hyL : y ∈ L) : y = tr.paschCentral p i := by
  by_contra hn
  have hij := tr.privParts_distinct hS (fun h => hn h.symm) hxL hyL heL he (tr.privatePoint_mem i _) hy
  obtain ⟨t,ht,hxC,hyC⟩ := tr.pasch_cross_centre p hNorm i j hij hy
  exact tr.exterior_cannot_meet_core_pair hS (fun h => hn h.symm) hxL hyL heL he ht hxC hyC

private theorem actCore_surj (p : CoreAction) : Function.Surjective (actCore p) :=
  Finite.injective_iff_surjective.mp (actCore_injective p)

/-- A double-Pasch exterior line cannot contain a free private triangle. -/
public theorem pasch_no_single_quad (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 2).image (actCore p)) {L : Line}
    (hS : L ∈ S.lines) (hOne : (L ∩ tr.outside).card = 1) : L.card ≤ 3 := by
  by_contra! hFour
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (L ∩ tr.outside).card by omega)
  obtain ⟨heL,heE⟩ := Finset.mem_inter.mp he
  have hUniq (x) (hx : x ∈ L) (hn : x ≠ e) : x ∉ tr.outside := by
    intro hE
    exact hn (Finset.card_le_one.mp hOne.le x (Finset.mem_inter.mpr ⟨hx,hE⟩) e he)
  have hNoSec (x) (hx : x ∈ L) : x ∉ tr.secants := by
    intro hs
    have hh := tr.oneExterior_card_le_three_of_secant hS heL heE hUniq hx hs
    omega
  let I := L ∩ tr.interior
  have hSplit := Finset.card_sdiff_add_card_inter L tr.outside
  rw [← tr.inter_interior] at hSplit
  have hI3 : 3 ≤ I.card := by change 3 ≤ (L ∩ tr.interior).card; omega
  have hCover (x : I) : ∃ i : Fin 3, x.val ∈ tr.privatePart i := by
    obtain ⟨hxL,hxI⟩ := Finset.mem_inter.mp x.property
    exact tr.exists_privatePart_of_not_outside_of_not_secant (tr.mem_interior.mp hxI) (hNoSec x.val hxL)
  choose part hPart using hCover
  have hPartInj : Function.Injective part := by
    intro x y h
    by_contra hn
    have hne : x.val ≠ y.val := fun heq => hn (Subtype.ext heq)
    exact (tr.privParts_distinct hS hne (Finset.mem_inter.mp x.property).1 (Finset.mem_inter.mp y.property).1
      heL heE (hPart x) (hPart y)) h
  have hSurj : Function.Surjective part := by
    have hB := Fintype.card_le_of_injective part hPartInj
    have heq : Fintype.card I = Fintype.card (Fin 3) := by
      rw [Fintype.card_coe,Fintype.card_fin] at hB ⊢
      omega
    exact ((Fintype.bijective_iff_injective_and_card part).mpr ⟨hPartInj,heq⟩).2
  have hLab (i : Fin 3) : ∃ u : Fin 3, tr.privatePoint i u ∈ L := by
    obtain ⟨x,hx⟩ := hSurj i
    have hm : x.val ∈ tr.privatePart i := hx ▸ hPart x
    obtain ⟨u,hu⟩ := (tr.privateLabel i).surjective ⟨x.val,hm⟩
    have hEq : tr.privatePoint i u = x.val := congrArg Subtype.val hu
    exact ⟨u,hEq.symm ▸ (Finset.mem_inter.mp x.property).1⟩
  choose u hu using hLab
  let a : CoreTriple := (u 0,u 1,u 2)
  have ha (i : Fin 3) : tr.privatePoint i (coord a i) ∈ L := by
    fin_cases i <;> exact hu _
  obtain ⟨b,hb⟩ := actCore_surj p a
  obtain ⟨q,hq,hPair⟩ := dense2_no_free_triangle b
  obtain ⟨i,j,hij,hi,hj⟩ := (not_compatible_iff_coordPair _ _).mp (actCore_preserves_shared_pair p b q hPair)
  rw [hb] at hi hj
  have hqC : actCore p q ∈ tr.privateCore := by rw [hNorm]; exact Finset.mem_image_of_mem _ hq
  have hne : tr.privatePoint i (coord a i) ≠ tr.privatePoint j (coord a j) :=
    fun h => hij ((tr.privatePoint_eq_iff i j ..).mp h).1
  exact tr.exterior_cannot_meet_core_pair hS hne (ha i) (ha j) heL heE hqC
    (hi.symm ▸ tr.point_mem_coreLine (actCore p q) i) (hj.symm ▸ tr.point_mem_coreLine (actCore p q) j)

public theorem pasch_threeInteriorLines_empty (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 2).image (actCore p)) : tr.threeInteriorLines = ∅ := by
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
  rw [← tr.inter_interior] at hsplit
  have hpos := Finset.card_pos.mpr (show (L ∩ tr.outside).Nonempty from ⟨x,hx⟩)
  have hOne : (L ∩ tr.outside).card = 1 := by omega
  have hn := tr.pasch_no_single_quad p hNorm hS hOne
  omega


private theorem pasch_central_long_bound (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 2).image (actCore p))
    (H : Finset Line) (hH : H ⊆ tr.exteriorCoreLong) (i : Fin 3) :
    (H.filter fun L => tr.paschCentral p i ∈ L).card ≤ 2 := by
  let x := tr.paschCentral p i
  have hx : x ∈ tr.privatePart i := tr.privatePoint_mem i _
  have hxE := tr.privOut i hx
  apply tr.ext_through_le_two_if_single_unique H hH x hxE
  intro L hLH M hMH hxL hxM hLO hMO
  have hData (N : Line) (hN : N ∈ H) := tr.exteriorCoreLong_iff.mp (hH hN)
  have hFam (N : Line) (hN : N ∈ H) := tr.mem_exteriorCoreFamily.mp (hData N hN).1
  have hJ (N : Line) (hN : N ∈ H) (hxN : x ∈ N) (hOne : (N ∩ tr.outside).card = 1) :
      (N ∩ tr.secants).Nonempty := by
    obtain ⟨e,he⟩ := (hFam N hN).2.1
    obtain ⟨heL,heE⟩ := Finset.mem_inter.mp he
    have hsplit := Finset.card_sdiff_add_card_inter N tr.outside
    rw [← tr.inter_interior] at hsplit
    have h3 := (hData N hN).2
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < (N ∩ tr.interior).card by omega)
    have hy : ∃ y ∈ N ∩ tr.interior, y ≠ x := by
      by_cases h : a = x
      · exact ⟨b,hb,fun hh => hab (h.trans hh.symm)⟩
      · exact ⟨a,ha,h⟩
    obtain ⟨y,hy,hyx⟩ := hy
    obtain ⟨hyN,hyI⟩ := Finset.mem_inter.mp hy
    by_contra hn
    have hys : y ∉ tr.secants := fun h => hn ⟨y,Finset.mem_inter.mpr ⟨hyN,h⟩⟩
    obtain ⟨j,hj⟩ := tr.exists_privatePart_of_not_outside_of_not_secant (tr.mem_interior.mp hyI) hys
    exact hyx (tr.pasch_centre_unique_private p hNorm (hFam N hN).1 heL heE i hxN j hj hyN)
  exact tr.private_secant_lines_unique hx (hFam L hLH).1 (hFam M hMH).1 hxL hxM
    (hFam L hLH).2.1 (hFam M hMH).2.1 (hJ L hLH hxL hLO) (hJ M hMH hxM hMO)

/-- Ten nonreserved colours suffice for the long exterior double-Pasch lines. -/
public theorem pasch_precolour_longs {α : Type*} [DecidableEq α]
    (p : CoreAction) (hNorm : tr.privateCore = (denseRepresentative 2).image (actCore p))
    (F : Finset Line) (hF : F ⊆ tr.exteriorCoreLong) (P : Finset α) (hP : 10 ≤ P.card) :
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
  obtain ⟨L,hL,hOne⟩ := hSingle
  obtain ⟨e,he⟩ := hE L hL
  obtain ⟨heL,heE⟩ := Finset.mem_inter.mp he
  let R := H.filter fun N => e ∈ N
  have hRS : R ⊆ S.lines := fun N hN => hS N (Finset.mem_filter.mp hN).1
  have hRe (N) (hN : N ∈ R) := (Finset.mem_filter.mp hN).2
  have hR3 (N) (hN : N ∈ R) := h3 N (Finset.mem_filter.mp hN).1
  have hMax := S.long_at_point_card_le_seven R e hRS hRe hR3
  by_cases hR : R.card ≤ 6
  · have hd := tr.oneExterior_line_degree_le H hS hE L hL e heL (hUniq hOne he)
    change (lineNeighbours H L).card ≤ R.card - 1 + 2 * (L.card - 1) at hd
    have hc := tr.pasch_no_single_quad p hNorm (hS L hL) hOne
    exact ⟨L,hL,by omega⟩
  · have hEq : R.card = 7 := by omega
    obtain ⟨hTriple,hCover⟩ := S.long_at_point_seven_saturated R e hRS hRe hR3 hEq
    have hxOut (i : Fin 3) : tr.paschCentral p i ∉ tr.outside := tr.privOut i (tr.privatePoint_mem i _)
    have hxNE (i : Fin 3) : tr.paschCentral p i ≠ e := fun h => hxOut i (h.symm ▸ heE)
    have has (i : Fin 3) : ∃ N ∈ R, tr.paschCentral p i ∈ N := hCover _ (hxNE i)
    choose q hqR hqX using has
    let M := R.filter fun N => 2 ≤ (N ∩ tr.outside).card
    have hM := tr.multiOutside_at_row_le_two M e
      (fun N hN => hRS (Finset.mem_filter.mp hN).1) (fun N hN => hRe N (Finset.mem_filter.mp hN).1) heE
      (fun N hN => (Finset.mem_filter.mp hN).2)
    have hi : ∃ i, q i ∉ M := by
      by_contra! hn
      have hinj : Function.Injective q := by
        intro i j h
        have heq := tr.pasch_centre_unique_private p hNorm (hRS (hqR i)) (hRe (q i) (hqR i)) heE
          i (hqX i) j (tr.privatePoint_mem j _) (h.symm ▸ hqX j)
        exact (tr.paschCentral_inj p heq).symm
      have hsub : Finset.univ.image q ⊆ M := by
        intro N hN
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hN
        exact hn i
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin] at hc
      omega
    obtain ⟨i,hi⟩ := hi
    have hqH : q i ∈ H := (Finset.mem_filter.mp (hqR i)).1
    have hqE : e ∈ q i ∩ tr.outside := Finset.mem_inter.mpr ⟨hRe (q i) (hqR i),heE⟩
    have hq1 : (q i ∩ tr.outside).card = 1 := by
      have hpos := Finset.card_pos.mpr (hE (q i) hqH)
      have hn : ¬ 2 ≤ (q i ∩ tr.outside).card := fun heq => hi (Finset.mem_filter.mpr ⟨hqR i,heq⟩)
      omega
    have hd := tr.oneExterior_triple_degree_le_boost H hS hE (q i) hqH (hTriple _ (hqR i))
      e (tr.paschCentral p i) (Finset.mem_inter.mp hqE).1 (hqX i) (hxNE i) (hUniq hq1 hqE)
      (tr.pasch_central_long_bound p hNorm H hH i)
    change (lineNeighbours H (q i)).card ≤ R.card - 1 + 3 at hd
    exact ⟨q i,hqH,by omega⟩

end EFLF3.Triangle
