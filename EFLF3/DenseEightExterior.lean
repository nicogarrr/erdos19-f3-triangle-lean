module

public import EFLF3.DenseEightReserveGeometry
import Mathlib.Tactic

namespace EFLF3.Triangle

variable {S : LinearSpace} (tr : Triangle S)

@[expose] public noncomputable def eightReserveFamily (p : CoreAction) (row : Fin 3 → Fin 3 → Fin 3) : Finset Line :=
  (tr.nineReserveTags p).image fun t => tr.eightReserveLine p row t.1 t.2

private theorem eightReserve_spec (p : CoreAction) (row : Fin 3 → Fin 3 → Fin 3) (r i : Fin 3) :
    tr.eightReserveLine p row r i ∈ S.lines ∧
    tr.privatePoint i (reserveLabel p r i) ∈ tr.eightReserveLine p row r i ∧
    tr.exteriorPoint (row r i) ∈ tr.eightReserveLine p row r i := by
  have hn : tr.privatePoint i (reserveLabel p r i) ∉ tr.outside :=
    Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i)
      (tr.privatePart_subset_anchorAt i (tr.privatePoint_mem i _))
  exact tr.rowLine_spec hn (row r i)

private theorem eightReserve_sub_exteriorCore (p : CoreAction) (row : Fin 3 → Fin 3 → Fin 3) :
    tr.eightReserveFamily p row ⊆ tr.exteriorCoreFamily := by
  intro L hL
  obtain ⟨⟨r,i⟩,_,rfl⟩ := Finset.mem_image.mp hL
  obtain ⟨hs,hx,hi⟩ := tr.eightReserve_spec p row r i
  have hxi : tr.privatePoint i (reserveLabel p r i) ∈ tr.interior := tr.mem_interior.mpr
    (Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i)
      (tr.privatePart_subset_anchorAt i (tr.privatePoint_mem i _)))
  exact tr.mem_exteriorCoreFamily.mpr ⟨hs,⟨_,Finset.mem_inter.mpr ⟨hi,tr.exteriorPoint_mem (row r i)⟩⟩,
    ⟨_,Finset.mem_inter.mpr ⟨hx,hxi⟩⟩⟩

private theorem eightReserve_row_bound (p : CoreAction) (row : Fin 3 → Fin 3 → Fin 3)
    (hRow : ∀ r : Fin 3, Function.Injective (row r)) (i : Fin 3) :
    ((tr.eightReserveFamily p row).filter fun L => tr.exteriorPoint i ∈ L).card ≤ 3 := by
  classical
  let R := (tr.eightReserveFamily p row).filter fun L => tr.exteriorPoint i ∈ L
  have hex (L : R) : ∃ t : Fin 3 × Fin 3,
      tr.eightReserveLine p row t.1 t.2 = L.val ∧ row t.1 t.2 = i := by
    obtain ⟨hL,hi⟩ := Finset.mem_filter.mp L.property
    obtain ⟨⟨r,j⟩,hj,hEq⟩ := Finset.mem_image.mp hL
    have hEl := (tr.mem_nineReserveTags p (r,j)).mp hj
    have hn : tr.privatePoint j (reserveLabel p r j) ∉ tr.outside :=
      Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside j)
        (tr.privatePart_subset_anchorAt j (tr.privatePoint_mem j _))
    have hiL : tr.exteriorPoint i ∈ tr.eightReserveLine p row r j := hEq.symm ▸ hi
    have he := tr.rowLine_exterior_unique hn hEl (row r j) hiL (tr.exteriorPoint_mem i)
    exact ⟨(r,j),hEq,tr.exteriorPoint_injective he.symm⟩
  choose tag hLine hRowI using hex
  let f (L : R) := (tag L).1
  have hf : Function.Injective f := by
    intro L M h
    change (tag L).1 = (tag M).1 at h
    have he : row (tag L).1 (tag L).2 = row (tag L).1 (tag M).2 := by rw [hRowI L, h, hRowI M]
    have hTags : tag L = tag M := Prod.ext h (hRow (tag L).1 he)
    exact Subtype.ext ((hLine L).symm.trans (hTags ▸ hLine M))
  have hc := Fintype.card_le_of_injective f hf
  rwa [Fintype.card_coe, Fintype.card_fin] at hc

set_option maxHeartbeats 1200000 in
/-- Complete the first exterior stage for `T=8`: simultaneous valid reserves
and a proper colouring on every remaining long line touching the interior.
Only the unfixed genuine pairs remain before the exterior phase is complete. -/
public theorem eight_initial_exterior_colour {α : Type*} [DecidableEq α]
    (p : CoreAction) (hNorm : tr.privateCore = (denseRepresentative 4).image (actCore p))
    (row : Fin 3 → Fin 3 → Fin 3) (hRow : ∀ r : Fin 3, Function.Injective (row r))
    (hGood : ∀ r i, tr.allRowsSeparate (tr.privatePoint i (reserveLabel p r i)) →
      tr.reserveGood (tr.privatePoint i (reserveLabel p r i)) (row r i))
    (P : Finset α) (hP : P.card = 12)
    (reserveColour : Fin 3 ↪ α) (hResP : ∀ r, reserveColour r ∈ P) :
    ∃ f : Line → α, ProperOn (tr.eightReserveFamily p row ∪ tr.exteriorCoreLong) f ∧
      (∀ L ∈ tr.eightReserveFamily p row ∪ tr.exteriorCoreLong, f L ∈ P) ∧
      ∀ r i, tr.allRowsSeparate (tr.privatePoint i (reserveLabel p r i)) →
        f (tr.eightReserveLine p row r i) = reserveColour r := by
  classical
  let R := tr.eightReserveFamily p row
  let F := tr.exteriorCoreLong \ R
  let used := Finset.univ.map reserveColour
  have hUsed : used ⊆ P := by
    intro c hc
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hc
    exact hResP r
  have hUsed3 : used.card = 3 := by simp [used]
  have hPal9 : (P \ used).card = 9 := by rw [Finset.card_sdiff_of_subset hUsed, hUsed3, hP]
  have hF : F ⊆ tr.exteriorCoreLong := Finset.sdiff_subset
  obtain ⟨base,hbase,hbaseP⟩ := tr.eight_precolour_longs p hNorm F hF (P \ used) (by omega)
  have hex (L : R) : ∃ t ∈ tr.nineReserveTags p, tr.eightReserveLine p row t.1 t.2 = L.val :=
    Finset.mem_image.mp L.property
  choose tag hTag hLine using hex
  let f : Line → α := fun L => if h : L ∈ R then reserveColour (tag ⟨L,h⟩).1 else base L
  have hF' (L) (hL : L ∈ F) : f L = base L := by
    unfold f
    split
    · rename_i h
      exact ((Finset.mem_sdiff.mp hL).2 h).elim
    · rfl
  have hR' (L) (hL : L ∈ R) : f L = reserveColour (tag ⟨L,hL⟩).1 := by
    unfold f
    split
    · rfl
    · contradiction
  have hRcol (r i : Fin 3) (h : tr.allRowsSeparate (tr.privatePoint i (reserveLabel p r i))) :
      f (tr.eightReserveLine p row r i) = reserveColour r := by
    have hm : tr.eightReserveLine p row r i ∈ R := by
      change tr.eightReserveLine p row r i ∈ (tr.nineReserveTags p).image
        (fun t : Fin 3 × Fin 3 => tr.eightReserveLine p row t.1 t.2)
      exact Finset.mem_image.mpr ⟨(r,i), (tr.mem_nineReserveTags p (r,i)).mpr h, rfl⟩
    rw [hR' _ hm]
    have he : tr.eightReserveLine p row (tag ⟨_,hm⟩).1 (tag ⟨_,hm⟩).2 = tr.eightReserveLine p row r i :=
      hLine ⟨tr.eightReserveLine p row r i,hm⟩
    have hTagEl := (tr.mem_nineReserveTags p _).mp (hTag ⟨tr.eightReserveLine p row r i,hm⟩)
    have hti := tr.eightReserveLine_inj_on p row hGood hTagEl he
    have ht : tag ⟨tr.eightReserveLine p row r i,hm⟩ = (r,i) := Prod.ext hti.1 hti.2
    rw [ht]
  have hCover : R ∪ tr.exteriorCoreLong = R ∪ F := by
    ext L
    simp only [Finset.mem_union, Finset.mem_sdiff, F]
    tauto
  change ∃ f : Line → α, ProperOn (R ∪ tr.exteriorCoreLong) f ∧
    (∀ L ∈ R ∪ tr.exteriorCoreLong, f L ∈ P) ∧ _
  rw [hCover]
  refine ⟨f, ?_, ?_, hRcol⟩
  · intro L hL M hM hne hI
    rcases Finset.mem_union.mp hL with hLR | hLF <;> rcases Finset.mem_union.mp hM with hMR | hMF
    · rw [hR' _ hLR, hR' _ hMR]
      intro he
      let t := tag ⟨L,hLR⟩
      let u := tag ⟨M,hMR⟩
      have hsame := reserveColour.injective he
      change t.1 = u.1 at hsame
      have htL : tr.eightReserveLine p row t.1 t.2 = L := hLine ⟨L,hLR⟩
      have huM : tr.eightReserveLine p row u.1 u.2 = M := hLine ⟨M,hMR⟩
      have hdif : t.2 ≠ u.2 := by
        intro he2
        have he : t = u := Prod.ext hsame he2
        exact hne (htL.symm.trans ((congrArg (fun w : Fin 3 × Fin 3 => tr.eightReserveLine p row w.1 w.2) he).trans huM))
      have htl := (tr.mem_nineReserveTags p t).mp (hTag ⟨L,hLR⟩)
      have hur := (tr.mem_nineReserveTags p u).mp (hTag ⟨M,hMR⟩)
      have hdis := tr.distinct_rows_good_disjoint t.2 u.2 (reserveLabel p t.1 t.2) (reserveLabel p t.1 u.2)
        (row t.1 t.2) (row t.1 u.2) hdif (fun h => hdif (hRow t.1 h)) htl (hsame.symm ▸ hur)
        (hGood _ _ htl) (hGood _ _ (hsame.symm ▸ hur))
      obtain ⟨x,hx⟩ := hI
      obtain ⟨hxL,hxM⟩ := Finset.mem_inter.mp hx
      have hu : x ∈ tr.eightReserveLine p row t.1 u.2 := by
        rw [hsame, huM]
        exact hxM
      have hxLt : x ∈ tr.eightReserveLine p row t.1 t.2 := htL.symm ▸ hxL
      exact Finset.disjoint_left.mp hdis hxLt hu
    · rw [hR' _ hLR, hF' _ hMF]
      intro he
      exact (Finset.mem_sdiff.mp (hbaseP M hMF)).2
        (he ▸ Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    · rw [hF' _ hLF, hR' _ hMR]
      intro he
      exact (Finset.mem_sdiff.mp (hbaseP L hLF)).2
        (he.symm ▸ Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    · rw [hF' _ hLF, hF' _ hMF]
      exact hbase L hLF M hMF hne hI
  · intro L hL
    rcases Finset.mem_union.mp hL with hR | hF
    · rw [hR' _ hR]; exact hResP _
    · rw [hF' _ hF]; exact (Finset.mem_sdiff.mp (hbaseP L hF)).1


/-- All core-touching exterior lines can be coloured with twelve colours,
while keeping the prescriptions required by the eight-core private phase. -/
public theorem eight_colour_exterior {α : Type*} [DecidableEq α]
    (p : CoreAction) (hNorm : tr.privateCore = (denseRepresentative 4).image (actCore p))
    (row : Fin 3 → Fin 3 → Fin 3) (hRow : ∀ r : Fin 3, Function.Injective (row r))
    (hGood : ∀ r i, tr.allRowsSeparate (tr.privatePoint i (reserveLabel p r i)) →
      tr.reserveGood (tr.privatePoint i (reserveLabel p r i)) (row r i))
    (P : Finset α) (hP : P.card = 12)
    (reserveColour : Fin 3 ↪ α) (hResP : ∀ r, reserveColour r ∈ P) :
    ∃ f : Line → α, ProperOn tr.exteriorCoreFamily f ∧
      (∀ L ∈ tr.exteriorCoreFamily, f L ∈ P) ∧
      ∀ r i, tr.allRowsSeparate (tr.privatePoint i (reserveLabel p r i)) →
        tr.eightReserveLine p row r i ∈ tr.exteriorCoreFamily ∧
          f (tr.eightReserveLine p row r i) = reserveColour r := by
  classical
  let D := tr.eightReserveFamily p row ∪ tr.exteriorCoreLong
  have hLong : tr.exteriorCoreLong ⊆ D := Finset.subset_union_right
  have hD : D ⊆ tr.exteriorCoreFamily := Finset.union_subset (tr.eightReserve_sub_exteriorCore p row)
    (fun L hL => (tr.exteriorCoreLong_iff.mp hL).1)
  have hPair i : ((rowCentres D (tr.exteriorPoint i)).filter fun L => L.card = 2).card ≤ 3 := by
    apply le_trans (Finset.card_le_card (t := (tr.eightReserveFamily p row).filter fun L => tr.exteriorPoint i ∈ L) ?_)
      (tr.eightReserve_row_bound p row hRow i)
    intro L hL
    obtain ⟨hRow,h2⟩ := Finset.mem_filter.mp hL
    obtain ⟨hDL,hi⟩ := Finset.mem_filter.mp hRow
    apply Finset.mem_filter.mpr
    refine ⟨?_, hi⟩
    rcases Finset.mem_union.mp hDL with hR | hLongL
    · exact hR
    · have h3 := (tr.exteriorCoreLong_iff.mp hLongL).2
      omega
  have hBig : tr.threeInteriorLines.card ≤ 1 := tr.eight_threeInteriorLines_le_one p hNorm
  obtain ⟨pre,hPre,hInP,hFixed⟩ := tr.eight_initial_exterior_colour p hNorm row hRow hGood P hP reserveColour hResP
  obtain ⟨f,hf,hfP,hKeep⟩ := tr.complete_dense_exterior P hP D hD hLong pre hPre hInP hPair hBig
  refine ⟨f,hf,hfP,?_⟩
  intro r i hEligible
  have hR : tr.eightReserveLine p row r i ∈ tr.eightReserveFamily p row :=
    Finset.mem_image.mpr ⟨(r,i),(tr.mem_nineReserveTags p (r,i)).mpr hEligible,rfl⟩
  have hRD : tr.eightReserveLine p row r i ∈ D := Finset.mem_union_left _ hR
  exact ⟨hD hRD,(hKeep _ hRD).trans (hFixed r i hEligible)⟩


open scoped BigOperators

set_option maxHeartbeats 2000000 in
/-- Strengthened private lists after the exterior colouring of the eight-core.
The hypothesis about the already coloured family precisely records the three
reserve prescriptions; other exterior colours are unconstrained here. -/
public theorem eight_private_list_bound {α : Type*} [DecidableEq α]
    (p : CoreAction) (row : Fin 3 → Fin 3 → Fin 3)
    (hGood : ∀ r i, tr.allRowsSeparate (tr.privatePoint i (reserveLabel p r i)) →
      tr.reserveGood (tr.privatePoint i (reserveLabel p r i)) (row r i)) (P : Finset α) (hP : 12 ≤ P.card)
    (D : Finset Line) (hD : D ⊆ S.lines) (hExterior : ∀ L ∈ D, (L ∩ tr.outside).Nonempty)
    (pre : Line → α) (reserveColour : Fin 3 → α)
    (hRes : ∀ r i, tr.allRowsSeparate (tr.privatePoint i (reserveLabel p r i)) →
      tr.eightReserveLine p row r i ∈ D ∧ pre (tr.eightReserveLine p row r i) = reserveColour r)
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
      have hIn (i : Fin 3) (hh : coord q i = reserveLabel p r i) (hd : tr.eightReserveLine p row r i ∈ D) :
          tr.eightReserveLine p row r i ∈ U := by
        apply Finset.mem_filter.mpr
        refine ⟨hd, ⟨tr.privatePoint i (coord q i), Finset.mem_inter.mpr ⟨tr.point_mem_coreLine q i, ?_⟩⟩⟩
        have hx := hxOut (tr.privatePoint i (coord q i)) (tr.point_mem_coreLine q i)
        have hq := (tr.rowLine_spec hx (row r i)).2.1
        rw [hh] at hq
        exact hh.symm ▸ hq
      have hu := hIn i hiEq hri
      have hv := hIn j hjEq hrj
      have hne : tr.eightReserveLine p row r i ≠ tr.eightReserveLine p row r j :=
        fun he => by
          have hh := tr.eightReserveLine_inj_on p row hGood (hiEq ▸ hs i) he
          exact hij hh.2
      have heq : pre (tr.eightReserveLine p row r i) = pre (tr.eightReserveLine p row r j) := hci.trans hcj.symm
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


/-- The full eight-core exterior and private-triple phases, on twelve colours. -/
public theorem eight_colour_exterior_and_private {α : Type*} [DecidableEq α] (enc : α ↪ ℤ)
    (hT : tr.T = 8) (P : Finset α) (hP : P.card = 12)
    (reserveColour : Fin 3 ↪ α) (hResP : ∀ r, reserveColour r ∈ P) :
    ∃ f : Line → α, ProperOn (tr.exteriorCoreFamily ∪ tr.privateTriples) f ∧
      ∀ L ∈ tr.exteriorCoreFamily ∪ tr.privateTriples, f L ∈ P := by
  classical
  obtain ⟨p,hNorm⟩ := tr.eight_normal_form hT
  have hw (r : Fin 3) := tr.eight_reserve_choice p hNorm r
  choose row hRow hGood using hw
  obtain ⟨pre,hPre,hInP,hRes⟩ := tr.eight_colour_exterior p hNorm row hRow hGood P hP reserveColour hResP
  have hDis : Disjoint tr.exteriorCoreFamily tr.privateTriples := by
    rw [Finset.disjoint_left]
    intro L hDL hPL
    obtain ⟨a,rfl⟩ := tr.exists_coreLine L hPL
    obtain ⟨x,hx⟩ := (tr.mem_exteriorCoreFamily.mp hDL).2.1
    obtain ⟨i,rfl⟩ := tr.mem_coreLine.mp (Finset.mem_inter.mp hx).1
    exact Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i)
      (tr.privatePart_subset_anchorAt i (tr.privatePoint_mem i _)) (Finset.mem_inter.mp hx).2
  obtain ⟨f,hf,hKeep,hfP⟩ := tr.extend_dense_private_colour enc 4 p hNorm P tr.exteriorCoreFamily pre hPre hDis
    (fun a => by
      rw [tr.denseGeometricEquiv_apply_val]
      have hm : a.val ∈ modularCore := Finset.mem_of_mem_erase a.property
      have hBound := tr.eight_private_list_bound p row hGood P hP.ge tr.exteriorCoreFamily
        (fun _ hL => (tr.mem_exteriorCoreFamily.mp hL).1) (fun _ hL => (tr.mem_exteriorCoreFamily.mp hL).2.1)
        pre reserveColour hRes a.val hm
      simpa [denseListSize] using hBound)
  refine ⟨f,hf,?_⟩
  intro L hL
  rcases Finset.mem_union.mp hL with hE | hPL
  · rw [hKeep L hE]; exact hInP L hE
  · exact hfP L hPL

end EFLF3.Triangle
