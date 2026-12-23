module

public import EFLF3.DenseRowGeometry
import Mathlib.Tactic

namespace EFLF3.Triangle

open scoped BigOperators

variable {S : LinearSpace} (tr : Triangle S)

@[expose] public def rowPalette {α : Type*} [DecidableEq α] (P : Finset α)
    (D : Finset Line) (pre : Line → α) (p : Point) : Finset α :=
  P \ ((rowCentres D p).image pre)

@[expose] public def rowLists {α : Type*} [DecidableEq α] (P : Finset α)
    (D : Finset Line) (pre : Line → α) (p : Point) (x : tr.rowFresh D p) : Finset α :=
  rowPalette P D pre p \ ((D.filter fun L => x.val ∈ L).image pre)

/-- Lines with three or more interior contacts are exactly the potential
five-omission exceptions for dense Hall. -/
@[expose] public def threeInteriorLines : Finset Line :=
  tr.exteriorCoreFamily.filter fun L => 3 ≤ (L ∩ tr.interior).card

private theorem coreExterior_contacts_le_three {L : Line} (hL : L ∈ tr.exteriorCoreFamily) :
    (L ∩ tr.interior).card ≤ 3 := by
  obtain ⟨hS,hE,_⟩ := tr.mem_exteriorCoreFamily.mp hL
  obtain ⟨x,hx⟩ := hE
  have hne (i : Fin 3) : L ≠ tr.anchorAt i := by
    intro he
    exact Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i) (he ▸ (Finset.mem_inter.mp hx).1)
      (Finset.mem_inter.mp hx).2
  have h4 := tr.other_line_card_le_four hS (hne 0) (hne 1) (hne 2)
  have hsplit := Finset.card_sdiff_add_card_inter L tr.outside
  have hpos := Finset.card_pos.mpr (show (L ∩ tr.outside).Nonempty from ⟨x,hx⟩)
  rw [← tr.inter_interior] at hsplit
  omega

/-- In a properly coloured exterior family, a colour available at `p` can
already occur on at most two exterior lines: they must use distinct other
exterior points. -/
private theorem mono_away_card_le_two (F : Finset Line) (p : Point) (hp : p ∈ tr.outside)
    (hExt : ∀ L ∈ F, (L ∩ tr.outside).Nonempty) (hAway : ∀ L ∈ F, p ∉ L)
    (hDis : (F : Set Line).PairwiseDisjoint id) : F.card ≤ 2 := by
  classical
  let W := tr.outside.erase p
  have hw : W.card = 2 := by rw [Finset.card_erase_of_mem hp, tr.card_outside]
  have hsel (L : F) : ∃ a ∈ W, a ∈ L.val := by
    obtain ⟨a,ha⟩ := hExt L.val L.property
    obtain ⟨haL,haE⟩ := Finset.mem_inter.mp ha
    exact ⟨a,Finset.mem_erase.mpr ⟨fun he => hAway L.val L.property (he ▸ haL),haE⟩,haL⟩
  choose a haW haL using hsel
  let f : F → W := fun L => ⟨a L,haW L⟩
  have hf : Function.Injective f := by
    intro L M he
    apply Subtype.ext
    by_contra hn
    have hex : a L = a M := congrArg Subtype.val he
    exact Finset.disjoint_left.mp (hDis L.property M.property hn) (haL L) (hex.symm ▸ haL M)
  simpa only [hw] using Finset.card_le_card_of_injective hf

public theorem rowPalette_card {α : Type*} [DecidableEq α] (P : Finset α) (D : Finset Line)
    (pre : Line → α) (p : Point) (hP : P.card = 12) (hPre : ∀ L ∈ D, pre L ∈ P)
    (hProper : ProperOn D pre) : (rowPalette P D pre p).card = 12 - (rowCentres D p).card := by
  have hsub : ((rowCentres D p).image pre) ⊆ P := by
    intro c hc
    obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hc
    exact hPre L (Finset.mem_filter.mp hL).1
  have hInj : Set.InjOn pre (rowCentres D p) := by
    intro L hL M hM hEq
    obtain ⟨hDL,hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hDM,hpM⟩ := Finset.mem_filter.mp hM
    exact Classical.byContradiction (fun hn => hProper L hDL M hDM hn
      ⟨p,Finset.mem_inter.mpr ⟨hpL,hpM⟩⟩ hEq)
  rw [rowPalette, Finset.card_sdiff_of_subset hsub, hP, Finset.card_image_of_injOn hInj]

public theorem rowLists_card_lower {α : Type*} [DecidableEq α] (P : Finset α) (D : Finset Line)
    (pre : Line → α) (p : Point) (hp : p ∈ tr.outside) (hD : D ⊆ tr.exteriorCoreFamily)
    (x : tr.rowFresh D p) : (rowPalette P D pre p).card - 2 ≤ (tr.rowLists P D pre p x).card := by
  classical
  let W := tr.outside.erase p
  let F := D.filter fun L => x.val ∈ L
  obtain ⟨hxI,hxNot⟩ := Finset.mem_sdiff.mp x.property
  have hAway (L : Line) (hL : L ∈ F) : p ∉ L := by
    intro hpL
    obtain ⟨hDL,hxL⟩ := Finset.mem_filter.mp hL
    exact hxNot (Finset.mem_biUnion.mpr ⟨L,Finset.mem_filter.mpr ⟨hDL,hpL⟩,Finset.mem_inter.mpr ⟨hxL,hxI⟩⟩)
  have hF (L : Line) (hL : L ∈ F) := tr.mem_exteriorCoreFamily.mp (hD (Finset.mem_filter.mp hL).1)
  have hTouch (L) (hL : L ∈ F) : (L ∩ W).Nonempty := by
    obtain ⟨a,ha⟩ := (hF L hL).2.1
    obtain ⟨haL,haE⟩ := Finset.mem_inter.mp ha
    exact ⟨a,Finset.mem_inter.mpr ⟨haL,Finset.mem_erase.mpr ⟨fun he => hAway L hL (he ▸ haL),haE⟩⟩⟩
  have hc := S.through_point_card_le_contacts F x.val W (fun L hL => (hF L hL).1)
    (fun L hL => (Finset.mem_filter.mp hL).2) (fun hx => tr.mem_interior.mp hxI (Finset.mem_of_mem_erase hx)) hTouch
  have hw : W.card = 2 := by rw [Finset.card_erase_of_mem hp, tr.card_outside]
  have hca : ((F.image pre) ∩ rowPalette P D pre p).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_image_le.trans (hc.trans_eq hw))
  change (rowPalette P D pre p).card - 2 ≤ (rowPalette P D pre p \ F.image pre).card
  rw [Finset.card_sdiff]
  omega

/-- Without restricting exterior quadruples, at most six leaves omit any available colour. -/
public theorem rowLists_omission_bound_general {α : Type*} [DecidableEq α] (P : Finset α) (D : Finset Line)
    (pre : Line → α) (p : Point) (hp : p ∈ tr.outside) (hD : D ⊆ tr.exteriorCoreFamily)
    (hProper : ProperOn D pre)
    (c : α) (hc : c ∈ rowPalette P D pre p) :
    (omittedAt (tr.rowLists P D pre p) c).card ≤ 6 := by
  classical
  let F := D.filter fun L => pre L = c
  have hF (L : Line) (hL : L ∈ F) := tr.mem_exteriorCoreFamily.mp (hD (Finset.mem_filter.mp hL).1)
  have hAway (L : Line) (hL : L ∈ F) : p ∉ L := by
    intro hpL
    obtain ⟨hd,hcol⟩ := Finset.mem_filter.mp hL
    exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_image.mpr ⟨L,Finset.mem_filter.mpr ⟨hd,hpL⟩,hcol⟩)
  have hDis : (F : Set Line).PairwiseDisjoint id := by
    intro L hL M hM hne
    change Disjoint L M
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨hLD,hLc⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMD,hMc⟩ := Finset.mem_filter.mp hM
    exact hProper L hLD M hMD hne ⟨x,Finset.mem_inter.mpr ⟨hx,hy⟩⟩ (hLc.trans hMc.symm)
  have hF2 := tr.mono_away_card_le_two F p hp (fun L hL => (hF L hL).2.1) hAway hDis
  let U := omittedAt (tr.rowLists P D pre p) c
  let e : (tr.rowFresh D p) ↪ Point := ⟨Subtype.val,Subtype.val_injective⟩
  let w (M : Line) := (M ∩ tr.interior).card
  have hsub : U.map e ⊆ F.biUnion fun M => M ∩ tr.interior := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    have hn := (Finset.mem_filter.mp ha).2
    have hblk : c ∈ (D.filter fun L => a.val ∈ L).image pre := by
      by_contra hNo
      exact hn (Finset.mem_sdiff.mpr ⟨hc,hNo⟩)
    obtain ⟨M,hM,hMc⟩ := Finset.mem_image.mp hblk
    obtain ⟨hMD,haM⟩ := Finset.mem_filter.mp hM
    exact Finset.mem_biUnion.mpr ⟨M,Finset.mem_filter.mpr ⟨hMD,hMc⟩,
      Finset.mem_inter.mpr ⟨haM,(Finset.mem_sdiff.mp a.property).1⟩⟩
  have hU : U.card ≤ ∑ M ∈ F, w M := by
    rw [← Finset.card_map e]
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum : (∑ M ∈ F, w M) ≤ 3 * F.card := by
    calc
      _ ≤ ∑ _ ∈ F, 3 := Finset.sum_le_sum (fun M hM => tr.coreExterior_contacts_le_three (hD (Finset.mem_filter.mp hM).1))
      _ = _ := by simp [Nat.mul_comm]
  change U.card ≤ 6
  omega

/-- A colour available at this row can be absent from at most five of its
lists. It can be absent from five only if it is the colour of one of the
three-interior lines. -/
public theorem rowLists_omission_bound {α : Type*} [DecidableEq α] (P : Finset α) (D : Finset Line)
    (pre : Line → α) (p : Point) (hp : p ∈ tr.outside) (hD : D ⊆ tr.exteriorCoreFamily)
    (hProper : ProperOn D pre) (hBig : tr.threeInteriorLines.card ≤ 1)
    (c : α) (hc : c ∈ rowPalette P D pre p) :
    (omittedAt (tr.rowLists P D pre p) c).card ≤ 5 ∧
      (4 < (omittedAt (tr.rowLists P D pre p) c).card → ∃ M ∈ tr.threeInteriorLines, pre M = c) := by
  classical
  let F := D.filter fun L => pre L = c
  have hF (L : Line) (hL : L ∈ F) := tr.mem_exteriorCoreFamily.mp (hD (Finset.mem_filter.mp hL).1)
  have hAway (L : Line) (hL : L ∈ F) : p ∉ L := by
    intro hpL
    obtain ⟨hd,hcol⟩ := Finset.mem_filter.mp hL
    exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_image.mpr ⟨L,Finset.mem_filter.mpr ⟨hd,hpL⟩,hcol⟩)
  have hDis : (F : Set Line).PairwiseDisjoint id := by
    intro L hL M hM hne
    change Disjoint L M
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨hLD,hLc⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMD,hMc⟩ := Finset.mem_filter.mp hM
    exact hProper L hLD M hMD hne ⟨x,Finset.mem_inter.mpr ⟨hx,hy⟩⟩ (hLc.trans hMc.symm)
  have hF2 := tr.mono_away_card_le_two F p hp (fun L hL => (hF L hL).2.1) hAway hDis
  let B := F.filter fun L => 3 ≤ (L ∩ tr.interior).card
  have hB1 : B.card ≤ 1 := (Finset.card_le_card (show B ⊆ tr.threeInteriorLines from by
    intro M hM
    obtain ⟨hM,hc⟩ := Finset.mem_filter.mp hM
    exact Finset.mem_filter.mpr ⟨hD (Finset.mem_filter.mp hM).1,hc⟩)).trans hBig
  let U := omittedAt (tr.rowLists P D pre p) c
  let e : (tr.rowFresh D p) ↪ Point := ⟨Subtype.val,Subtype.val_injective⟩
  let w (M : Line) := (M ∩ tr.interior).card
  have hsub : U.map e ⊆ F.biUnion fun M => M ∩ tr.interior := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    have hn := (Finset.mem_filter.mp ha).2
    have hblk : c ∈ (D.filter fun L => a.val ∈ L).image pre := by
      by_contra hNo
      exact hn (Finset.mem_sdiff.mpr ⟨hc,hNo⟩)
    obtain ⟨M,hM,hMc⟩ := Finset.mem_image.mp hblk
    obtain ⟨hMD,haM⟩ := Finset.mem_filter.mp hM
    exact Finset.mem_biUnion.mpr ⟨M,Finset.mem_filter.mpr ⟨hMD,hMc⟩,
      Finset.mem_inter.mpr ⟨haM,(Finset.mem_sdiff.mp a.property).1⟩⟩
  have hU : U.card ≤ ∑ M ∈ F, w M := by
    rw [← Finset.card_map e]
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hSpent : U.card ≤ 2 * F.card + B.card := by
    have hbound (M : Line) (hM : M ∈ F) : w M ≤ 2 + (if M ∈ B then 1 else 0) := by
      by_cases hb : M ∈ B
      · have hc := tr.coreExterior_contacts_le_three (hD (Finset.mem_filter.mp hM).1)
        change w M ≤ 3 at hc
        simp only [hb, ite_true]
        exact hc
      · have hn : ¬ 3 ≤ w M := fun hh => hb (Finset.mem_filter.mpr ⟨hM,hh⟩)
        simp only [hb, ite_false]
        omega
    refine hU.trans ((Finset.sum_le_sum hbound).trans ?_)
    rw [Finset.sum_add_distrib]
    have hb : (∑ M ∈ F, if M ∈ B then (1 : ℕ) else 0) = B.card := by
      rw [← Finset.sum_filter]
      have he : (F.filter fun M => M ∈ B) = B := by
        ext M
        simp [B]
      simp [he]
    rw [hb]
    simp [Nat.mul_comm]
  change U.card ≤ 5 ∧ (4 < U.card → _)
  refine ⟨by omega, ?_⟩
  intro hEx
  have hBpos : B.Nonempty := Finset.card_pos.mp (by change 4 < U.card at hEx; omega)
  obtain ⟨M,hM⟩ := hBpos
  obtain ⟨hf, hw⟩ := Finset.mem_filter.mp hM
  obtain ⟨hd,hc⟩ := Finset.mem_filter.mp hf
  exact ⟨M,Finset.mem_filter.mpr ⟨hD hd,hw⟩,hc⟩

/-- Hall on a geometric dense exterior row, retaining up to three fixed pairs
and admitting at most one three-interior exterior line in the whole family. -/
public theorem dense_geometric_row_hall {α : Type*} [DecidableEq α] (P : Finset α) (D : Finset Line)
    (pre : Line → α) (p : Point) (hp : p ∈ tr.outside) (hD : D ⊆ tr.exteriorCoreFamily)
    (hProper : ProperOn D pre) (hPre : ∀ L ∈ D, pre L ∈ P) (hP : P.card = 12)
    (hPair : ((rowCentres D p).filter fun L => L.card = 2).card ≤ 3)
    (hBig : tr.threeInteriorLines.card ≤ 1) :
    ∃ f : tr.rowFresh D p → α, Function.Injective f ∧ ∀ i, f i ∈ tr.rowLists P D pre p i := by
  obtain ⟨hGK,hK,hSmall⟩ := tr.dense_row_counts D hD p hp 3 hPair
  have hPal := rowPalette_card P D pre p hP hPre hProper
  apply dense_row_completion_numeric (rowPalette P D pre p) (tr.rowLists P D pre p)
    (tr.rowSpanned D p).card (rowCentres D p).card 3 hGK hK (by decide)
    (by rw [Fintype.card_coe, tr.card_rowFresh]) hPal
    (fun _ => Finset.sdiff_subset) (fun i => hPal ▸ tr.rowLists_card_lower P D pre p hp hD i) hSmall
  · exact fun c hc => (tr.rowLists_omission_bound P D pre p hp hD hProper hBig c hc).1
  · intro a ha b hb h5a h5b
    obtain ⟨M,hM,hcM⟩ := (tr.rowLists_omission_bound P D pre p hp hD hProper hBig a ha).2 h5a
    obtain ⟨N,hN,hcN⟩ := (tr.rowLists_omission_bound P D pre p hp hD hProper hBig b hb).2 h5b
    have he := Finset.card_le_one.mp hBig M hM N hN
    exact hcM.symm.trans (he ▸ hcN)

end EFLF3.Triangle
