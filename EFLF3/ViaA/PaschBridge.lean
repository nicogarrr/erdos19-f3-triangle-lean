module

public import EFLF3.ViaA.Bridge
public import EFLF3.ViaA.PaschLocal

@[expose] public section

namespace EFLF3.ViaA

open Finset

variable {S : LinearSpace} (tr : Triangle S)

/-- A private triple with exactly three colors is saturated: it has nine
exterior blockers, their colors are distinct, and every point of the triple
lies on three exterior lines. -/
theorem model_saturated_private_list
    {Z : Line} (hZ : Z ∈ tr.privateTriples) (palette : Finset (Fin 15))
    (hpalette : palette.card = 12) (c : Line → Fin 15)
    (hpal : ∀ L ∈ exteriorCoreLines tr, c L ∈ palette)
    (hsat : (palette \ (((exteriorCoreLines tr).filter fun L => (Z ∩ L).Nonempty).image c)).card = 3) :
    let hits := (exteriorCoreLines tr).filter fun L => (Z ∩ L).Nonempty
    hits.card = 9 ∧ (hits : Set Line).InjOn c ∧
      ∀ x ∈ Z, ((exteriorCoreLines tr).filter fun L => x ∈ L).card = 3 := by
  let prev := exteriorCoreLines tr
  let hits := prev.filter fun L => (Z ∩ L).Nonempty
  let atPt := fun x : Point => prev.filter fun L => x ∈ L
  have hZthree := (tr.mem_privateTriples.mp hZ).2.1
  have hpt (x : Point) (hx : x ∈ Z) : (atPt x).card ≤ 3 :=
    model_exterior_through_core_bound tr prev (exteriorCoreLines_subset tr)
      (fun _ => exteriorCoreLines_meets_outside tr) (privateTriple_is_core tr hZ x hx)
  have hcolors : hits.image c ⊆ palette := by
    intro k hk
    obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hk
    exact hpal L (Finset.mem_filter.mp hL).1
  change (palette \ hits.image c).card = 3 at hsat
  rw [Finset.card_sdiff_of_subset hcolors, hpalette] at hsat
  have h9 : (hits.image c).card = 9 := by
    have h := Finset.card_le_card hcolors
    rw [hpalette] at h
    omega
  have hcover : hits ⊆ Z.biUnion atPt := by
    intro L hL
    obtain ⟨hp, x, hx⟩ := Finset.mem_filter.mp hL
    obtain ⟨hxZ,hxL⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_biUnion.mpr ⟨x,hxZ,Finset.mem_filter.mpr ⟨hp,hxL⟩⟩
  have hu := Finset.card_biUnion_le_card_mul Z atPt 3 hpt
  rw [hZthree] at hu
  have hhi := (Finset.card_le_card hcover).trans hu
  have hlo : 9 ≤ hits.card := by rw [← h9]; exact Finset.card_image_le
  change hits.card = 9 ∧ (hits : Set Line).InjOn c ∧ _
  refine ⟨by omega, Finset.card_image_iff.mp (by omega), ?_⟩
  intro x hx
  change (atPt x).card = 3
  have hs : hits ⊆ atPt x ∪ (Z.erase x).biUnion atPt := by
    intro L hL
    obtain ⟨v,hv,hvL⟩ := Finset.mem_biUnion.mp (hcover hL)
    by_cases he : v = x
    · exact Finset.mem_union_left _ (he ▸ hvL)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,Finset.mem_erase.mpr ⟨he,hv⟩,hvL⟩)
  have hr := Finset.card_biUnion_le_card_mul (Z.erase x) atPt 3
    (fun v hv => hpt v (Finset.mem_erase.mp hv).2)
  rw [Finset.card_erase_of_mem hx,hZthree] at hr
  have ht := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have h3 := hpt x hx
  omega

/-- For a core point on three exterior lines, each line consumes exactly one
of the three exterior points. In particular, every blocker at a saturated
private triple is single-exterior. -/
theorem model_saturated_point_single_exterior {x : Point} (hx : x ∉ tr.outside)
    (hsat : ((exteriorCoreLines tr).filter fun L => x ∈ L).card = 3)
    {L : Line} (hL : L ∈ exteriorCoreLines tr) (hxL : x ∈ L) :
    (L ∩ tr.outside).card = 1 := by
  let s := (exteriorCoreLines tr).filter fun M => x ∈ M
  let k := fun M : Line => (M ∩ tr.outside).card
  have hs (M : Line) (hM : M ∈ s) := Finset.mem_filter.mp hM
  have hr : L ∈ s := Finset.mem_filter.mpr ⟨hL,hxL⟩
  have hd : (s : Set Line).PairwiseDisjoint (fun M => M ∩ tr.outside) := by
    intro M hM N hN hMN
    apply Finset.disjoint_left.mpr
    intro e heM heN
    obtain ⟨heM, heO⟩ := Finset.mem_inter.mp heM
    exact hMN (S.pair_unique (fun (h : e = x) => hx (h ▸ heO))
      (exteriorCoreLines_subset tr (hs M hM).1) (exteriorCoreLines_subset tr (hs N hN).1)
      heM (hs M hM).2 (Finset.mem_inter.mp heN).1 (hs N hN).2)
  have hcover : s.biUnion (fun M => M ∩ tr.outside) ⊆ tr.outside := by
    intro e he
    obtain ⟨M, _, h⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_inter.mp h).2
  have htop : ∑ M ∈ s, k M ≤ 3 := by
    simpa only [Finset.card_biUnion hd, tr.card_outside, k] using Finset.card_le_card hcover
  have hlow (M : Line) (hM : M ∈ s) : 1 ≤ k M :=
    Finset.card_pos.mpr (exteriorCoreLines_meets_outside tr (hs M hM).1)
  have hrest : (s.erase L).card ≤ ∑ M ∈ s.erase L, k M := by
    simpa using (Finset.sum_le_sum (fun M hM => hlow M (Finset.mem_of_mem_erase hM)) :
      (∑ _M ∈ s.erase L, 1) ≤ ∑ M ∈ s.erase L, k M)
  have hsplit := Finset.sum_erase_add _ k hr
  have hcard : s.card = 3 := hsat
  rw [Finset.card_erase_of_mem hr, hcard] at hrest
  have hone := hlow L hr
  change k L = 1
  omega

/-- Changing one exterior line to an anchor remains proper provided every
previously assigned line of that anchor color is disjoint from it. -/
theorem properOn_update_anchor {D : Finset Line} {c : Line → Fin 15}
    (hproper : ProperOn D c) (L : Line) (anchor : Fin 15)
    (hdisj : ∀ M ∈ D, M ≠ L → c M = anchor → Disjoint L M) :
    ProperOn D (Function.update c L anchor) := by
  intro X Y hX hY hXY hmeet
  by_cases hXL : X = L
  · subst X
    rw [Function.update_self, Function.update_of_ne hXY.symm]
    intro h
    obtain ⟨p,hp⟩ := hmeet
    obtain ⟨hpL,hpY⟩ := Finset.mem_inter.mp hp
    exact Finset.disjoint_left.mp (hdisj Y hY hXY.symm h.symm) hpL hpY
  by_cases hYL : Y = L
  · subst Y
    rw [Function.update_of_ne hXL,Function.update_self]
    intro h
    obtain ⟨p,hp⟩ := hmeet
    obtain ⟨hpX,hpL⟩ := Finset.mem_inter.mp hp
    exact Finset.disjoint_left.mp (hdisj X hX hXL h) hpL hpX
  · simpa only [Function.update_of_ne hXL,Function.update_of_ne hYL] using hproper hX hY hXY hmeet

/-- After exterior prep, any already-approved move to an anchor releases exactly
one color at a saturated target, and leaves the other private lists as large as before. -/
theorem model_lift_saturated_target
    {Z : Line} (hZ : Z ∈ tr.privateTriples) (palette : Finset (Fin 15))
    (hpalette : palette.card = 12) (c : Line → Fin 15)
    (hpal : ∀ L ∈ exteriorCoreLines tr, c L ∈ palette)
    (hsat : (palette \ (((exteriorCoreLines tr).filter fun L => (Z ∩ L).Nonempty).image c)).card = 3)
    {L : Line} (hL : L ∈ exteriorCoreLines tr) (hmeet : (Z ∩ L).Nonempty)
    (anchor : Fin 15) (ha : anchor ∉ palette) :
    (palette \ (((exteriorCoreLines tr).filter fun M => (Z ∩ M).Nonempty).image
      (Function.update c L anchor))).card = 4 := by
  have h := (model_saturated_private_list tr hZ palette hpalette c hpal hsat).2.1
  have hh : L ∈ (exteriorCoreLines tr).filter (fun M => (Z ∩ M).Nonempty) :=
    Finset.mem_filter.mpr ⟨hL,hmeet⟩
  have hfree := pasch_free_colour palette _ c L anchor hh (hpal L hL) ha
    (fun M hM hMc => h hM hh hMc)
  simpa [hsat] using hfree

end EFLF3.ViaA
