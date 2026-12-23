module

public import EFLF3.ViaA.ExteriorPairs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace EFLF3.ViaA

open Finset

noncomputable section

variable {S : LinearSpace} (tr : Triangle S)

/-- Exterior greedy order: multi-exterior first, single-exterior quads second,
and single-exterior triples last. -/
def exteriorPriority (L : Line) : ℕ :=
  if 2 ≤ (L ∩ tr.outside).card then 0 else if L.card = 4 then 1 else 2

private theorem exterior_long_card {L : Line} (hL : L ∈ exteriorCoreLong tr) :
    3 ≤ L.card ∧ L.card ≤ 4 := by
  obtain ⟨hS, hlower, ⟨e, he⟩, _⟩ := Finset.mem_filter.mp hL
  have heE := (Finset.mem_sdiff.mp (Finset.mem_inter.mp he).2).2
  have heL := (Finset.mem_inter.mp he).1
  have hA : L ≠ tr.A := fun h => heE (Finset.mem_union_left _ (Finset.mem_union_left _ (h ▸ heL)))
  have hB : L ≠ tr.B := fun h => heE (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ heL)))
  have hC : L ≠ tr.C := fun h => heE (Finset.mem_union_right _ (h ▸ heL))
  exact ⟨hlower,tr.other_line_card_le_four hS hA hB hC⟩

private theorem multi_exteriors_at_most_three (f : Finset Line) (hf : f ⊆ S.lines)
    (hmulti : ∀ L ∈ f, 2 ≤ (L ∩ tr.outside).card) : f.card ≤ 3 := by
  classical
  let g : Line → Line := fun L => if h : 2 ≤ (L ∩ tr.outside).card then
    (Finset.exists_subset_card_eq h).choose else ∅
  have hg (L : Line) (hL : L ∈ f) : g L ⊆ L ∩ tr.outside ∧ (g L).card = 2 := by
    simp only [g, dite_eq_left (hmulti L hL)]
    exact (Finset.exists_subset_card_eq (hmulti L hL)).choose_spec
  have hi : (f : Set Line).InjOn g := by
    intro L hL M hM he
    obtain ⟨x,y,hne,hxy⟩ := Finset.card_eq_two.mp (hg L hL).2
    have hs1 : ({x,y} : Finset Point) ⊆ L ∩ tr.outside := hxy ▸ (hg L hL).1
    have hs2 : ({x,y} : Finset Point) ⊆ M ∩ tr.outside := (he ▸ hxy) ▸ (hg M hM).1
    have hmemx : x ∈ ({x,y} : Finset Point) := by simp
    have hmemy : y ∈ ({x,y} : Finset Point) := by simp
    exact S.pair_unique hne (hf hL) (hf hM) (Finset.mem_inter.mp (hs1 hmemx)).1
      (Finset.mem_inter.mp (hs1 hmemy)).1 (Finset.mem_inter.mp (hs2 hmemx)).1
      (Finset.mem_inter.mp (hs2 hmemy)).1
  rw [← Finset.card_image_of_injOn hi]
  have hsub : f.image g ⊆ tr.outside.powersetCard 2 := by
    intro A hA
    obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hA
    exact Finset.mem_powersetCard.mpr ⟨(hg L hL).1.trans Finset.inter_subset_right, (hg L hL).2⟩
  simpa [Finset.card_powersetCard, tr.card_outside] using Finset.card_le_card hsub

/-- The manuscript's local degree bound in the long-line greedy order. -/
theorem model_exterior_long_degree (previous : Finset Line) (hprev : previous ⊆ exteriorCoreLong tr)
    {L : Line} (hL : L ∈ exteriorCoreLong tr) (hLn : L ∉ previous)
    (horder : ∀ M ∈ previous, exteriorPriority tr M ≤ exteriorPriority tr L) :
    (previous.filter fun M => (L ∩ M).Nonempty).card ≤ 10 := by
  classical
  have hS : previous ⊆ S.lines := hprev.trans (Finset.filter_subset _ _)
  have hLS := (Finset.mem_filter.mp hL).1
  have hLrange := exterior_long_card tr hL
  have hext := (Finset.mem_filter.mp hL).2.2.1
  by_cases hmulti : 2 ≤ (L ∩ tr.outside).card
  · have hb := multi_exteriors_at_most_three tr previous hS (by
        intro M hM
        have ho := horder M hM
        by_contra hMlow
        simp [exteriorPriority, hmulti, hMlow] at ho
        split at ho <;> omega)
    exact (Finset.card_filter_le _ _).trans (hb.trans (by decide))
  obtain ⟨p,hp⟩ := hext
  obtain ⟨hpL,hpE⟩ := Finset.mem_inter.mp hp
  have hone : (L ∩ tr.outside).card ≤ 1 := by omega
  have hcore (x : Point) (hx : x ∈ L.erase p) : x ∉ tr.outside := by
    obtain ⟨hxne,hxL⟩ := Finset.mem_erase.mp hx
    intro hxE
    exact hxne ((Finset.card_le_one_iff.mp hone) (Finset.mem_inter.mpr ⟨hxL,hxE⟩) hp)
  let through := previous.filter fun M => p ∈ M
  let m := through.filter fun M => 2 ≤ (M ∩ tr.outside).card
  have htp : through ⊆ previous := Finset.filter_subset _ _
  have hmt : m ⊆ through := Finset.filter_subset _ _
  have hth (M : Line) (hM : M ∈ through) : p ∈ M := (Finset.mem_filter.mp hM).2
  have hms (M : Line) (hM : M ∈ through) : M ∈ S.lines := hS (htp hM)
  have hcap (M : Line) (hM : M ∈ through) : (M.erase p) ⊆ Finset.univ \ L := by
    intro x hx
    obtain ⟨hxne,hxM⟩ := Finset.mem_erase.mp hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxL => hLn ?_⟩
    have h := S.pair_unique hxne hLS (hms M hM) hxL hpL hxM (hth M hM)
    exact h ▸ htp hM
  have hth2 (M : Line) (hM : M ∈ through) : 2 ≤ (M.erase p).card := by
    have h := (Finset.mem_filter.mp (hprev (htp hM))).2.1
    rw [Finset.card_erase_of_mem (hth M hM)]
    omega
  have hsize : (Finset.univ \ L : Finset Point).card = 15 - L.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hnear (x : Point) (hx : x ∈ L.erase p) :
      (previous.filter fun M => x ∈ M).card ≤ 2 := by
    have hbound := previous_lines_at_leaf id (previous.filter fun M => x ∈ M) p x tr.outside
      (model_pairLinear ((Finset.filter_subset _ _).trans hS))
      (fun M hM => (Finset.mem_filter.mp hM).2) (by
        intro M hM hpM
        obtain ⟨hxne,hxL⟩ := Finset.mem_erase.mp hx
        obtain ⟨hMp,hxM⟩ := Finset.mem_filter.mp hM
        have h := S.pair_unique hxne hLS (hS hMp) hxL hpL hxM hpM
        exact hLn (h ▸ hMp)) (hcore x hx)
      (fun M hM => (Finset.mem_filter.mp (hprev (Finset.mem_filter.mp hM).1)).2.2.1)
    rwa [Finset.card_erase_of_mem hpE, tr.card_outside] at hbound
  have htotal : (previous.filter fun M => (L ∩ M).Nonempty).card ≤
      through.card + (L.card - 1) * 2 := by
    have hsub : (previous.filter fun M => (L ∩ M).Nonempty) ⊆
        through ∪ (L.erase p).biUnion (fun x => previous.filter fun M => x ∈ M) := by
      intro M hM
      obtain ⟨hm, x, hx⟩ := Finset.mem_filter.mp hM
      obtain ⟨hxL,hxM⟩ := Finset.mem_inter.mp hx
      by_cases hxp : x = p
      · subst x
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,hxM⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨x, Finset.mem_erase.mpr ⟨hxp,hxL⟩, Finset.mem_filter.mpr ⟨hm,hxM⟩⟩)
    have hs := Finset.card_biUnion_le_card_mul (L.erase p) (fun x => previous.filter fun M => x ∈ M) 2 hnear
    rw [Finset.card_erase_of_mem hpL] at hs
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hs _))
  by_cases hquad : L.card = 4
  · have hmm : m.card ≤ 2 := by
      apply exterior_multi_count id m p tr.outside tr.card_outside hpE
        (model_pairLinear (hmt.trans (htp.trans hS))) (fun M hM => hth M (hmt hM))
      intro M hM
      have hb := (Finset.mem_filter.mp hM).2
      have he : (M.erase p) ∩ tr.outside = (M ∩ tr.outside).erase p := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase]
        tauto
      rw [show id M = M from rfl, he]
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hth M (hmt hM), hpE⟩)]
      omega
    have hhigh (M : Line) (hM : M ∈ through \ m) : 3 ≤ (M.erase p).card := by
      obtain ⟨hMt,hMnm⟩ := Finset.mem_sdiff.mp hM
      have hno : ¬ 2 ≤ (M ∩ tr.outside).card := fun h => hMnm (Finset.mem_filter.mpr ⟨hMt,h⟩)
      have hord := horder M (htp hMt)
      have hcard : M.card = 4 := by
        by_contra hMn
        simp [exteriorPriority, hmulti, hquad, hno, hMn] at hord
      rw [Finset.card_erase_of_mem (hth M hMt), hcard]
    have hchg := charged_contact_bound id through m p (Finset.univ \ L) 2 3
      (model_pairLinear (htp.trans hS)) hth hmt hcap (fun M hM => hth2 M (hmt hM)) hhigh
    rw [hsize, hquad] at hchg
    have hs := Finset.card_sdiff_add_card_eq_card hmt
    have h := quad_forbidden_bound m.card (through \ m).card ((L.card - 1) * 2) hmm (by omega) (by omega)
    omega
  · have htri : L.card = 3 := by omega
    have hchg := charged_contact_bound id through ∅ p (Finset.univ \ L) 2 2
      (model_pairLinear (htp.trans hS)) hth (Finset.empty_subset _) hcap (by simp)
      (by simpa using hth2)
    simp [hsize, htri] at hchg
    have h := triple_forbidden_bound through.card ((L.card - 1) * 2) (by omega) (by omega)
    omega

/-- Greedy coloring of all long exterior-core lines, using the three priority bands. -/
theorem model_colour_exterior_long (palette : Finset (Fin 15)) (hpalette : palette.card = 12) :
    ∃ c : Line → Fin 15, ProperOn (exteriorCoreLong tr) c ∧
      ∀ L ∈ exteriorCoreLong tr, c L ∈ palette := by
  have step (f : Finset Line) : f ⊆ exteriorCoreLong tr →
      ∃ c : Line → Fin 15, ProperOn f c ∧ ∀ L ∈ f, c L ∈ palette := by
    induction f using Finset.strongInductionOn with
    | _ f ih =>
      intro hf
      by_cases h : f.Nonempty
      · obtain ⟨L,hL,hmax⟩ := Finset.exists_max_image f (exteriorPriority tr) h
        let prev := f.erase L
        have hp : prev ⊆ f := Finset.erase_subset _ _
        obtain ⟨c,hc,hcp⟩ := ih prev (Finset.erase_ssubset hL) (hp.trans hf)
        let hit := prev.filter fun M => (L ∩ M).Nonempty
        let used := hit.image c
        have h10 : used.card ≤ 10 := Finset.card_image_le.trans
          (model_exterior_long_degree tr prev (hp.trans hf) (hf hL) (Finset.notMem_erase _ _)
            (fun M hM => hmax M (hp hM)))
        have hn : (palette \ used).Nonempty := by
          apply Finset.card_pos.mp
          have h' := (Finset.card_le_card (show used ∩ palette ⊆ used from Finset.inter_subset_left)).trans h10
          rw [Finset.card_sdiff, hpalette]
          omega
        obtain ⟨k,hk⟩ := hn
        obtain ⟨hkp,hku⟩ := Finset.mem_sdiff.mp hk
        let c' := Function.update c L k
        have hnL (M : Line) (hM : M ∈ f) (hne : M ≠ L) : M ∈ prev := Finset.mem_erase.mpr ⟨hne,hM⟩
        refine ⟨c', ?_, ?_⟩
        · intro M N hM hN hne hmeet
          by_cases hm : M = L
          · subst M
            have hNp := hnL N hN hne.symm
            simpa only [c', Function.update_self, Function.update_of_ne hne.symm] using
              (fun he : k = c N => hku (Finset.mem_image.mpr ⟨N, Finset.mem_filter.mpr ⟨hNp,hmeet⟩,he.symm⟩))
          by_cases hn' : N = L
          · subst N
            have hMp := hnL M hM hm
            have hmeet' : (L ∩ M).Nonempty := by rwa [Finset.inter_comm]
            simpa only [c', Function.update_self, Function.update_of_ne hm] using
              (fun he : c M = k => hku (Finset.mem_image.mpr ⟨M, Finset.mem_filter.mpr ⟨hMp,hmeet'⟩,he⟩))
          · simpa only [c', Function.update_of_ne hm, Function.update_of_ne hn'] using
              hc (hnL M hM hm) (hnL N hN hn') hne hmeet
        · intro M hM
          by_cases hm : M = L
          · subst M
            simpa [c'] using hkp
          · simpa only [c', Function.update_of_ne hm] using hcp M (hnL M hM hm)
      · rw [Finset.not_nonempty_iff_eq_empty.mp h]
        exact ⟨fun _ => 0, by simp [ProperOn], by simp⟩
  exact step _ (Finset.Subset.refl _)

/-- All exterior lines that reach the core can be colored using the twelve
nonanchor colors, before any private triple is colored. -/
theorem model_colour_exterior_core (palette : Finset (Fin 15)) (hpalette : palette.card = 12) :
    ∃ c : Line → Fin 15, ProperOn (exteriorCoreLines tr) c ∧
      ∀ L ∈ exteriorCoreLines tr, c L ∈ palette := by
  obtain ⟨c,hc,hcp⟩ := model_colour_exterior_long tr palette hpalette
  obtain ⟨d,hd,hdp,_⟩ := model_colour_exterior_pairs tr palette hpalette c hc hcp
  exact ⟨d,hd,hdp⟩

end
end EFLF3.ViaA
