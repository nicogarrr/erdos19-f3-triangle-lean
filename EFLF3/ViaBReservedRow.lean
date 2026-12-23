module

public import EFLF3.ViaA.ExteriorLong
public import EFLF3.ViaBFinish
public import EFLF3.ViaBRow

@[expose] public section

namespace EFLF3.ViaA

noncomputable section

variable {S : LinearSpace} (tr : Triangle S)

private def coreLeaf {p : Point} (L : rowPairs tr p) : Point :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp L.property).1).2.2.choose

private theorem coreLeaf_mem {p : Point} (L : rowPairs tr p) :
    coreLeaf tr L ∈ L.val \ tr.outside :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp L.property).1).2.2.choose_spec

private theorem rowPair_mem {p : Point} (L : rowPairs tr p) :
    L.val ∈ S.lines ∧ p ∈ L.val ∧ L.val.card = 2 := by
  have h := Finset.mem_filter.mp L.property
  have h' := Finset.mem_filter.mp h.1
  exact ⟨h'.1, h'.2.1, h.2⟩

private theorem coreLeaf_injective {p : Point} (hp : p ∈ tr.outside) :
    Function.Injective (coreLeaf tr (p := p)) := by
  intro a b hab
  obtain ⟨hxa, hxn⟩ := Finset.mem_sdiff.mp (coreLeaf_mem tr a)
  have hxb := (Finset.mem_sdiff.mp (coreLeaf_mem tr b)).1
  obtain ⟨ha, hap, _⟩ := rowPair_mem tr a
  obtain ⟨hb, hbp, _⟩ := rowPair_mem tr b
  exact Subtype.ext (S.pair_unique (fun (h : coreLeaf tr a = p) => hxn (by rw [h]; exact hp))
    ha hb hxa hap (by rw [hab]; exact hxb) hbp)

theorem viaB_reserved_row_hall {p : Point} (hp : p ∈ tr.outside)
    (previous : Finset Line) (hprev : previous ⊆ S.lines)
    (hext : ∀ L ∈ previous, (L ∩ tr.outside).Nonempty)
    (fixed : Finset Line) (hfixed : fixed ⊆ rowPairs tr p) (hfixedCard : fixed.card ≤ 1)
    (hrow : previous.filter (fun L => p ∈ L) = rowLong tr p ∪ fixed)
    (palette : Finset (Fin 15)) (hpalette : palette.card = 12)
    (colour : Line → Fin 15) (hcolors : ∀ L ∈ previous, colour L ∈ palette)
    (hproper : ProperOn previous colour) :
    ∃ rowColour : ↥(rowPairs tr p \ fixed) → Fin 15,
      Function.Injective rowColour ∧
      ∀ L, rowColour L ∈ palette ∧ ∀ M ∈ previous,
        (L.val ∩ M).Nonempty → rowColour L ≠ colour M := by
  let long := rowLong tr p
  let U := rowPairs tr p \ fixed
  let l := long ∪ fixed
  have hfdis : Disjoint long fixed := by
    apply Finset.disjoint_left.mpr
    intro L hL hF
    have hc := (Finset.mem_filter.mp hL).2
    have hc' := (Finset.mem_filter.mp (hfixed hF)).2
    omega
  have hLcard : l.card = long.card + fixed.card := Finset.card_union_of_disjoint hfdis
  let m := rowMulti tr p
  let used := l.image colour
  let available := palette \ used
  have hls : l ⊆ previous := by
    change rowLong tr p ∪ fixed ⊆ previous
    rw [← hrow]
    exact Finset.filter_subset _ _
  have hpl : ∀ L ∈ l, p ∈ L := by
    intro L hL
    have ht : L ∈ previous.filter (fun L => p ∈ L) := hrow ▸ hL
    exact (Finset.mem_filter.mp ht).2
  have hprevP : ∀ L ∈ previous, p ∈ L → L ∈ l := by
    intro L hL hLp
    change L ∈ rowLong tr p ∪ fixed
    rw [← hrow]
    exact Finset.mem_filter.mpr ⟨hL, hLp⟩
  have hused : used ⊆ palette := by
    intro c hc
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hc
    exact hcolors L (hls hL)
  have husedCard : used.card = l.card := by
    apply Finset.card_image_of_injOn
    intro L hL M hM heq
    by_contra hne
    exact hproper (hls hL) (hls hM) hne ⟨p, Finset.mem_inter.mpr ⟨hpl L hL, hpl M hM⟩⟩ heq
  have havailable : available.card = 12 - l.card := by
    unfold available
    rw [Finset.card_sdiff_of_subset hused, hpalette, husedCard]
  have hl : l.card ≤ 12 := by
    simpa [husedCard, hpalette] using Finset.card_le_card hused
  let toRow (L : U) : rowPairs tr p := ⟨L.val,(Finset.mem_sdiff.mp L.property).1⟩
  let leaf (L : U) := coreLeaf tr (toRow L)
  have hleafInj : Function.Injective leaf := fun a b h => Subtype.ext
    (congrArg (fun x : rowPairs tr p => x.val) (coreLeaf_injective tr hp h))
  let near := fun (L : U) => previous.filter (fun M => leaf L ∈ M)
  let fbd := fun (L : U) => (near L).image colour
  have hnear (L : U) (M : Line) (hM : M ∈ near L) : p ∉ M := by
    intro hpM
    have hm := Finset.mem_filter.mp hM
    have hx := Finset.mem_sdiff.mp (coreLeaf_mem tr (toRow L))
    have hr := rowPair_mem tr (toRow L)
    have heq : L.val = M := S.pair_unique (fun (h : leaf L = p) => hx.2 (by change coreLeaf tr (toRow L) = p at h; rw [h]; exact hp))
      hr.1 (hprev hm.1) hx.1 hr.2.1 hm.2 hpM
    rcases Finset.mem_union.mp (hprevP M hm.1 hpM) with hlong | hfix
    · have hlong := (Finset.mem_filter.mp hlong).2
      rw [← heq, hr.2.2] at hlong
      omega
    · exact (Finset.mem_sdiff.mp L.property).2 (heq.symm ▸ hfix)
  have hfbd (L : U) : (fbd L).card ≤ 2 := by
    have hcount := previous_lines_at_leaf id (near L) p (leaf L) tr.outside
      (model_pairLinear ((Finset.filter_subset _ _).trans hprev))
      (fun M hM => (Finset.mem_filter.mp hM).2) (hnear L)
      (Finset.mem_sdiff.mp (coreLeaf_mem tr (toRow L))).2
      (fun M hM => hext M (Finset.mem_filter.mp hM).1)
    rw [Finset.card_erase_of_mem hp, tr.card_outside] at hcount
    exact Finset.card_image_le.trans hcount
  have hlarge (c : Fin 15) (hc : c ∈ available) (t : Finset U)
      (ht : 7 ≤ t.card) : ∃ L ∈ t, c ∉ fbd L := by
    by_contra! hbad
    let monoFamily := previous.filter fun L => colour L = c
    have hmp : monoFamily ⊆ previous := Finset.filter_subset _ _
    have hnop (L : Line) (hL : L ∈ monoFamily) : p ∉ L := by
      intro hpL
      have hmatch := Finset.mem_filter.mp hL
      exact (Finset.mem_sdiff.mp hc).2
        (Finset.mem_image.mpr ⟨L, hprevP L hmatch.1 hpL, hmatch.2⟩)
    have hmcore (L : Line) (hL : L ∈ monoFamily) : (L \ tr.outside).card ≤ 3 := by
      have hL' := hprev (hmp hL)
      obtain ⟨x, hx⟩ := hext L (hmp hL)
      obtain ⟨hxL, hxE⟩ := Finset.mem_inter.mp hx
      have hA : L ≠ tr.A := fun h => by
        subst L
        exact (Finset.mem_sdiff.mp hxE).2 (by simp [hxL])
      have hB : L ≠ tr.B := fun h => by
        subst L
        exact (Finset.mem_sdiff.mp hxE).2 (by simp [hxL])
      have hC : L ≠ tr.C := fun h => by
        subst L
        exact (Finset.mem_sdiff.mp hxE).2 (by simp [hxL])
      have hfour := tr.other_line_card_le_four hL' hA hB hC
      have hsub : L \ tr.outside ⊆ L.erase x := by
        intro y hy
        obtain ⟨hyL, hyE⟩ := Finset.mem_sdiff.mp hy
        exact Finset.mem_erase.mpr ⟨fun (h : y = x) => hyE (h ▸ hxE), hyL⟩
      have hsize := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hxL] at hsize
      omega
    have hmproper : (monoFamily : Set Line).PairwiseDisjoint id := by
      intro M hM N hN hne
      apply Finset.disjoint_left.mpr
      intro x hxM hxN
      have hmc := Finset.mem_filter.mp hM
      have hnc := Finset.mem_filter.mp hN
      exact hproper hmc.1 hnc.1 hne ⟨x, Finset.mem_inter.mpr ⟨hxM, hxN⟩⟩
        (hmc.2.trans hnc.2.symm)
    have hbound := one_colour_leaf_bound id monoFamily p tr.outside tr.card_outside hp
      hmproper (fun L hL => hext L (hmp hL)) hnop hmcore
    have hcover : t.image leaf ⊆ monoFamily.biUnion (fun L => L \ tr.outside) := by
      intro x hx
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨M, hM, hc'⟩ := Finset.mem_image.mp (hbad L hL)
      have hm := Finset.mem_filter.mp hM
      exact Finset.mem_biUnion.mpr ⟨M, Finset.mem_filter.mpr ⟨hm.1, hc'⟩,
        Finset.mem_sdiff.mpr ⟨hm.2, (Finset.mem_sdiff.mp (coreLeaf_mem tr (toRow L))).2⟩⟩
    have hsize := Finset.card_le_card hcover
    dsimp only [id] at hbound
    rw [Finset.card_image_of_injective _ hleafInj] at hsize
    exact (by omega : ¬ t.card ≤ 6) (hsize.trans hbound)
  let A (x : U) := available \ fbd x
  have hN : Fintype.card U + fixed.card + 2 * long.card ≤ 12 + m.card := by
    rw [Fintype.card_coe, Finset.card_sdiff_add_card_eq_card hfixed]
    exact model_row_contact_bound tr hp
  have hml : m.card ≤ long.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hmt : m.card ≤ 2 := model_row_multi_bound tr hp
  have hcA (x : U) : 12 - l.card - 2 ≤ (A x).card := by
    have hu := (Finset.card_le_card (show fbd x ∩ available ⊆ fbd x from Finset.inter_subset_left)).trans (hfbd x)
    simp only [A,Finset.card_sdiff,havailable]
    omega
  have hmiss : ∀ a ∈ available, ((Finset.univ : Finset U).filter fun i => a ∉ A i).card ≤ 6 := by
    intro a ha
    by_contra hn
    let t := (Finset.univ : Finset U).filter fun i => a ∉ A i
    have ht : 7 ≤ t.card := by
      change ¬ t.card ≤ 6 at hn
      omega
    obtain ⟨j,hj,hno⟩ := hlarge a ha t ht
    exact (Finset.mem_filter.mp hj).2 (Finset.mem_sdiff.mpr ⟨ha,hno⟩)
  obtain ⟨g, hginj, hg⟩ := EFLF3.viaB_row_completion A available (by omega) (by
    by_cases h : long.card ≥ m.card + 2
    · exact Or.inl fun x => (by omega : Fintype.card U ≤ 12 - l.card - 2).trans (hcA x)
    · exact Or.inr ⟨fun x => (by omega : 6 ≤ 12 - l.card - 2).trans (hcA x),hmiss⟩)
  refine ⟨g, hginj, fun L => ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hg L)).1).1, ?_⟩⟩
  intro M hM hmeet hc
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨hxL, hxM⟩ := Finset.mem_inter.mp hx
  obtain ⟨_, hLp, hLc⟩ := rowPair_mem tr (toRow L)
  have hleaf := Finset.mem_sdiff.mp (coreLeaf_mem tr (toRow L))
  have hne : leaf L ≠ p := fun h => hleaf.2 (by change coreLeaf tr (toRow L) = p at h; rw [h]; exact hp)
  have hLP : ({leaf L, p} : Finset Point) = L.val := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hleaf.1
      · exact hLp
    · rw [hLc, Finset.card_pair hne]
  rw [← hLP] at hxL
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxL
  rcases hxL with h | rfl
  · exact (Finset.mem_sdiff.mp (hg L)).2 (Finset.mem_image.mpr ⟨M,
      Finset.mem_filter.mpr ⟨hM, h ▸ hxM⟩, hc.symm⟩)
  · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hg L)).1).2 (Finset.mem_image.mpr ⟨M, hprevP M hM hxM, hc.symm⟩)



end
end EFLF3.ViaA
