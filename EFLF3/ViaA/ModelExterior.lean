module

public import EFLF3.Incidence
public import EFLF3.ViaA.Exterior

@[expose] public section

namespace EFLF3.ViaA

noncomputable section

open Finset

variable {S : LinearSpace} (tr : Triangle S)

/-- Lines incident at an exterior point and reaching the core. -/
def exteriorRow (p : Point) : Finset Line :=
  S.lines.filter fun L => p ∈ L ∧ (L \ tr.outside).Nonempty

def rowPairs (p : Point) : Finset Line :=
  (exteriorRow tr p).filter fun L => L.card = 2

def rowLong (p : Point) : Finset Line :=
  (exteriorRow tr p).filter fun L => 3 ≤ L.card

def rowMulti (p : Point) : Finset Line :=
  (rowLong tr p).filter fun L => ((L.erase p) ∩ tr.outside).Nonempty

theorem model_pairLinear {s : Finset Line} (hs : s ⊆ S.lines) : PairLinear id s :=
  by
    intro i hi j hj x y hxy hx hy hx' hy'
    exact S.pair_unique hxy (hs hi) (hs hj) hx hy hx' hy'

theorem core_card : (Finset.univ \ tr.outside : Finset Point).card = 12 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), tr.card_outside,
    Finset.card_univ, Fintype.card_fin]

theorem model_row_multi_bound {p : Point} (hp : p ∈ tr.outside) :
    (rowMulti tr p).card ≤ 2 := by
  apply exterior_multi_count id _ p tr.outside tr.card_outside hp
  · apply model_pairLinear
    intro L hL
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1).1
  · intro L hL
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1).2.1
  · intro L hL
    exact (Finset.mem_filter.mp hL).2

/-- Geometric, untruncated form of the row bound used as the Hall hypothesis. -/
theorem model_row_contact_bound {p : Point} (hp : p ∈ tr.outside) :
    (rowPairs tr p).card + 2 * (rowLong tr p).card ≤ 12 + (rowMulti tr p).card := by
  let r := exteriorRow tr p
  let m := rowMulti tr p
  let l := rowLong tr p
  let a := rowPairs tr p
  let g : Line → ℕ := fun L => (L \ tr.outside).card
  have hmem (L : Line) (hL : L ∈ r) : L ∈ S.lines ∧ p ∈ L ∧ (L \ tr.outside).Nonempty :=
    Finset.mem_filter.mp hL
  have hlr : l ⊆ r := Finset.filter_subset _ _
  have hml : m ⊆ l := Finset.filter_subset _ _
  have hcard : a.card + l.card = r.card := by
    have he : r \ l = a := by
      ext L
      simp only [a, l, rowPairs, rowLong, Finset.mem_sdiff, Finset.mem_filter]
      change (L ∈ r ∧ ¬(L ∈ r ∧ 3 ≤ L.card)) ↔ (L ∈ r ∧ L.card = 2)
      constructor
      · rintro ⟨hL, hn⟩
        have := S.line_card_min (hmem L hL).1
        exact ⟨hL, by have hn3 : ¬ 3 ≤ L.card := fun h => hn ⟨hL, h⟩; omega⟩
      · rintro ⟨hL, hcard⟩
        exact ⟨hL, fun h => by have := h.2; omega⟩
    have h := Finset.card_sdiff_add_card_eq_card hlr
    rwa [he] at h
  have hd : (r : Set Line).PairwiseDisjoint (fun L => L \ tr.outside) := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro x hxL hxM
    obtain ⟨hxL, hxO⟩ := Finset.mem_sdiff.mp hxL
    obtain ⟨hxM, _⟩ := Finset.mem_sdiff.mp hxM
    exact hne (S.pair_unique (fun (h : x = p) => hxO (h ▸ hp)) (hmem L hL).1 (hmem M hM).1
      hxL (hmem L hL).2.1 hxM (hmem M hM).2.1)
  have hu : r.biUnion (fun L => L \ tr.outside) ⊆ Finset.univ \ tr.outside := by
    intro x hx
    obtain ⟨L, _, hL⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hL).2⟩
  have hsum : ∑ L ∈ r, g L ≤ 12 := by
    simpa only [Finset.card_biUnion hd, core_card tr] using Finset.card_le_card hu
  have hsmall : ∀ L ∈ r, 1 ≤ g L := fun L hL => Finset.card_pos.mpr (hmem L hL).2.2
  have hbig : ∀ L ∈ l \ m, 2 ≤ g L := by
    intro L hL
    obtain ⟨hLl, hLm⟩ := Finset.mem_sdiff.mp hL
    obtain ⟨hLr, hLc⟩ := Finset.mem_filter.mp hLl
    have hsingle : L \ tr.outside = L.erase p := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨hxL, hxO⟩
        exact ⟨fun (h : x = p) => hxO (h ▸ hp), hxL⟩
      · rintro ⟨hxne, hxL⟩
        refine ⟨hxL, fun hxE => hLm ?_⟩
        exact Finset.mem_filter.mpr ⟨hLl, ⟨x, Finset.mem_inter.mpr
          ⟨Finset.mem_erase.mpr ⟨hxne, hxL⟩, hxE⟩⟩⟩
    change 2 ≤ (L \ tr.outside).card
    rw [hsingle, Finset.card_erase_of_mem (hmem L hLr).2.1]
    omega
  have hsum1 : (r \ (l \ m)).card ≤ ∑ L ∈ r \ (l \ m), g L := by
    simpa using (Finset.sum_le_sum (fun L hL => hsmall L (Finset.mem_sdiff.mp hL).1) :
      (∑ _L ∈ r \ (l \ m), 1) ≤ ∑ L ∈ r \ (l \ m), g L)
  have hsum2 : (l \ m).card * 2 ≤ ∑ L ∈ l \ m, g L := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum hbig : (∑ _L ∈ l \ m, 2) ≤ ∑ L ∈ l \ m, g L)
  have hsub : l \ m ⊆ r := Finset.sdiff_subset.trans hlr
  have hsplit : (∑ L ∈ r \ (l \ m), g L) + (∑ L ∈ l \ m, g L) = ∑ L ∈ r, g L :=
    Finset.sum_sdiff hsub
  have hc1 := Finset.card_sdiff_add_card_eq_card hsub
  have hc2 := Finset.card_sdiff_add_card_eq_card hml
  change a.card + 2 * l.card ≤ 12 + m.card
  omega


/-- Properness for a partial assignment, without conditions on uncolored lines. -/
def ProperOn (family : Finset Line) (colour : Line → Fin 15) : Prop :=
  ∀ ⦃L M : Line⦄, L ∈ family → M ∈ family → L ≠ M →
    (L ∩ M).Nonempty → colour L ≠ colour M

/-- Choose the core endpoint of an exterior-core pair. -/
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

/-- Given the completed exterior long-line stage, one exterior row of genuine
pairs can be colored. Earlier colored lines all meet the exterior, and the
colored lines through the current point are exactly its long exterior-core lines. -/
theorem model_exterior_row_hall {p : Point} (hp : p ∈ tr.outside)
    (previous : Finset Line) (hprev : previous ⊆ S.lines)
    (hext : ∀ L ∈ previous, (L ∩ tr.outside).Nonempty)
    (hrow : previous.filter (fun L => p ∈ L) = rowLong tr p)
    (palette : Finset (Fin 15)) (hpalette : palette.card = 12)
    (colour : Line → Fin 15) (hcolors : ∀ L ∈ previous, colour L ∈ palette)
    (hproper : ProperOn previous colour) :
    ∃ rowColour : rowPairs tr p → Fin 15,
      Function.Injective rowColour ∧
      ∀ L, rowColour L ∈ palette ∧ ∀ M ∈ previous,
        (L.val ∩ M).Nonempty → rowColour L ≠ colour M := by
  let l := rowLong tr p
  let m := rowMulti tr p
  let used := l.image colour
  let available := palette \ used
  have hls : l ⊆ previous := by
    change rowLong tr p ⊆ previous
    rw [← hrow]
    exact Finset.filter_subset _ _
  have hpl : ∀ L ∈ l, p ∈ L := by
    intro L hL
    have ht : L ∈ previous.filter (fun L => p ∈ L) := hrow ▸ hL
    exact (Finset.mem_filter.mp ht).2
  have hprevP : ∀ L ∈ previous, p ∈ L → L ∈ l := by
    intro L hL hLp
    change L ∈ rowLong tr p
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
  let near := fun (L : rowPairs tr p) => previous.filter (fun M => coreLeaf tr L ∈ M)
  let fbd := fun (L : rowPairs tr p) => (near L).image colour
  have hnear (L : rowPairs tr p) (M : Line) (hM : M ∈ near L) : p ∉ M := by
    intro hpM
    have hm := Finset.mem_filter.mp hM
    have hx := Finset.mem_sdiff.mp (coreLeaf_mem tr L)
    have hr := rowPair_mem tr L
    have heq : L.val = M := S.pair_unique (fun (h : coreLeaf tr L = p) => hx.2 (by rw [h]; exact hp))
      hr.1 (hprev hm.1) hx.1 hr.2.1 hm.2 hpM
    have hlong : 3 ≤ M.card := (Finset.mem_filter.mp (hprevP M hm.1 hpM)).2
    rw [← heq, hr.2.2] at hlong
    omega
  have hfbd (L : rowPairs tr p) : (fbd L).card ≤ 2 := by
    have hcount := previous_lines_at_leaf id (near L) p (coreLeaf tr L) tr.outside
      (model_pairLinear ((Finset.filter_subset _ _).trans hprev))
      (fun M hM => (Finset.mem_filter.mp hM).2) (hnear L)
      (Finset.mem_sdiff.mp (coreLeaf_mem tr L)).2
      (fun M hM => hext M (Finset.mem_filter.mp hM).1)
    rw [Finset.card_erase_of_mem hp, tr.card_outside] at hcount
    exact Finset.card_image_le.trans hcount
  have hlarge (c : Fin 15) (hc : c ∈ available) (t : Finset (rowPairs tr p))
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
    have hcover : t.image (coreLeaf tr) ⊆ monoFamily.biUnion (fun L => L \ tr.outside) := by
      intro x hx
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨M, hM, hc'⟩ := Finset.mem_image.mp (hbad L hL)
      have hm := Finset.mem_filter.mp hM
      exact Finset.mem_biUnion.mpr ⟨M, Finset.mem_filter.mpr ⟨hm.1, hc'⟩,
        Finset.mem_sdiff.mpr ⟨hm.2, (Finset.mem_sdiff.mp (coreLeaf_mem tr L)).2⟩⟩
    have hsize := Finset.card_le_card hcover
    dsimp only [id] at hbound
    rw [Finset.card_image_of_injective _ (coreLeaf_injective tr hp)] at hsize
    exact (by omega : ¬ t.card ≤ 6) (hsize.trans hbound)
  have hadd := model_row_contact_bound tr hp
  have hfit : Fintype.card (rowPairs tr p) + 2 * l.card ≤ 12 + m.card := by
    simpa only [Fintype.card_coe] using hadd
  obtain ⟨g, hginj, hg⟩ := exterior_row_hall available fbd l.card m.card
    (Finset.card_le_card (Finset.filter_subset _ _)) (model_row_multi_bound tr hp)
    hl havailable hfit hfbd hlarge
  refine ⟨g, hginj, fun L => ⟨(Finset.mem_sdiff.mp (hg L).1).1, ?_⟩⟩
  intro M hM hmeet hc
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨hxL, hxM⟩ := Finset.mem_inter.mp hx
  obtain ⟨_, hLp, hLc⟩ := rowPair_mem tr L
  have hleaf := Finset.mem_sdiff.mp (coreLeaf_mem tr L)
  have hne : coreLeaf tr L ≠ p := fun h => hleaf.2 (by rw [h]; exact hp)
  have hLP : ({coreLeaf tr L, p} : Finset Point) = L.val := by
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
  · exact (hg L).2 (Finset.mem_image.mpr ⟨M,
      Finset.mem_filter.mpr ⟨hM, h ▸ hxM⟩, hc.symm⟩)
  · exact (Finset.mem_sdiff.mp (hg L).1).2 (Finset.mem_image.mpr ⟨M, hprevP M hM hxM, hc.symm⟩)


/-- Every core point lies on at most three lines meeting the exterior. This
also applies after an anchor recoloring, since incidence has not changed. -/
theorem model_exterior_through_core_bound (previous : Finset Line) (hprev : previous ⊆ S.lines)
    (hext : ∀ L ∈ previous, (L ∩ tr.outside).Nonempty) {x : Point}
    (hx : x ∉ tr.outside) : (previous.filter fun L => x ∈ L).card ≤ 3 := by
  let s := previous.filter fun L => x ∈ L
  have hsub : s ⊆ previous := Finset.filter_subset _ _
  have hd : (s : Set Line).PairwiseDisjoint (fun L => L ∩ tr.outside) := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro y hyL hyM
    have hy := (Finset.mem_inter.mp hyL).2
    exact hne (S.pair_unique (fun (h : y = x) => hx (by rw [← h]; exact hy))
      (hprev (hsub hL)) (hprev (hsub hM)) (Finset.mem_inter.mp hyL).1
      (Finset.mem_filter.mp hL).2 (Finset.mem_inter.mp hyM).1 (Finset.mem_filter.mp hM).2)
  have hc : s.card ≤ ∑ L ∈ s, (L ∩ tr.outside).card := by
    simpa using (Finset.sum_le_sum (fun L hL => Finset.card_pos.mpr (hext L (hsub hL))) :
      (∑ _L ∈ s, 1) ≤ ∑ L ∈ s, (L ∩ tr.outside).card)
  have hu : s.biUnion (fun L => L ∩ tr.outside) ⊆ tr.outside := by
    intro y hy
    obtain ⟨L, _, hL⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_inter.mp hL).2
  rw [← Finset.card_biUnion hd] at hc
  exact hc.trans (by simpa [tr.card_outside] using Finset.card_le_card hu)

/-- Count colors blocked at a point set by the sum of the incident line counts. -/
theorem model_blocked_count (previous : Finset Line) (Z : Line) (colour : Line → Fin 15)
    (n : ℕ) (hlocal : ∀ x ∈ Z, (previous.filter fun L => x ∈ L).card ≤ n) :
    ((previous.filter fun L => (Z ∩ L).Nonempty).image colour).card ≤ Z.card * n := by
  have he : (previous.filter fun L => (Z ∩ L).Nonempty) =
      Z.biUnion (fun x => previous.filter fun L => x ∈ L) := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.Nonempty, Finset.mem_inter]
    constructor
    · rintro ⟨hL, x, hxZ, hxL⟩
      exact ⟨x, hxZ, hL, hxL⟩
    · rintro ⟨x, hxZ, hL, hxL⟩
      exact ⟨hL, x, hxZ, hxL⟩
  exact Finset.card_image_le.trans (he ▸ Finset.card_biUnion_le_card_mul Z _ n hlocal)

/-- A private triple has at least three colors after the exterior-core stage.
The statement allows the exceptional anchor recoloring to have already occurred. -/
theorem model_private_list_bound (previous : Finset Line) (hprev : previous ⊆ S.lines)
    (hext : ∀ L ∈ previous, (L ∩ tr.outside).Nonempty)
    (Z : Line) (hZ : Z.card = 3) (hcore : ∀ x ∈ Z, x ∉ tr.outside)
    (palette : Finset (Fin 15)) (hpalette : palette.card = 12)
    (colour : Line → Fin 15) :
    3 ≤ (palette \ ((previous.filter fun L => (Z ∩ L).Nonempty).image colour)).card := by
  let b := ((previous.filter fun L => (Z ∩ L).Nonempty).image colour)
  have hb : b.card ≤ 9 := by
    simpa [b, hZ] using model_blocked_count previous Z colour 3
      (fun x hx => model_exterior_through_core_bound tr previous hprev hext (hcore x hx))
  have hi := (Finset.card_le_card (show palette ∩ b ⊆ b from Finset.inter_subset_right)).trans hb
  change 3 ≤ (palette \ b).card
  rw [Finset.card_sdiff, hpalette, Finset.inter_comm]
  omega


/-- The nonanchor list on a still uncolored core pair. Counts tₓ and tᵧ are the
private-triple incidences; an anchor-matching step is harmless for this palette. -/
theorem model_interior_pair_list_bound (exterior triples : Finset Line)
    (hprev : exterior ⊆ S.lines) (hext : ∀ L ∈ exterior, (L ∩ tr.outside).Nonempty)
    (x y : Point) (hx : x ∉ tr.outside) (hy : y ∉ tr.outside)
    (palette : Finset (Fin 15)) (hpalette : palette.card = 12)
    (colour : Line → Fin 15) :
    6 - (triples.filter fun L => x ∈ L).card - (triples.filter fun L => y ∈ L).card ≤
      (palette \ (((exterior ∪ triples).filter fun L => x ∈ L ∨ y ∈ L).image colour)).card := by
  let ex := exterior.filter fun L => x ∈ L
  let ey := exterior.filter fun L => y ∈ L
  let tx := triples.filter fun L => x ∈ L
  let ty := triples.filter fun L => y ∈ L
  let b := (((exterior ∪ triples).filter fun L => x ∈ L ∨ y ∈ L).image colour)
  have hsub : ((exterior ∪ triples).filter fun L => x ∈ L ∨ y ∈ L) ⊆ (ex ∪ ey) ∪ (tx ∪ ty) := by
    intro L hL
    simp only [Finset.mem_filter, Finset.mem_union, ex, ey, tx, ty] at hL ⊢
    tauto
  have hs1 := Finset.card_union_le ex ey
  have hs2 := Finset.card_union_le tx ty
  have hs3 := Finset.card_union_le (ex ∪ ey) (tx ∪ ty)
  have hs4 := Finset.card_le_card hsub
  have hx3 : ex.card ≤ 3 := model_exterior_through_core_bound tr exterior hprev hext hx
  have hy3 : ey.card ≤ 3 := model_exterior_through_core_bound tr exterior hprev hext hy
  have hb : b.card ≤ 6 + tx.card + ty.card := Finset.card_image_le.trans (by omega)
  have hi := (Finset.card_le_card (show b ∩ palette ⊆ b from Finset.inter_subset_left)).trans hb
  change 6 - tx.card - ty.card ≤ (palette \ b).card
  rw [Finset.card_sdiff, hpalette]
  omega

end

end EFLF3.ViaA
