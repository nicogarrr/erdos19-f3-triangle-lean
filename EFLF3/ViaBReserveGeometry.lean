module

public import EFLF3.ViaBReservedExterior

@[expose] public section

namespace EFLF3.Triangle

open F3ViaB
variable {S : LinearSpace} (tr : Triangle S)

noncomputable def viaBExtLabel : Fin 3 ≃ tr.outside :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,tr.card_outside])).symm

noncomputable def viaBExtPoint (i : Fin 3) : Point := (tr.viaBExtLabel i).val

private theorem extPoint_mem (i : Fin 3) : tr.viaBExtPoint i ∈ tr.outside := (tr.viaBExtLabel i).property

private theorem extPoint_inj : Function.Injective tr.viaBExtPoint :=
  fun _ _ h => tr.viaBExtLabel.injective (Subtype.ext h)

noncomputable def viaBRowLine (x : Point) (i : Fin 3) : Line :=
  if h : x ≠ tr.viaBExtPoint i then (S.pair_exists h).choose else ∅

private theorem vl_spec {x : Point} (hx : x ∉ tr.outside) (i : Fin 3) :
    tr.viaBRowLine x i ∈ S.lines ∧ x ∈ tr.viaBRowLine x i ∧ tr.viaBExtPoint i ∈ tr.viaBRowLine x i := by
  have h : x ≠ tr.viaBExtPoint i := fun he => hx (he.symm ▸ tr.extPoint_mem i)
  simpa only [viaBRowLine,dite_eq_left h] using (S.pair_exists h).choose_spec

private theorem vl_exterior_unique {x : Point} (hx : x ∉ tr.outside)
    (hsep : Function.Injective (tr.viaBRowLine x)) (i : Fin 3)
    {p : Point} (hp : p ∈ tr.viaBRowLine x i) (he : p ∈ tr.outside) : p = tr.viaBExtPoint i := by
  obtain ⟨j,hj⟩ := tr.viaBExtLabel.surjective ⟨p,he⟩
  have hJ : tr.viaBExtPoint j = p := congrArg Subtype.val hj
  have hiSpec := tr.vl_spec hx i
  have hjSpec := tr.vl_spec hx j
  have hxp : x ≠ p := fun heq => hx (heq.symm ▸ he)
  have hEq := S.pair_unique hxp hiSpec.1 hjSpec.1 hiSpec.2.1 hp hjSpec.2.1 (hJ ▸ hjSpec.2.2)
  have hij := hsep hEq
  exact hJ.symm.trans (congrArg tr.viaBExtPoint hij.symm)

theorem viaB_not_separate_le_two {x : Point} (hx : x ∉ tr.outside)
    (hn : ¬ Function.Injective (tr.viaBRowLine x)) : (tr.viaBExterior.filter fun L => x ∈ L).card ≤ 2 := by
  classical
  let F := tr.viaBExterior.filter (fun L => x ∈ L)
  have hsub : F ⊆ Finset.univ.image (tr.viaBRowLine x) := by
    intro L hL
    obtain ⟨hExt,hxL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hL,⟨v,hv⟩⟩ := Finset.mem_filter.mp hExt
    obtain ⟨hvL,hvO⟩ := Finset.mem_inter.mp hv
    obtain ⟨i,hi⟩ := tr.viaBExtLabel.surjective ⟨v,hvO⟩
    have he : tr.viaBExtPoint i = v := congrArg Subtype.val hi
    have hs := tr.vl_spec hx i
    have hne : x ≠ v := fun eq => hx (eq.symm ▸ hvO)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,S.pair_unique hne hs.1 hL hs.2.1 (he ▸ hs.2.2) hxL hvL⟩
  have hlt : (Finset.univ.image (tr.viaBRowLine x)).card < (Finset.univ : Finset (Fin 3)).card := by
    apply lt_of_le_of_ne Finset.card_image_le
    intro hc
    apply hn
    have hi := Finset.card_image_iff.mp hc
    intro a b hab
    exact hi (Finset.mem_univ a) (Finset.mem_univ b) hab
  have hl := Finset.card_le_card hsub
  change F.card ≤ 2
  simp only [Finset.card_univ,Fintype.card_fin] at hlt
  omega

private theorem vl_not_anchor {x : Point} (hx : x ∉ tr.outside) (i j : Fin 3) :
    tr.viaBRowLine x i ≠ tr.viaBAnchor j := by
  intro h
  exact tr.viaBAnchor_not_outside j (h ▸ (tr.vl_spec hx i).2.2) (tr.extPoint_mem i)

private theorem vl_hits_privateB {x : Point} (hx : x ∈ tr.privateA)
    (hxO : x ∉ tr.outside) (hsep : Function.Injective (tr.viaBRowLine x))
    (i : Fin 3) (hc : (tr.viaBRowLine x i).card = 4) :
    (tr.viaBRowLine x i ∩ tr.privateB).Nonempty := by
  classical
  let L := tr.viaBRowLine x i
  let p := tr.viaBExtPoint i
  have hA : x ∈ tr.A := (Finset.mem_sdiff.mp hx).1
  obtain ⟨hLS,hxL,hpL⟩ := tr.vl_spec hxO i
  have h1 (z : Point) (hz : z ∈ L) (hzA : z ∈ tr.A) : z = x := by
    by_contra hn
    exact tr.vl_not_anchor hxO i 0 (S.pair_unique hn hLS tr.A_mem hz hxL hzA hA)
  by_contra hno
  have hsub : L ⊆ ({x,p} : Line) ∪ (L ∩ tr.C) := by
    intro z hz
    by_cases hzO : z ∈ tr.outside
    · exact Finset.mem_union_left _ (by simp [tr.vl_exterior_unique hxO hsep i hz hzO,p])
    have hcov : z ∈ tr.A ∪ tr.B ∪ tr.C := by
      by_contra hn
      exact hzO (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z,hn⟩)
    rcases Finset.mem_union.mp hcov with hab | hC
    · rcases Finset.mem_union.mp hab with hAz | hBz
      · exact Finset.mem_union_left _ (by simp [h1 z hz hAz])
      · have hnot : z ∉ tr.privateB := fun h => hno ⟨z,Finset.mem_inter.mpr ⟨hz,h⟩⟩
        have hca : z ∈ tr.C ∪ tr.A := by
          by_contra h
          exact hnot (Finset.mem_sdiff.mpr ⟨hBz,h⟩)
        rcases Finset.mem_union.mp hca with hC | hAz
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz,hC⟩)
        · exact Finset.mem_union_left _ (by simp [h1 z hz hAz])
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz,hC⟩)
  have hcap := S.inter_card_le_one hLS tr.C_mem (tr.vl_not_anchor hxO i 2)
  have hxp : x ≠ p := fun h => hxO (h.symm ▸ tr.extPoint_mem i)
  have htwo : ({x,p} : Line).card = 2 := by simp [hxp]
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  change L.card = 4 at hc
  change (L ∩ tr.C).card ≤ 1 at hcap
  omega

private theorem vl_short_at_privateA {Q : Line} (hQ : Q ∈ tr.privateTriples) {x y : Point}
    (hx : x ∈ tr.privateA) (hy : y ∈ tr.privateB) (hxQ : x ∈ Q) (hyQ : y ∈ Q)
    (hxO : x ∉ tr.outside) (hsep : Function.Injective (tr.viaBRowLine x)) :
    ∃ i : Fin 3, (tr.viaBRowLine x i).card ≤ 3 := by
  classical
  by_contra! hn
  have hs (i : Fin 3) : (tr.viaBRowLine x i).card = 4 := by
    have h := tr.other_line_card_le_four (tr.vl_spec hxO i).1
      (tr.vl_not_anchor hxO i 0) (tr.vl_not_anchor hxO i 1) (tr.vl_not_anchor hxO i 2)
    have := hn i
    omega
  have hspec (i : Fin 3) := tr.vl_hits_privateB hx hxO hsep i (hs i)
  choose z hz using hspec
  have hxB : x ∉ tr.privateB := fun h => Finset.disjoint_left.mp (tr.privatePart_disjoint 0 1 (by decide)) hx h
  have hne (i : Fin 3) : x ≠ z i := fun h => hxB (h.symm ▸ (Finset.mem_inter.mp (hz i)).2)
  have hyne (i : Fin 3) : z i ≠ y := by
    intro he
    have h := S.pair_unique (hne i) (tr.vl_spec hxO i).1 (tr.mem_privateTriples.mp hQ).1
      (tr.vl_spec hxO i).2.1 (Finset.mem_inter.mp (hz i)).1 hxQ (he.symm ▸ hyQ)
    have hC := (tr.mem_privateTriples.mp hQ).2.1
    have hc := hs i
    rw [h,hC] at hc
    omega
  let f (i : Fin 3) : tr.privateB.erase y := ⟨z i,Finset.mem_erase.mpr ⟨hyne i,(Finset.mem_inter.mp (hz i)).2⟩⟩
  have hf : Function.Injective f := by
    intro i j h
    have he : z i = z j := congrArg Subtype.val h
    exact hsep (S.pair_unique (hne i) (tr.vl_spec hxO i).1 (tr.vl_spec hxO j).1
      (tr.vl_spec hxO i).2.1 (Finset.mem_inter.mp (hz i)).1
      (tr.vl_spec hxO j).2.1 (he.symm ▸ (Finset.mem_inter.mp (hz j)).1))
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Finset.card_erase_of_mem hy,tr.card_privateB] at hcard
  simp at hcard

private theorem vl_is_core_exterior {x : Point} (hx : x ∉ tr.outside) (i : Fin 3) :
    tr.viaBRowLine x i ∈ ViaA.exteriorCoreLines tr := by
  obtain ⟨hS,hxL,heL⟩ := tr.vl_spec hx i
  have he := tr.extPoint_mem i
  have hi : ((tr.viaBRowLine x i) \ tr.outside).Nonempty := ⟨x,Finset.mem_sdiff.mpr ⟨hxL,hx⟩⟩
  by_cases h : 3 ≤ (tr.viaBRowLine x i).card
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS,h,⟨_,Finset.mem_inter.mpr ⟨heL,he⟩⟩,hi⟩)
  · have hmin := S.line_card_min hS
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,he,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hS,heL,hi⟩,by omega⟩⟩)

/-- If no point of the target triple has a lower exterior degree, two
pairwise disjoint exterior-core lines meeting the target admit one reserve. -/
theorem viaB_reserve_geometry {Q : Line} (hQ : Q ∈ tr.privateTriples) :
    (∃ x ∈ Q, (tr.viaBExterior.filter fun L => x ∈ L).card ≤ 2) ∨
    (∃ L M, L ∈ ViaA.exteriorCoreLines tr ∧ M ∈ ViaA.exteriorCoreLines tr ∧
      L ≠ M ∧ Disjoint L M ∧ (Q ∩ L).Nonempty ∧ (Q ∩ M).Nonempty) := by
  classical
  by_cases hlow : ∃ x ∈ Q, (tr.viaBExterior.filter fun L => x ∈ L).card ≤ 2
  · exact Or.inl hlow
  right
  obtain ⟨_,_,⟨x,hx⟩,⟨y,hy⟩,_⟩ := tr.mem_privateTriples.mp hQ
  obtain ⟨hxQ,hxA⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyQ,hyB⟩ := Finset.mem_inter.mp hy
  have hxO := ViaA.privateTriple_is_core tr hQ x hxQ
  have hyO := ViaA.privateTriple_is_core tr hQ y hyQ
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp (tr.privatePart_disjoint 0 1 (by decide)) hxA (h.symm ▸ hyB)
  have hsepₓ : Function.Injective (tr.viaBRowLine x) := Classical.byContradiction fun h =>
    hlow ⟨x,hxQ,tr.viaB_not_separate_le_two hxO h⟩
  have hsepᵧ : Function.Injective (tr.viaBRowLine y) := Classical.byContradiction fun h =>
    hlow ⟨y,hyQ,tr.viaB_not_separate_le_two hyO h⟩
  obtain ⟨i,hshort⟩ := tr.vl_short_at_privateA hQ hxA hyB hxQ hyQ hxO hsepₓ
  let L := tr.viaBRowLine x i
  let p := tr.viaBExtPoint i
  have hg₁ : L ∈ ViaA.exteriorCoreLines tr := tr.vl_is_core_exterior hxO i
  have hsL := tr.vl_spec hxO i
  have hyL : y ∉ L := by
    intro hyL
    have hEq := S.pair_unique hxy hsL.1 (tr.mem_privateTriples.mp hQ).1 hsL.2.1 hyL hxQ hyQ
    exact ViaA.privateTriple_is_core tr hQ _ (hEq ▸ hsL.2.2) (tr.extPoint_mem i)
  obtain ⟨j,k,hji,hki,hjk⟩ : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
    clear * - i
    revert i
    decide
  have jSpec := tr.vl_spec hyO j
  have kSpec := tr.vl_spec hyO k
  have hnoX (a : Fin 3) : x ∉ tr.viaBRowLine y a := by
    intro h
    have he := S.pair_unique hxy (tr.vl_spec hyO a).1 (tr.mem_privateTriples.mp hQ).1
      h (tr.vl_spec hyO a).2.1 hxQ hyQ
    exact ViaA.privateTriple_is_core tr hQ _ (he ▸ (tr.vl_spec hyO a).2.2) (tr.extPoint_mem a)
  have hnoP (a : Fin 3) (ha : a ≠ i) : p ∉ tr.viaBRowLine y a := by
    intro h
    exact ha.symm (tr.extPoint_inj (tr.vl_exterior_unique hyO hsepᵧ a h (tr.extPoint_mem i)))
  have hd : Disjoint L (tr.viaBRowLine y j) ∨ Disjoint L (tr.viaBRowLine y k) := by
    by_contra! h
    obtain ⟨u,huL,huJ⟩ := Finset.not_disjoint_iff.mp h.1
    obtain ⟨v,hvL,hvK⟩ := Finset.not_disjoint_iff.mp h.2
    have hun : u ≠ x := fun h => hnoX j (h ▸ huJ)
    have hup : u ≠ p := fun h => hnoP j hji (h ▸ huJ)
    have hvn : v ≠ x := fun h => hnoX k (h ▸ hvK)
    have hvp : v ≠ p := fun h => hnoP k hki (h ▸ hvK)
    have hxp : x ≠ p := fun h => hxO (h.symm ▸ tr.extPoint_mem i)
    have huv : u ≠ v := by
      intro he
      have huy : u ≠ y := fun huy => hyL (huy ▸ huL)
      exact hjk (hsepᵧ (S.pair_unique huy jSpec.1 kSpec.1 huJ jSpec.2.1 (he.symm ▸ hvK) kSpec.2.1))
    have hsub : ({x,p,u,v} : Line) ⊆ L := by
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      exacts [hsL.2.1,hsL.2.2,huL,hvL]
    have hsize := Finset.card_le_card hsub
    have hfour : ({x,p,u,v} : Line).card = 4 := by
      simp [hxp,hun.symm,hup.symm,hvn.symm,hvp.symm,huv]
    rw [hfour] at hsize
    change L.card ≤ 3 at hshort
    omega
  have out (a : Fin 3) (hd : Disjoint L (tr.viaBRowLine y a)) :
      ∃ M, L ∈ ViaA.exteriorCoreLines tr ∧ M ∈ ViaA.exteriorCoreLines tr ∧
        L ≠ M ∧ Disjoint L M ∧ (Q ∩ L).Nonempty ∧ (Q ∩ M).Nonempty := by
    refine ⟨tr.viaBRowLine y a,hg₁,tr.vl_is_core_exterior hyO a,?_,hd,
      ⟨x,Finset.mem_inter.mpr ⟨hxQ,hsL.2.1⟩⟩,⟨y,Finset.mem_inter.mpr ⟨hyQ,(tr.vl_spec hyO a).2.1⟩⟩⟩
    intro he
    exact hyL (he.symm ▸ (tr.vl_spec hyO a).2.1)
  obtain ⟨M,hM⟩ := hd.elim (out j) (out k)
  exact ⟨L,M,hM⟩

end EFLF3.Triangle
