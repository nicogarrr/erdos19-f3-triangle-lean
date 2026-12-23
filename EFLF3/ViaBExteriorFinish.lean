module

public import EFLF3.ViaBReserveGeometry

@[expose] public section

namespace EFLF3.Triangle

open F3ViaB
variable {S : LinearSpace} (tr : Triangle S)

private noncomputable def viaBOuterOnly : Finset Line := S.lines.filter fun L => L ⊆ tr.outside

private theorem viaB_ext_partition : tr.viaBExterior = ViaA.exteriorCoreLines tr ∪ tr.viaBOuterOnly := by
  classical
  ext L
  constructor
  · intro h
    obtain ⟨hS,hE⟩ := Finset.mem_filter.mp h
    by_cases ho : L ⊆ tr.outside
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS,ho⟩)
    have hi : (L \ tr.outside).Nonempty := by
      obtain ⟨v,hv,hout⟩ := Finset.not_subset.mp ho
      exact ⟨v,Finset.mem_sdiff.mpr ⟨hv,hout⟩⟩
    apply Finset.mem_union_left _
    by_cases h : 3 ≤ L.card
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS,h,hE,hi⟩)
    · have hm := S.line_card_min hS
      obtain ⟨v,hv⟩ := hE
      obtain ⟨hvL,hvo⟩ := Finset.mem_inter.mp hv
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,hvo,Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hS,hvL,hi⟩,by omega⟩⟩)
  · intro h
    rcases Finset.mem_union.mp h with hc | ho
    · exact Finset.mem_filter.mpr ⟨ViaA.exteriorCoreLines_subset tr hc,ViaA.exteriorCoreLines_meets_outside tr hc⟩
    · obtain ⟨hS,hsub⟩ := Finset.mem_filter.mp ho
      have hc := S.line_card_min hS
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
      exact Finset.mem_filter.mpr ⟨hS,⟨v,Finset.mem_inter.mpr ⟨hv,hsub hv⟩⟩⟩

private theorem core_exterior_not_outer {L : Line} (hL : L ∈ ViaA.exteriorCoreLines tr) :
    L ∉ tr.viaBOuterOnly := by
  intro ho
  have hi : (L \ tr.outside).Nonempty := by
    rcases Finset.mem_union.mp hL with h | h
    · exact (Finset.mem_filter.mp h).2.2.2
    · obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2
  obtain ⟨v,hv⟩ := hi
  exact (Finset.mem_sdiff.mp hv).2 ((Finset.mem_filter.mp ho).2 (Finset.mem_sdiff.mp hv).1)

private theorem outer_embedding : Nonempty (tr.viaBOuterOnly ↪ Fin 3) := by
  classical
  have hex (L : tr.viaBOuterOnly) : ∃ A : Finset Point, A ⊆ L.val ∧ A.card = 2 :=
    Finset.exists_subset_card_eq (S.line_card_min (Finset.mem_filter.mp L.property).1)
  let f (L : tr.viaBOuterOnly) : tr.outside.powersetCard 2 :=
    ⟨(hex L).choose,Finset.mem_powersetCard.mpr
      ⟨(hex L).choose_spec.1.trans (Finset.mem_filter.mp L.property).2,(hex L).choose_spec.2⟩⟩
  have hf : Function.Injective f := by
    intro L M h
    have he : (hex L).choose = (hex M).choose := congrArg Subtype.val h
    obtain ⟨x,y,hxy,hset⟩ := Finset.card_eq_two.mp (hex L).choose_spec.2
    have hL : ({x,y} : Line) ⊆ L.val := hset ▸ (hex L).choose_spec.1
    have hM : ({x,y} : Line) ⊆ M.val := (he ▸ hset) ▸ (hex M).choose_spec.1
    exact Subtype.ext (S.pair_unique hxy (Finset.mem_filter.mp L.property).1
      (Finset.mem_filter.mp M.property).1 (hL (by simp)) (hL (by simp)) (hM (by simp)) (hM (by simp)))
  have hc : Fintype.card ↥(tr.outside.powersetCard 2) = 3 := by
    rw [Fintype.card_coe,Finset.card_powersetCard,tr.card_outside]
    decide
  exact ⟨(⟨f,hf⟩ : tr.viaBOuterOnly ↪ tr.outside.powersetCard 2).trans (Fintype.equivFinOfCardEq hc).toEmbedding⟩

private theorem attach_outer (I : Fin 3 ↪ Fin 15) (P : Finset (Fin 15)) (hI : ∀ i, I i ∉ P)
    (c : Line → Fin 15) (hc : PartialProper (ViaA.exteriorCoreLines tr) c)
    (hcP : ∀ L ∈ ViaA.exteriorCoreLines tr, c L ∈ P) :
    ∃ f : Line → Fin 15, PartialProper tr.viaBExterior f ∧
      (∀ L ∈ tr.viaBExterior, f L ∈ P ∨ L ⊆ tr.outside) ∧
      (∀ L ∈ ViaA.exteriorCoreLines tr, f L = c L) := by
  classical
  obtain ⟨i⟩ := tr.outer_embedding
  let f (L : Line) := if h : L ∈ tr.viaBOuterOnly then I (i ⟨L,h⟩) else c L
  have hkeep (L : Line) (hL : L ∈ ViaA.exteriorCoreLines tr) : f L = c L := by
    simp only [f,dite_eq_right (tr.core_exterior_not_outer hL)]
  have hcol (L : Line) (hL : L ∈ tr.viaBOuterOnly) : f L = I (i ⟨L,hL⟩) := by simp [f,hL]
  refine ⟨f,?_,?_,hkeep⟩
  · rw [tr.viaB_ext_partition]
    intro L M hL hM hne hi
    rcases Finset.mem_union.mp hL with hL | hL <;> rcases Finset.mem_union.mp hM with hM | hM
    · rw [hkeep L hL,hkeep M hM]; exact hc hL hM hne hi
    · rw [hkeep L hL,hcol M hM]
      exact fun h => hI _ (h ▸ hcP L hL)
    · rw [hcol L hL,hkeep M hM]
      exact fun h => hI _ (h.symm ▸ hcP M hM)
    · rw [hcol L hL,hcol M hM]
      exact fun h => hne (congrArg Subtype.val (i.injective (I.injective h)))
  · intro L hL
    rw [tr.viaB_ext_partition] at hL
    rcases Finset.mem_union.mp hL with hL | hL
    · rw [hkeep L hL]; exact Or.inl (hcP L hL)
    · exact Or.inr (Finset.mem_filter.mp hL).2

private noncomputable def viaBHit (Q : Line) : Finset Line :=
  tr.viaBExterior.filter fun L => (Q ∩ L).Nonempty

private theorem hit_eq_row_union (Q : Line) : tr.viaBHit Q =
    Q.biUnion (fun x => tr.viaBExterior.filter fun L => x ∈ L) := by
  classical
  ext L
  constructor
  · intro hL
    obtain ⟨hL,⟨x,hx⟩⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_biUnion.mpr ⟨x,(Finset.mem_inter.mp hx).1,Finset.mem_filter.mpr ⟨hL,(Finset.mem_inter.mp hx).2⟩⟩
  · intro hL
    obtain ⟨x,hx,hxL⟩ := Finset.mem_biUnion.mp hL
    obtain ⟨he,hi⟩ := Finset.mem_filter.mp hxL
    exact Finset.mem_filter.mpr ⟨he,⟨x,Finset.mem_inter.mpr ⟨hx,hi⟩⟩⟩

private theorem hit_card {Q : Line} (hQ : Q ∈ tr.privateTriples) : (tr.viaBHit Q).card ≤ 9 := by
  classical
  have hc := (tr.mem_privateTriples.mp hQ).2.1
  obtain ⟨a,b,c,_,_,_,rfl⟩ := Finset.card_eq_three.mp hc
  rw [tr.hit_eq_row_union]
  simp only [Finset.biUnion_insert,Finset.singleton_biUnion]
  have ha := tr.viaB_exterior_at_most_three (ViaA.privateTriple_is_core tr hQ a (by simp))
  have hb := tr.viaB_exterior_at_most_three (ViaA.privateTriple_is_core tr hQ b (by simp))
  have hc := tr.viaB_exterior_at_most_three (ViaA.privateTriple_is_core tr hQ c (by simp))
  refine (Finset.card_union_le _ _).trans ?_
  have hbc := Finset.card_union_le (tr.viaBExterior.filter fun L => b ∈ L)
    (tr.viaBExterior.filter fun L => c ∈ L)
  omega

private theorem hit_card_low {Q : Line} (hQ : Q ∈ tr.privateTriples) {a : Point} (ha : a ∈ Q)
    (hal : (tr.viaBExterior.filter fun L => a ∈ L).card ≤ 2) : (tr.viaBHit Q).card ≤ 8 := by
  classical
  have htwo : (Q.erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha,(tr.mem_privateTriples.mp hQ).2.1]
  obtain ⟨b,c,_,he⟩ := Finset.card_eq_two.mp htwo
  have hset : Q = {a,b,c} := by rw [← Finset.insert_erase ha,he]
  have hb := tr.viaB_exterior_at_most_three (ViaA.privateTriple_is_core tr hQ b (by rw [hset]; simp))
  have hc := tr.viaB_exterior_at_most_three (ViaA.privateTriple_is_core tr hQ c (by rw [hset]; simp))
  rw [tr.hit_eq_row_union,hset]
  simp only [Finset.biUnion_insert,Finset.singleton_biUnion]
  refine (Finset.card_union_le _ _).trans ?_
  have hbc := Finset.card_union_le (tr.viaBExterior.filter fun L => b ∈ L)
    (tr.viaBExterior.filter fun L => c ∈ L)
  omega

private theorem hit_card_colour_duplicate {Q L M : Line} (hQ : Q ∈ tr.privateTriples)
    (hL : L ∈ tr.viaBHit Q) (hM : M ∈ tr.viaBHit Q) (hne : L ≠ M)
    (f : Line → Fin 15) (heq : f L = f M) : ((tr.viaBHit Q).image f).card ≤ 8 := by
  classical
  have hsubset : (tr.viaBHit Q).image f ⊆ ((tr.viaBHit Q).erase L).image f := by
    intro c hc
    obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hc
    by_cases h : K = L
    · subst K
      rw [heq]
      exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne.symm,hM⟩)
    · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h,hK⟩)
  refine (Finset.card_le_card hsubset).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_erase_of_mem hL]
  have := tr.hit_card hQ
  omega

private theorem available_from_hit (P : Finset (Fin 15)) (hP : P.card = 12)
    (f : Line → Fin 15) (Q : Line) (k : Nat) (h : ((tr.viaBHit Q).image f).card ≤ 12-k)
    (hk : k ≤ 12) : k ≤ (available P tr.viaBExterior f Q).card := by
  have hh := Finset.card_sdiff_add_card_inter P ((tr.viaBHit Q).image f)
  have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := P) (s₂ := (tr.viaBHit Q).image f))
  change k ≤ (P \ ((tr.viaBHit Q).image f)).card
  omega

/-- Prepare the exterior with four surviving colours at a designated private triple,
and three at every other private triple. -/
theorem viaB_exterior_prepared (I : Fin 3 ↪ Fin 15) (P : Finset (Fin 15)) (hP : P.card = 12)
    (hI : ∀ i, I i ∉ P) (boost : Option Line)
    (hb : ∀ L, boost = some L → L ∈ tr.privateTriples) :
    ∃ pre : Line → Fin 15, PartialProper tr.viaBExterior pre ∧
      (∀ L ∈ tr.viaBExterior, pre L ∈ P ∨ L ⊆ tr.outside) ∧
      (∀ L ∈ tr.privateTriples, 3 + (if boost = some L then 1 else 0) ≤
        (available P tr.viaBExterior pre L).card) := by
  classical
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  have hthree (f : Line → Fin 15) (Q : Line) (hQ : Q ∈ tr.privateTriples) :
      3 ≤ (available P tr.viaBExterior f Q).card :=
    tr.available_from_hit P hP f Q 3 (Finset.card_image_le.trans (tr.hit_card hQ)) (by decide)
  have hplain : ∃ f : Line → Fin 15, PartialProper tr.viaBExterior f ∧
      (∀ L ∈ tr.viaBExterior, f L ∈ P ∨ L ⊆ tr.outside) := by
    obtain ⟨c,hc,hcP,_⟩ := ViaA.viaB_colour_with_reserve tr P hP r hr ∅ (by simp) (by simp)
    obtain ⟨f,hf,hfP,_⟩ := tr.attach_outer I P hI c hc hcP
    exact ⟨f,hf,hfP⟩
  cases boost with
  | none =>
    obtain ⟨f,hf,hfP⟩ := hplain
    exact ⟨f,hf,hfP,by simpa using hthree f⟩
  | some Q =>
    have hQ := hb Q rfl
    have hboost : ∃ f : Line → Fin 15, PartialProper tr.viaBExterior f ∧
        (∀ L ∈ tr.viaBExterior, f L ∈ P ∨ L ⊆ tr.outside) ∧
        ((tr.viaBHit Q).image f).card ≤ 8 := by
      rcases tr.viaB_reserve_geometry hQ with ⟨a,ha,hal⟩ | ⟨L,M,hL,hM,hne,hd,hQL,hQM⟩
      · obtain ⟨f,hf,hfP⟩ := hplain
        exact ⟨f,hf,hfP,Finset.card_image_le.trans (tr.hit_card_low hQ ha hal)⟩
      · let R : Finset Line := {L,M}
        have hR : R ⊆ ViaA.exteriorCoreLines tr := by
          intro K hK
          simp only [R,Finset.mem_insert,Finset.mem_singleton] at hK
          rcases hK with rfl | rfl <;> assumption
        have hRd : (R : Set Line).PairwiseDisjoint id := by
          intro A hA B hB hAB
          simp only [Finset.mem_coe,R,Finset.mem_insert,Finset.mem_singleton] at hA hB
          rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
          · exact False.elim (hAB rfl)
          · exact hd
          · exact hd.symm
          · exact False.elim (hAB rfl)
        obtain ⟨c,hc,hcP,hcr⟩ := ViaA.viaB_colour_with_reserve tr P hP r hr R hR hRd
        obtain ⟨f,hf,hfP,hkeep⟩ := tr.attach_outer I P hI c hc hcP
        have hL' : L ∈ tr.viaBHit Q := Finset.mem_filter.mpr
          ⟨tr.viaB_ext_partition.symm ▸ Finset.mem_union_left _ hL,hQL⟩
        have hM' : M ∈ tr.viaBHit Q := Finset.mem_filter.mpr
          ⟨tr.viaB_ext_partition.symm ▸ Finset.mem_union_left _ hM,hQM⟩
        have he : f L = f M := by rw [hkeep L hL,hkeep M hM,hcr L (by simp [R]),hcr M (by simp [R])]
        exact ⟨f,hf,hfP,tr.hit_card_colour_duplicate hQ hL' hM' hne f he⟩
    obtain ⟨f,hf,hfP,hfour⟩ := hboost
    refine ⟨f,hf,hfP,?_⟩
    intro L hL
    by_cases h : Q = L
    · subst L
      simpa using tr.available_from_hit P hP f Q 4 hfour (by decide)
    · simpa [h] using hthree f L hL

/-- Vía B proves the full nonempty small-core cut, including all exterior profiles. -/
theorem viaB_nonempty_cut (ht : 0 < tr.T) (hT : tr.T ≤ 6) : Colourable15 S := by
  let I : Fin 3 ↪ Fin 15 := ⟨fun i => ⟨i.val,by have := i.isLt; omega⟩,fun _ _ h => Fin.ext (congrArg (fun x : Fin 15 => x.val) h)⟩
  let P : Finset (Fin 15) := Finset.univ.filter (fun c : Fin 15 => 3 ≤ c.val)
  have hP : P.card = 12 := by decide
  have hI (i : Fin 3) : I i ∉ P := by
    intro h
    have hi := (Finset.mem_filter.mp h).2
    change 3 ≤ i.val at hi
    omega
  exact tr.viaB_nonempty_from_exterior ht hT I P hP hI (tr.viaB_exterior_prepared I P hP hI)

end EFLF3.Triangle
