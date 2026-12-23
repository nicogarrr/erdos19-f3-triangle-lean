module

public import EFLF3.ViaBReservedRow
public import EFLF3.ViaA.Bridge

@[expose] public section

namespace EFLF3.ViaA

open F3ViaB
variable {S : LinearSpace} (tr : Triangle S)

/-- The priority greedy step is valid on every subfamily of the long lines, and
needs only eleven colours when long reserve lines are omitted. -/
theorem viaB_long_subset_colouring (P : Finset (Fin 15)) (hP : 11 ≤ P.card)
    (F : Finset Line) (hF : F ⊆ exteriorCoreLong tr) :
    ∃ c, PartialProper F c ∧ ∀ L ∈ F, c L ∈ P := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hn : F.Nonempty
    · obtain ⟨L,hL,hmax⟩ := Finset.exists_max_image F (exteriorPriority tr) hn
      let D := F.erase L
      have hd : D ⊆ F := Finset.erase_subset _ _
      obtain ⟨f,hf,hfP⟩ := ih D (Finset.erase_ssubset hL) (hd.trans hF)
      have hdeg := model_exterior_long_degree tr D (hd.trans hF) (hF hL) (Finset.notMem_erase _ _)
        (fun M hM => hmax M (hd hM))
      have hblocked : (((D.filter fun M => (L ∩ M).Nonempty).image f) ∩ P).card ≤ 10 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_image_le.trans hdeg)
      have hav : (available P D f L).Nonempty := by
        apply Finset.card_pos.mp
        rw [available,Finset.card_sdiff]
        omega
      obtain ⟨k,hk⟩ := hav
      let E : Finset Line := {L}
      have hdis : Disjoint D E := by
        apply Finset.disjoint_left.mpr
        intro M hM hME
        have he : M = L := Finset.mem_singleton.mp hME
        exact (Finset.mem_erase.mp hM).1 he
      have hx : HasListColouring (fun X Y : E => X ≠ Y ∧ (X.val ∩ Y.val).Nonempty)
          (fun X => available P D f X.val) := by
        refine ⟨fun _ => k,?_,?_⟩
        · intro X
          have h : X.val = L := Finset.mem_singleton.mp X.property
          change k ∈ available P D f X.val
          rw [h]
          exact hk
        · rintro X Y ⟨hne,_⟩
          exact False.elim (hne (Subtype.ext ((Finset.mem_singleton.mp X.property).trans
            (Finset.mem_singleton.mp Y.property).symm)))
      obtain ⟨c,hc,hkeep,hnew⟩ := extend_of_lists P D E f hf hdis hx
      have he : D ∪ E = F := by
        rw [show D ∪ E = insert L (F.erase L) by ext t; simp [D,E]]
        exact Finset.insert_erase hL
      refine ⟨c,he ▸ hc,?_⟩
      intro M hM
      have hM' : M ∈ D ∪ E := he.symm ▸ hM
      rcases Finset.mem_union.mp hM' with hM' | hM'
      · rw [hkeep M hM']; exact hfP M hM'
      · exact hnew M hM'
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => 0, by simp [PartialProper],by simp⟩

private theorem rowPair_mem_general (p : Point) (L : Line) (h : L ∈ rowPairs tr p) :
    L ∈ S.lines ∧ p ∈ L := by
  have ht := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
  exact ⟨ht.1, ht.2.1⟩

private theorem rowPair_one_outside' {p : Point} (hp : p ∈ tr.outside)
    {L : Line} (hL : L ∈ rowPairs tr p) {q : Point} (hq : q ∈ tr.outside) (hqL : q ∈ L) : p = q := by
  have hc := Finset.mem_filter.mp hL
  obtain ⟨_, hpL, x, hx⟩ := Finset.mem_filter.mp hc.1
  obtain ⟨hxL, hxO⟩ := Finset.mem_sdiff.mp hx
  by_contra hpq
  have hxp : x ≠ p := fun h => hxO (h ▸ hp)
  have hxq : x ≠ q := fun h => hxO (h ▸ hq)
  have hsub : ({x,p,q} : Finset Point) ⊆ L := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have hcard : ({x,p,q} : Finset Point).card = 3 :=
    Finset.card_eq_three.mpr ⟨x,p,q,hxp,hxq,hpq,rfl⟩
  have h := Finset.card_le_card hsub
  rw [hcard, hc.2] at h
  omega

/-- Complete all rows from one already proper assignment of the long lines and
fixed reserve lines. The reserve family can have many lines, but no two may meet,
which guarantees at most one reserved pair in a row. -/
theorem viaB_colour_reserved_pairs (P : Finset (Fin 15)) (hP : P.card = 12)
    (R : Finset Line) (hR : R ⊆ exteriorCoreLines tr)
    (hRdis : (R : Set Line).PairwiseDisjoint id)
    (f : Line → Fin 15) (hf : PartialProper (exteriorCoreLong tr ∪ R) f)
    (hfP : ∀ L ∈ exteriorCoreLong tr ∪ R, f L ∈ P) :
    ∃ c, PartialProper (exteriorCoreLines tr) c ∧
      (∀ L ∈ exteriorCoreLines tr, c L ∈ P) ∧ ∀ L ∈ exteriorCoreLong tr ∪ R, c L = f L := by
  classical
  let base := exteriorCoreLong tr ∪ R
  let stage (Q : Finset Point) := base ∪ Q.biUnion (fun p => rowPairs tr p \ R)
  have hstage (Q : Finset Point) (hQ : Q ⊆ tr.outside) :
      ∃ c, PartialProper (stage Q) c ∧ (∀ L ∈ stage Q, c L ∈ P) ∧ ∀ L ∈ base, c L = f L := by
    induction Q using Finset.induction_on with
    | empty => exact ⟨f,by simpa [stage] using hf,by simpa [stage,base] using hfP,fun _ _ => rfl⟩
    | @insert p Q hpQ ih =>
      have hp := hQ (Finset.mem_insert_self p Q)
      obtain ⟨c,hc,hcp,hkeep⟩ := ih ((Finset.subset_insert p Q).trans hQ)
      let D := stage Q
      let E := rowPairs tr p \ R
      let fixed := rowPairs tr p ∩ R
      have hfixed : fixed.card ≤ 1 := Finset.card_le_one.mpr (by
        intro L hL M hM
        obtain ⟨hLp,hLr⟩ := Finset.mem_inter.mp hL
        obtain ⟨hMp,hMr⟩ := Finset.mem_inter.mp hM
        by_contra hn
        exact Finset.disjoint_left.mp (hRdis hLr hMr hn)
          (rowPair_mem_general tr p L hLp).2 (rowPair_mem_general tr p M hMp).2)
      have hDcore : D ⊆ exteriorCoreLines tr := by
        intro L hL
        rcases Finset.mem_union.mp hL with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact Finset.mem_union_left _ h
          · exact hR h
        · obtain ⟨q,hq,hqL⟩ := Finset.mem_biUnion.mp h
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨q,hQ (Finset.mem_insert_of_mem hq),(Finset.mem_sdiff.mp hqL).1⟩)
      have hDS : D ⊆ S.lines := fun L hL => exteriorCoreLines_subset tr (hDcore hL)
      have hDE (L : Line) (hL : L ∈ D) := exteriorCoreLines_meets_outside tr (hDcore hL)
      have hrow : D.filter (fun L => p ∈ L) = rowLong tr p ∪ fixed := by
        ext L
        constructor
        · rintro hL
          obtain ⟨hD,hpL⟩ := Finset.mem_filter.mp hL
          have heCore := hDcore hD
          rcases Finset.mem_union.mp heCore with hlong | hpair
          · obtain ⟨hS,hc,_,hinter⟩ := Finset.mem_filter.mp hlong
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hS,hpL,hinter⟩,hc⟩)
          · obtain ⟨q,hq,hqL⟩ := Finset.mem_biUnion.mp hpair
            have he := rowPair_one_outside' tr hq hqL hp hpL
            subst q
            apply Finset.mem_union_right _
            refine Finset.mem_inter.mpr ⟨hqL,?_⟩
            rcases Finset.mem_union.mp hD with hB | hOld
            · rcases Finset.mem_union.mp hB with hLong | hR
              · have h₁ := (Finset.mem_filter.mp hLong).2.1
                have h₂ := (Finset.mem_filter.mp hqL).2
                omega
              · exact hR
            · obtain ⟨q,hq,hqL'⟩ := Finset.mem_biUnion.mp hOld
              have h := rowPair_one_outside' tr (hQ (Finset.mem_insert_of_mem hq))
                (Finset.mem_sdiff.mp hqL').1 hp hpL
              exact False.elim (hpQ (h ▸ hq))
        · intro hL
          rcases Finset.mem_union.mp hL with h | h
          · obtain ⟨haux,hc⟩ := Finset.mem_filter.mp h
            obtain ⟨hs,hpL,hinter⟩ := Finset.mem_filter.mp haux
            have hl : L ∈ exteriorCoreLong tr := Finset.mem_filter.mpr
              ⟨hs,hc,⟨p,Finset.mem_inter.mpr ⟨hpL,hp⟩⟩,hinter⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hl),hpL⟩
          · obtain ⟨hP,hR⟩ := Finset.mem_inter.mp h
            exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hR),
              (rowPair_mem_general tr p L hP).2⟩
      have hd : Disjoint D E := Finset.disjoint_left.mpr (by
        intro L hL hE
        obtain ⟨hLp,hLn⟩ := Finset.mem_sdiff.mp hE
        have hr : L ∈ D.filter fun L => p ∈ L := Finset.mem_filter.mpr ⟨hL,(rowPair_mem_general tr p L hLp).2⟩
        rw [hrow] at hr
        rcases Finset.mem_union.mp hr with hl | hfix
        · have hc := (Finset.mem_filter.mp hl).2
          have hc' := (Finset.mem_filter.mp hLp).2
          omega
        · exact hLn (Finset.mem_inter.mp hfix).2)
      have hEeq : rowPairs tr p \ fixed = E := by
        ext L
        simp only [E,fixed,Finset.mem_sdiff,Finset.mem_inter]
        tauto
      obtain ⟨g,hg,hgP⟩ := viaB_reserved_row_hall tr hp D hDS hDE fixed Finset.inter_subset_left
        hfixed hrow P hP c hcp hc
      let toU (L : E) : ↥(rowPairs tr p \ fixed) := ⟨L.val,hEeq.symm ▸ L.property⟩
      have hex : HasListColouring (fun L M : E => L ≠ M ∧ (L.val ∩ M.val).Nonempty)
          (fun L => available P D c L.val) := by
        refine ⟨fun L => g (toU L),?_,fun L M h he => h.1 (Subtype.ext
          (congrArg (fun X : ↥(rowPairs tr p \ fixed) => X.val) (hg he)))⟩
        intro L
        refine Finset.mem_sdiff.mpr ⟨(hgP (toU L)).1,?_⟩
        intro h
        obtain ⟨M,hM,he⟩ := Finset.mem_image.mp h
        obtain ⟨hm,hi⟩ := Finset.mem_filter.mp hM
        exact (hgP (toU L)).2 M hm hi he.symm
      obtain ⟨c',hc',hc'keep,hc'P⟩ := extend_of_lists P D E c hc hd hex
      have hsplit : stage (insert p Q) = D ∪ E := by
        simp only [stage,D,E,Finset.biUnion_insert]
        ac_rfl
      refine ⟨c',hsplit.symm ▸ hc',?_,?_⟩
      · intro L hL
        rw [hsplit] at hL
        rcases Finset.mem_union.mp hL with hL | hL
        · rw [hc'keep L hL]; exact hcp L hL
        · exact hc'P L hL
      · intro L hL
        rw [hc'keep L (Finset.mem_union_left _ hL),hkeep L hL]
  have hAll : stage tr.outside = exteriorCoreLines tr := by
    ext L
    constructor
    · intro hL
      rcases Finset.mem_union.mp hL with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact Finset.mem_union_left _ h
        · exact hR h
      · obtain ⟨p,hp,hl⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hp,(Finset.mem_sdiff.mp hl).1⟩)
    · intro hL
      rcases Finset.mem_union.mp hL with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · by_cases hr : L ∈ R
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hr)
        · obtain ⟨p,hp,hl⟩ := Finset.mem_biUnion.mp h
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_sdiff.mpr ⟨hl,hr⟩⟩)
  simpa only [hAll] using hstage tr.outside (Finset.Subset.refl _)

/-- A single reserve colour can be assigned to any pairwise disjoint family of
exterior-core lines before any other exterior colours are chosen. -/
theorem viaB_colour_with_reserve (P : Finset (Fin 15)) (hP : P.card = 12)
    (r : Fin 15) (hr : r ∈ P) (R : Finset Line) (hR : R ⊆ exteriorCoreLines tr)
    (hRdis : (R : Set Line).PairwiseDisjoint id) :
    ∃ c, PartialProper (exteriorCoreLines tr) c ∧ (∀ L ∈ exteriorCoreLines tr, c L ∈ P) ∧
      ∀ L ∈ R, c L = r := by
  classical
  let F := exteriorCoreLong tr \ R
  obtain ⟨f,hf,hfP⟩ := viaB_long_subset_colouring tr (P.erase r) (by
    rw [Finset.card_erase_of_mem hr,hP]) F Finset.sdiff_subset
  let c (L : Line) := if L ∈ R then r else f L
  have hc (L : Line) (hL : L ∈ F) : c L = f L := by simp [c,(Finset.mem_sdiff.mp hL).2]
  have hr' (L : Line) (hL : L ∈ R) : c L = r := by simp [c,hL]
  have hFR : exteriorCoreLong tr ∪ R = F ∪ R := by
    ext L
    simp only [F,Finset.mem_union,Finset.mem_sdiff]
    tauto
  have hcP (L : Line) (hL : L ∈ exteriorCoreLong tr ∪ R) : c L ∈ P := by
    rw [hFR] at hL
    rcases Finset.mem_union.mp hL with h | h
    · rw [hc L h]; exact (Finset.mem_erase.mp (hfP L h)).2
    · rw [hr' L h]; exact hr
  have hcProp : PartialProper (exteriorCoreLong tr ∪ R) c := by
    rw [hFR]
    intro L M hL hM hne hi
    rcases Finset.mem_union.mp hL with hL | hL <;> rcases Finset.mem_union.mp hM with hM | hM
    · rw [hc L hL,hc M hM]; exact hf hL hM hne hi
    · rw [hc L hL,hr' M hM]; exact (Finset.mem_erase.mp (hfP L hL)).1
    · rw [hr' L hL,hc M hM]; exact (Finset.mem_erase.mp (hfP M hM)).1.symm
    · obtain ⟨p,hp⟩ := hi
      exact False.elim (Finset.disjoint_left.mp (hRdis hL hM hne) (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hp).2)
  obtain ⟨g,hg,hgP,hkeep⟩ := viaB_colour_reserved_pairs tr P hP R hR hRdis c hcProp hcP
  exact ⟨g,hg,hgP,fun L hL => (hkeep L (Finset.mem_union_right _ hL)).trans (hr' L hL)⟩

end EFLF3.ViaA
