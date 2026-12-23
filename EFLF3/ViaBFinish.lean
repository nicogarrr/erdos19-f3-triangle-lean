module

public import EFLF3.ViaBAnchorPhase

@[expose] public section

namespace EFLF3.Triangle

open F3ViaB
variable {S : LinearSpace} (tr : Triangle S)

noncomputable def viaBExterior : Finset Line := S.lines.filter fun L => (L ∩ tr.outside).Nonempty

theorem viaBBase_eq : tr.viaBBase = tr.viaBExterior ∪ tr.privateTriples := by
  ext L
  constructor
  · intro h
    obtain ⟨hs,h | h⟩ := Finset.mem_filter.mp h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,h⟩)
    · exact Finset.mem_union_right _ h
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,Or.inl (Finset.mem_filter.mp h).2⟩
    · exact Finset.mem_filter.mpr ⟨(tr.mem_privateTriples.mp h).1,Or.inr h⟩

theorem viaB_exterior_disjoint_private : Disjoint tr.viaBExterior tr.privateTriples := by
  apply Finset.disjoint_left.mpr
  intro L hE hP
  obtain ⟨a,rfl⟩ := tr.exists_coreLine L hP
  obtain ⟨p,hp⟩ := (Finset.mem_filter.mp hE).2
  obtain ⟨hpL,hpO⟩ := Finset.mem_inter.mp hp
  obtain ⟨i,rfl⟩ := tr.mem_coreLine.mp hpL
  exact tr.viaBPrivate_not_outside i _ hpO

theorem viaB_before_residual_disjoint (m : List Edge) :
    Disjoint (tr.viaBBase ∪ tr.viaBAnchored m) (tr.viaBRemaining m) := by
  apply Finset.disjoint_left.mpr
  intro L hD hR
  obtain ⟨_,hc,hi,hn⟩ := Finset.mem_filter.mp hR
  rcases Finset.mem_union.mp hD with hD | hD
  · rcases (Finset.mem_filter.mp hD).2 with ⟨p,hp⟩ | hP
    · exact hi p (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hp).2
    · have h := (tr.mem_privateTriples.mp hP).2.1
      omega
  · rcases Finset.mem_union.mp hD with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      rw [tr.viaBAnchor_card i] at hc
      omega
    · exact hn h

/-- Their union is every real line in the linear space. -/
theorem viaB_all_lines (m : List Edge) : (tr.viaBBase ∪ tr.viaBAnchored m) ∪ tr.viaBRemaining m = S.lines := by
  ext L
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact tr.viaB_anchored_subset h
    · exact (Finset.mem_filter.mp h).1
  · intro hL
    by_cases hbase : L ∈ tr.viaBBase
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hbase)
    by_cases hanch : L ∈ tr.viaBAnchored m
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hanch)
    apply Finset.mem_union_right _
    have hE : ¬ (L ∩ tr.outside).Nonempty := fun h => hbase (Finset.mem_filter.mpr ⟨hL,Or.inl h⟩)
    have hT : L ∉ tr.privateTriples := fun h => hbase (Finset.mem_filter.mpr ⟨hL,Or.inr h⟩)
    have hA (i : Fin 3) : L ≠ tr.viaBAnchor i := fun h => hanch
      (Finset.mem_union_left _ (h.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hM : L ∉ tr.viaBAnchorMatched m := fun h => hanch (Finset.mem_union_right _ h)
    have hc : L.card = 2 := by
      have hmin := S.line_card_min hL
      by_contra h
      rcases tr.long_line_partition hL (hA 0) (hA 1) (hA 2) (by omega) with ht | he
      · exact hT ht
      · exact hE (tr.mem_exteriorLongLines.mp he).2.2
    exact Finset.mem_filter.mpr ⟨hL,hc,fun p hp ho => hE ⟨p,Finset.mem_inter.mpr ⟨hp,ho⟩⟩,hM⟩

/-- Interior point incidence with exterior lines is bounded by the three
possible exterior neighbours. This includes multi-exterior lines. -/
theorem viaB_exterior_at_most_three {x : Point} (hx : x ∉ tr.outside) :
    (tr.viaBExterior.filter fun L => x ∈ L).card ≤ 3 := by
  classical
  let E := tr.viaBExterior.filter fun L => x ∈ L
  have hw (L : E) : ∃ v ∈ tr.outside, v ∈ L.val := by
    obtain ⟨v,hv⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp L.property).1).2
    exact ⟨v,(Finset.mem_inter.mp hv).2,(Finset.mem_inter.mp hv).1⟩
  let f (L : E) : tr.outside := ⟨(hw L).choose,(hw L).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro L M he
    have hz := congrArg Subtype.val he
    have hn : x ≠ (f L).val := fun h => hx (h.symm ▸ (f L).property)
    apply Subtype.ext
    exact S.pair_unique hn (Finset.mem_filter.mp (Finset.mem_filter.mp L.property).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp M.property).1).1
      (Finset.mem_filter.mp L.property).2 (hw L).choose_spec.2
      (Finset.mem_filter.mp M.property).2 (hz.symm ▸ (hw M).choose_spec.2)
  exact (Finset.card_le_card_of_injective hf).trans (Nat.le_of_eq tr.card_outside)

private theorem viaB_base_available (P : Finset (Fin 15)) (hP : P.card = 12) (f : Line → Fin 15)
    {x y : Point} (hx : x ∉ tr.outside) (hy : y ∉ tr.outside) :
    6 - (tr.privateTriples.filter fun L => x ∈ L).card - (tr.privateTriples.filter fun L => y ∈ L).card ≤
      (available P tr.viaBBase f {x,y}).card := by
  let Eₓ := tr.viaBExterior.filter fun L => x ∈ L
  let Eᵧ := tr.viaBExterior.filter fun L => y ∈ L
  let Tₓ := tr.privateTriples.filter fun L => x ∈ L
  let Tᵧ := tr.privateTriples.filter fun L => y ∈ L
  let F := tr.viaBBase.filter fun M => (({x,y} : Line) ∩ M).Nonempty
  have hs : F ⊆ (Eₓ ∪ Eᵧ) ∪ (Tₓ ∪ Tᵧ) := by
    intro L hL
    obtain ⟨hL,⟨p,hp⟩⟩ := Finset.mem_filter.mp hL
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_inter.mp hp
    rw [tr.viaBBase_eq] at hL
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp₁
    rcases Finset.mem_union.mp hL with he | ht <;> rcases hp₁ with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,hp₂⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,hp₂⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,hp₂⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht,hp₂⟩))
  have he₁ : Eₓ.card ≤ 3 := tr.viaB_exterior_at_most_three hx
  have he₂ : Eᵧ.card ≤ 3 := tr.viaB_exterior_at_most_three hy
  have h₁ := Finset.card_union_le Eₓ Eᵧ
  have h₂ := Finset.card_union_le Tₓ Tᵧ
  have h₃ := Finset.card_union_le (Eₓ ∪ Eᵧ) (Tₓ ∪ Tᵧ)
  have h₄ := Finset.card_le_card hs
  have h₅ : (F.image f ∩ P).card ≤ F.card :=
    (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_image_le
  change 6 - Tₓ.card - Tᵧ.card ≤ (P \ F.image f).card
  rw [Finset.card_sdiff,hP]
  omega

private theorem available_ignore_anchors {P : Finset (Fin 15)} {m : List Edge} {f : Line → Fin 15}
    (h : ∀ L ∈ tr.viaBAnchored m, f L ∉ P) (Z : Line) :
    available P (tr.viaBBase ∪ tr.viaBAnchored m) f Z = available P tr.viaBBase f Z := by
  apply Finset.Subset.antisymm (available_mono Finset.subset_union_left)
  intro c hc
  obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hc
  refine Finset.mem_sdiff.mpr ⟨hp,?_⟩
  intro hb
  obtain ⟨M,hM,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hM,hi⟩ := Finset.mem_filter.mp hM
  rcases Finset.mem_union.mp hM with hM | hM
  · exact hn (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hM,hi⟩))
  · exact h M hM hp

/-- Complete all geometric lines once the exterior/ternary base is properly
coloured and the chosen finite residual is list-colourable. -/
theorem viaB_finish_from_base {m : List Edge} (hm : m ∈ matchings)
    (I : Fin 3 ↪ Fin 15) (P : Finset (Fin 15)) (hP : P.card = 12) (hI : ∀ i, I i ∉ P)
    (pre : Line → Fin 15) (hp : PartialProper tr.viaBBase pre)
    (hp' : ∀ L ∈ tr.viaBBase, pre L ∈ P ∨ L ⊆ tr.outside)
    (hcolour : ∀ F : Edge → List Nat,
      (∀ e ∈ residual tr.viaBPrivateFamily m, (F e.1).Nodup) →
      (∀ e ∈ residual tr.viaBPrivateFamily m, e.2 ≤ (F e.1).length) →
      ∃ c, ListColouring (residual tr.viaBPrivateFamily m) F c) : Colourable15 S := by
  obtain ⟨f,hf,_,hfa⟩ := tr.viaB_extend_anchored hm I P hI pre hp hp'
  have hv : ∀ e k, (e,k) ∈ residual tr.viaBPrivateFamily m →
      tr.viaBPairLine e ∈ tr.viaBRemaining m →
      k ≤ (available P (tr.viaBBase ∪ tr.viaBAnchored m) f (tr.viaBPairLine e)).card := by
    intro e k he hline
    obtain ⟨_,_,ho,_⟩ := Finset.mem_filter.mp hline
    have hx := ho _ (show tr.viaBPointOf e.1 ∈ tr.viaBPairLine e by simp [viaBPairLine])
    have hy := ho _ (show tr.viaBPointOf e.2 ∈ tr.viaBPairLine e by simp [viaBPairLine])
    have hignore (L : Line) (hL : L ∈ tr.viaBAnchored m) : f L ∉ P := by
      obtain ⟨i,heq⟩ := hfa L hL
      rw [heq]
      exact hI i
    rw [tr.available_ignore_anchors hignore,tr.viaB_requirement_geometry he]
    exact tr.viaB_base_available P hP f hx hy
  obtain ⟨g,hg,_,_⟩ := tr.viaB_extend_residual m P (tr.viaBBase ∪ tr.viaBAnchored m) f
    (by omega) hf (tr.viaB_before_residual_disjoint m) hcolour hv
  rw [tr.viaB_all_lines m] at hg
  exact ⟨g,hg⟩

/-- Nonempty small core: the only remaining input is the proper exterior
colouring giving the optional target a fourth colour. -/
theorem viaB_nonempty_from_exterior (ht : 0 < tr.T) (hT : tr.T ≤ 6)
    (I : Fin 3 ↪ Fin 15) (P : Finset (Fin 15)) (hP : P.card = 12) (hI : ∀ i, I i ∉ P)
    (hexterior : ∀ boost : Option Line, (∀ L, boost = some L → L ∈ tr.privateTriples) →
      ∃ pre : Line → Fin 15, PartialProper tr.viaBExterior pre ∧
        (∀ L ∈ tr.viaBExterior, pre L ∈ P ∨ L ⊆ tr.outside) ∧
        (∀ L ∈ tr.privateTriples, 3 + (if boost = some L then 1 else 0) ≤
          (available P tr.viaBExterior pre L).card)) : Colourable15 S := by
  obtain ⟨m,hm,hcolour⟩ := tr.viaB_choose_matchings ht hT
  obtain ⟨boost,hb,hfinish⟩ := tr.viaB_extend_private hT
  obtain ⟨pre,hpre,hpre',hpreL⟩ := hexterior boost hb
  obtain ⟨f,hf,hkeep,hpriv⟩ := hfinish P tr.viaBExterior pre hP hpre tr.viaB_exterior_disjoint_private hpreL
  apply tr.viaB_finish_from_base hm I P hP hI f (tr.viaBBase_eq.symm ▸ hf) ?_ hcolour
  intro L hL
  rw [tr.viaBBase_eq] at hL
  rcases Finset.mem_union.mp hL with he | hp
  · rw [hkeep L he]
    exact hpre' L he
  · exact Or.inl (hpriv L hp)

end EFLF3.Triangle
