module

public import EFLF3.ViaBGlue

@[expose] public section

namespace F3ViaB

/-- The anchor for a crossed edge is the third group, absent from both endpoints. -/
def matchAnchor (e : Edge) : Fin 3 := Fin.ofNat 3 (3 - e.1/3 - e.2/3)

def matchingOK (m : List Edge) : Bool := m.all fun e =>
  decide (e ∈ cross ∧ e.1/3 ≠ (matchAnchor e).val ∧ e.2/3 ≠ (matchAnchor e).val) &&
  m.all fun f => (!decide (e ≠ f ∧ matchAnchor e = matchAnchor f)) || (!adjacent e f)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- This check only concerns the 216 triples of perfect matchings, not private
triple or exterior profiles. The certificate is evaluated by the kernel. -/
private theorem matchings_OK : matchings.all matchingOK = true := by decide +kernel

theorem matching_mem_properties {m : List Edge} (hm : m ∈ matchings) {e : Edge} (he : e ∈ m) :
    e ∈ cross ∧ e.1/3 ≠ (matchAnchor e).val ∧ e.2/3 ≠ (matchAnchor e).val := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp matchings_OK m hm) e he
  exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp h).1

theorem matching_of_adjacent {m : List Edge} (hm : m ∈ matchings) {e f : Edge}
    (he : e ∈ m) (hf : f ∈ m) (hne : e ≠ f) (hadj : adjacent e f = true) :
    matchAnchor e ≠ matchAnchor f := by
  intro h
  have H := List.all_eq_true.mp (List.all_eq_true.mp matchings_OK m hm) e he
  have hf' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp H).2 f hf
  simp [hne,h,hadj] at hf'

end F3ViaB

namespace EFLF3.Triangle

open F3ViaB
variable {S : LinearSpace} (tr : Triangle S)

/-- Exterior lines and private triples form the full base immediately before
anchor and matching lines are added. Exterior-only lines are included. -/
noncomputable def viaBBase : Finset Line :=
  S.lines.filter fun L => (L ∩ tr.outside).Nonempty ∨ L ∈ tr.privateTriples

noncomputable def viaBAnchors : Finset Line := Finset.univ.image tr.viaBAnchor

noncomputable def viaBAnchored (m : List Edge) : Finset Line := tr.viaBAnchors ∪ tr.viaBAnchorMatched m

theorem viaBAnchor_not_outside (i : Fin 3) {p : Point} (hp : p ∈ tr.viaBAnchor i) : p ∉ tr.outside := by
  intro ho
  apply (Finset.mem_sdiff.mp ho).2
  fin_cases i
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
  · exact Finset.mem_union_right _ hp

private theorem viaBPointOf_mem_anchor_lt_nine {v : Nat} (hv : v < 9) (i : Fin 3) :
    tr.viaBPointOf v ∈ tr.viaBAnchor i ↔ v/3 = i.val := by
  simp only [viaBPointOf,dite_eq_left hv,viaBPrivate_mem_anchor_iff,Fin.ext_iff]

/-- A matching edge avoids the anchor to which it is assigned. -/
theorem viaB_matched_misses_anchor {m : List Edge} (hm : m ∈ matchings) {e : Edge} (he : e ∈ m) :
    ¬(tr.viaBPairLine e ∩ tr.viaBAnchor (matchAnchor e)).Nonempty := by
  have ⟨hcross,h₁,h₂⟩ := matching_mem_properties hm he
  have ⟨hle₁,hle₂,_⟩ := viaB_cross_code_bounds hcross
  rintro ⟨p,hp⟩
  obtain ⟨hp₁,hp₂⟩ := Finset.mem_inter.mp hp
  simp only [viaBPairLine,Finset.mem_insert,Finset.mem_singleton] at hp₁
  rcases hp₁ with rfl | rfl
  · exact h₁ ((tr.viaBPointOf_mem_anchor_lt_nine hle₁ _).mp hp₂)
  · exact h₂ ((tr.viaBPointOf_mem_anchor_lt_nine hle₂ _).mp hp₂)

theorem viaB_matched_card {m : List Edge} (hm : m ∈ matchings) {L : Line}
    (hL : L ∈ tr.viaBAnchorMatched m) : L.card = 2 := by
  obtain ⟨_,e,he,rfl⟩ := Finset.mem_filter.mp hL
  have ⟨h₁,h₂,h₃⟩ := viaB_cross_code_bounds (matching_mem_properties hm he).1
  exact Finset.card_eq_two.mpr ⟨_,_,fun h => (Nat.ne_of_lt h₃)
      ((tr.viaBPointOf_eq_iff (by omega) (by omega)).mp h),rfl⟩

theorem viaB_matched_not_outside {m : List Edge} (hm : m ∈ matchings) {L : Line}
    (hL : L ∈ tr.viaBAnchorMatched m) {p : Point} (hp : p ∈ L) : p ∉ tr.outside := by
  obtain ⟨_,e,he,rfl⟩ := Finset.mem_filter.mp hL
  have ⟨h₁,h₂,_⟩ := viaB_cross_code_bounds (matching_mem_properties hm he).1
  simp only [viaBPairLine,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact tr.viaBPointOf_not_outside (by omega)
  · exact tr.viaBPointOf_not_outside (by omega)

theorem viaB_anchored_subset {m : List Edge} : tr.viaBAnchored m ⊆ S.lines := by
  intro L hL
  rcases Finset.mem_union.mp hL with h | h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact tr.viaBAnchor_mem i
  · exact (Finset.mem_filter.mp h).1

theorem viaB_anchored_not_outside {m : List Edge} (hm : m ∈ matchings) {L : Line}
    (hL : L ∈ tr.viaBAnchored m) {p : Point} (hp : p ∈ L) : p ∉ tr.outside := by
  rcases Finset.mem_union.mp hL with h | h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact tr.viaBAnchor_not_outside i hp
  · exact tr.viaB_matched_not_outside hm h hp

theorem viaB_base_disjoint_anchored {m : List Edge} (hm : m ∈ matchings) :
    Disjoint tr.viaBBase (tr.viaBAnchored m) := by
  apply Finset.disjoint_left.mpr
  intro L hbase hanch
  rcases (Finset.mem_filter.mp hbase).2 with ⟨p,hp⟩ | h
  · have hp' := Finset.mem_inter.mp hp
    exact tr.viaB_anchored_not_outside hm hanch hp'.1 hp'.2
  · have hc := (tr.mem_privateTriples.mp h).2.1
    rcases Finset.mem_union.mp hanch with hanch | hmatch
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hanch
      rw [tr.viaBAnchor_card i] at hc
      omega
    · have hcm := tr.viaB_matched_card hm hmatch
      omega

/-- The fixed anchor colours give a proper partial colouring of the quintets
and the matching edges, with colours chosen by their absent group. -/
theorem viaB_colour_anchored {m : List Edge} (hm : m ∈ matchings) (I : Fin 3 ↪ Fin 15) :
    ∃ c : Line → Fin 15, PartialProper (tr.viaBAnchored m) c ∧
      ∀ L ∈ tr.viaBAnchored m, ∃ i, c L = I i := by
  classical
  have anchorWitness (L : tr.viaBAnchors) : ∃ i : Fin 3, tr.viaBAnchor i = L.val := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp L.property
    exact ⟨i,hi⟩
  have matchWitness (L : tr.viaBAnchorMatched m) : ∃ e ∈ m, tr.viaBPairLine e = L.val :=
    (Finset.mem_filter.mp L.property).2
  let a (L : tr.viaBAnchors) := (anchorWitness L).choose
  let e (L : tr.viaBAnchorMatched m) := (matchWitness L).choose
  have ha (L : tr.viaBAnchors) : tr.viaBAnchor (a L) = L.val := (anchorWitness L).choose_spec
  have he (L : tr.viaBAnchorMatched m) : e L ∈ m ∧ tr.viaBPairLine (e L) = L.val := (matchWitness L).choose_spec
  have hd (L : Line) (hL : L ∈ tr.viaBAnchorMatched m) : L ∉ tr.viaBAnchors := by
    intro hm'
    have hcard := tr.viaB_matched_card hm hL
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm'
    rw [tr.viaBAnchor_card i] at hcard
    omega
  let colorIndex (L : Line) := if h : L ∈ tr.viaBAnchors then a ⟨L,h⟩
    else if h : L ∈ tr.viaBAnchorMatched m then matchAnchor (e ⟨L,h⟩) else 0
  have hA (L : tr.viaBAnchors) : colorIndex L.val = a L := by simp [colorIndex,L.property]
  have hMC (L : tr.viaBAnchorMatched m) : colorIndex L.val = matchAnchor (e L) := by
    simp [colorIndex,L.property,hd _ L.property]
  have hAM (L : tr.viaBAnchors) (M : tr.viaBAnchorMatched m) (hi : (L.val ∩ M.val).Nonempty) :
      colorIndex L.val ≠ colorIndex M.val := by
    rw [hA,hMC]
    intro heq
    apply tr.viaB_matched_misses_anchor hm (he M).1
    rw [(he M).2,← heq,ha L,Finset.inter_comm]
    exact hi
  refine ⟨fun L => I (colorIndex L), ?_,fun L _ => ⟨colorIndex L,rfl⟩⟩
  intro L M hL hM hne hi hcol
  have hci := I.injective hcol
  rcases Finset.mem_union.mp hL with hl | hl <;> rcases Finset.mem_union.mp hM with hm' | hm'
  · have h : a ⟨L,hl⟩ = a ⟨M,hm'⟩ := by simpa only [hA ⟨L,hl⟩,hA ⟨M,hm'⟩] using hci
    exact hne ((ha ⟨L,hl⟩).symm.trans ((congrArg tr.viaBAnchor h).trans (ha ⟨M,hm'⟩)))
  · exact hAM ⟨L,hl⟩ ⟨M,hm'⟩ hi hci
  · exact hAM ⟨M,hm'⟩ ⟨L,hl⟩ (by simpa [Finset.inter_comm] using hi) hci.symm
  · let x : tr.viaBAnchorMatched m := ⟨L,hl⟩
    let y : tr.viaBAnchorMatched m := ⟨M,hm'⟩
    have hxy : e x ≠ e y := fun h => hne ((he x).2.symm.trans ((congrArg tr.viaBPairLine h).trans (he y).2))
    have hadj : adjacent (e x) (e y) = true := tr.viaB_adjacent_of_inter
      (Or.inl (matching_mem_properties hm (he x).1).1)
      (Or.inl (matching_mem_properties hm (he y).1).1) (by simpa only [(he x).2,(he y).2] using hi)
    have hci' : colorIndex x.val = colorIndex y.val := hci
    rw [hMC x,hMC y] at hci'
    exact matching_of_adjacent hm (he x).1 (he y).1 hxy hadj hci'

/-- Attach the anchored colouring to the base. Lines confined to the exterior
may already use anchor colours because they cannot meet the anchored lines. -/
theorem viaB_extend_anchored {m : List Edge} (hm : m ∈ matchings)
    (I : Fin 3 ↪ Fin 15) (P : Finset (Fin 15)) (hP : ∀ i, I i ∉ P) (pre : Line → Fin 15)
    (hf : PartialProper tr.viaBBase pre)
    (hPbase : ∀ L ∈ tr.viaBBase, pre L ∈ P ∨ L ⊆ tr.outside) :
    ∃ g, PartialProper (tr.viaBBase ∪ tr.viaBAnchored m) g ∧
      (∀ L ∈ tr.viaBBase, g L = pre L) ∧ (∀ L ∈ tr.viaBAnchored m, ∃ i, g L = I i) := by
  classical
  obtain ⟨c,hc,hi⟩ := tr.viaB_colour_anchored hm I
  let g (L : Line) := if L ∈ tr.viaBBase then pre L else c L
  have hDis := Finset.disjoint_left.mp (tr.viaB_base_disjoint_anchored hm)
  have hb (L : Line) (hL : L ∈ tr.viaBBase) : g L = pre L := by simp [g,hL]
  have ha (L : Line) (hL : L ∈ tr.viaBAnchored m) : g L = c L := by
    simp [g,show L ∉ tr.viaBBase from fun h => hDis h hL]
  have hmixed (L M : Line) (hL : L ∈ tr.viaBBase) (hM : M ∈ tr.viaBAnchored m)
      (hi' : (L ∩ M).Nonempty) : g L ≠ g M := by
    rw [hb L hL,ha M hM]
    rcases hPbase L hL with hp | hp
    · obtain ⟨i,hi⟩ := hi M hM
      exact fun he => hP i ((he.trans hi) ▸ hp)
    · obtain ⟨p,hp'⟩ := hi'
      obtain ⟨hpL,hpM⟩ := Finset.mem_inter.mp hp'
      exact False.elim (tr.viaB_anchored_not_outside hm hM hpM (hp hpL))
  refine ⟨g,?_,hb,fun L hL => ha L hL ▸ hi L hL⟩
  intro L M hL hM hne hinter
  rcases Finset.mem_union.mp hL with hL | hL <;> rcases Finset.mem_union.mp hM with hM | hM
  · rw [hb L hL,hb M hM]; exact hf hL hM hne hinter
  · exact hmixed L M hL hM hinter
  · exact (hmixed M L hM hL (by simpa [Finset.inter_comm] using hinter)).symm
  · rw [ha L hL,ha M hM]; exact hc hL hM hne hinter

end EFLF3.Triangle
