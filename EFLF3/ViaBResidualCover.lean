module

public import EFLF3.ViaBResidualGeometry

@[expose] public section

namespace EFLF3.Triangle

variable {S : LinearSpace} (tr : Triangle S)

/-- The genuine two-point lines selected by the three finite matchings. -/
noncomputable def viaBAnchorMatched (m : List F3ViaB.Edge) : Finset Line :=
  S.lines.filter fun L => ∃ e ∈ m, tr.viaBPairLine e = L

/-- The genuine two-point lines left after colouring the exterior, the anchors,
the private triples and the anchor matching edges. -/
noncomputable def viaBRemaining (m : List F3ViaB.Edge) : Finset Line :=
  S.lines.filter fun L => L.card = 2 ∧ (∀ v ∈ L, v ∉ tr.outside) ∧ L ∉ tr.viaBAnchorMatched m

noncomputable def viaBRequirement (e : F3ViaB.Edge) : Nat :=
  6 - F3ViaB.triplesAt tr.viaBPrivateFamily e.1 - F3ViaB.triplesAt tr.viaBPrivateFamily e.2

theorem viaB_residual_shape {m : List F3ViaB.Edge} {e : F3ViaB.Edge} {k : Nat}
    (h : (e,k) ∈ F3ViaB.residual tr.viaBPrivateFamily m) :
    e ∈ F3ViaB.cross ∨ e ∈ viaBJunctionCodes := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨f,hf,he⟩ := List.mem_map.mp h
    have heq : f = e := congrArg Prod.fst he
    exact Or.inl (heq ▸ (List.mem_filter.mp hf).1)
  · obtain ⟨v,hv,he⟩ := List.mem_map.mp h
    exact Or.inr (List.mem_map.mpr ⟨v,hv,congrArg Prod.fst he⟩)

private theorem triplesAt_eq_zero {v : Nat} (hv : 9 ≤ v) : F3ViaB.triplesAt tr.viaBPrivateFamily v = 0 := by
  unfold F3ViaB.triplesAt
  rw [show (tr.viaBPrivateFamily.filter fun t => (F3ViaB.vertices t).contains v) = [] by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    have hm := List.contains_iff_mem.mp (List.mem_filter.mp ha).2
    simp only [F3ViaB.vertices,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h | h | h <;> omega]
  rfl

theorem viaB_residual_weight {m : List F3ViaB.Edge} {e : F3ViaB.Edge} {k : Nat}
    (h : (e,k) ∈ F3ViaB.residual tr.viaBPrivateFamily m) : k = tr.viaBRequirement e := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨f,_,he⟩ := List.mem_map.mp h
    have he' : f = e := congrArg Prod.fst he
    subst f
    exact (congrArg Prod.snd he).symm
  · obtain ⟨v,_,he⟩ := List.mem_map.mp h
    have he' : (v,9+v/3) = e := congrArg Prod.fst he
    subst e
    rw [viaBRequirement, tr.triplesAt_eq_zero (show 9 ≤ (v,9+v/3).2 by change 9 ≤ 9+v/3; omega),Nat.sub_zero]
    exact (congrArg Prod.snd he).symm

theorem viaBRequirement_le_six (e : F3ViaB.Edge) : tr.viaBRequirement e ≤ 6 := by
  unfold viaBRequirement; omega

private theorem viaB_cross_not_in_private {e : F3ViaB.Edge} (he : e ∈ F3ViaB.cross)
    (hreal : tr.viaBPairLine e ∈ S.lines) (hc : (tr.viaBPairLine e).card = 2) :
    (tr.viaBPrivateFamily.any fun t => (F3ViaB.vertices t).contains e.1 &&
        (F3ViaB.vertices t).contains e.2) = false := by
  have ⟨h₁,h₂,h₃⟩ := viaB_cross_code_bounds he
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨a,ha,hv⟩ := List.any_eq_true.mp h
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hv
  have hu' := (tr.pointOf_mem_coreLine_iff a (by omega)).mpr (List.contains_iff_mem.mp hu)
  have hv' := (tr.pointOf_mem_coreLine_iff a (by omega)).mpr (List.contains_iff_mem.mp hv)
  have hp : tr.viaBPointOf e.1 ≠ tr.viaBPointOf e.2 := fun hh => (Nat.ne_of_lt h₃)
    ((tr.viaBPointOf_eq_iff (by omega) (by omega)).mp hh)
  have ha' := tr.mem_privateCore.mp ((tr.mem_viaBPrivateFamily a).mp ha)
  have hh := S.pair_unique hp hreal (tr.mem_privateTriples.mp ha').1
    (by simp [viaBPairLine]) (by simp [viaBPairLine]) hu' hv'
  have hcard := tr.card_coreLine a
  rw [hh] at hc
  omega

/-- Each genuine leftover pair occurs in the finite graph, with the exact
required list size (extra symbolic edges are allowed). -/
theorem viaB_remaining_coverage (m : List F3ViaB.Edge) {L : Line}
    (hL : L ∈ tr.viaBRemaining m) :
    ∃ e, (e,tr.viaBRequirement e) ∈ F3ViaB.residual tr.viaBPrivateFamily m ∧ tr.viaBPairLine e = L := by
  classical
  obtain ⟨hL,hc,hi,hm⟩ := Finset.mem_filter.mp hL
  have hn (i : Fin 3) : L ≠ tr.viaBAnchor i := by
    intro hh
    rw [hh,tr.viaBAnchor_card i] at hc
    omega
  obtain ⟨e,he,heq⟩ := tr.viaB_internal_pair_encodes L hL hc hn hi
  refine ⟨e, ?_, heq⟩
  apply List.mem_append.mpr
  rcases he with hcross | hj
  · left
    refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hcross, ?_⟩,rfl⟩
    apply Bool.and_eq_true_iff.mpr
    have hpriv := tr.viaB_cross_not_in_private hcross (heq.symm ▸ hL) (heq.symm ▸ hc)
    refine ⟨?_,by rw [hpriv]; rfl⟩
    have hnem : e ∉ m := fun he => hm (Finset.mem_filter.mpr ⟨hL,e,he,heq⟩)
    simpa using hnem
  · right
    obtain ⟨v,hv,h⟩ := List.mem_map.mp hj
    subst e
    refine List.mem_map.mpr ⟨v,hv,?_⟩
    rw [viaBRequirement,tr.triplesAt_eq_zero (show 9 ≤ (v,9+v/3).2 by change 9 ≤ 9+v/3; omega),Nat.sub_zero]

/-- On a genuine residual line, the symbolic requirement equals the
incidence-based lower bound. -/
theorem viaB_requirement_geometry {m : List F3ViaB.Edge} {e : F3ViaB.Edge} {k : Nat}
    (he : (e,k) ∈ F3ViaB.residual tr.viaBPrivateFamily m) :
    k = 6 - (tr.privateTriples.filter fun L => tr.viaBPointOf e.1 ∈ L).card -
      (tr.privateTriples.filter fun L => tr.viaBPointOf e.2 ∈ L).card := by
  rw [tr.viaB_residual_weight he,viaBRequirement]
  have h : e.1 < 12 ∧ e.2 < 12 := by
    rcases tr.viaB_residual_shape he with hp | hp
    · have ⟨h₁,h₂,_⟩ := viaB_cross_code_bounds hp
      omega
    · have ⟨h₁,_,h₂⟩ := viaBJunctionCode_spec hp
      omega
  rw [tr.viaB_triplesAt_eq h.1,tr.viaB_triplesAt_eq h.2]

/-- When the private core is nonempty, choose the matchings before any lists
are specified. Every assignment satisfying the symbolic requirements then
colours the full symbolic residual. -/
theorem viaB_choose_matchings (ht : 0 < tr.T) (hT : tr.T ≤ 6) :
    ∃ m ∈ F3ViaB.matchings, ∀ F : F3ViaB.Edge → List Nat,
      (∀ e ∈ F3ViaB.residual tr.viaBPrivateFamily m, (F e.1).Nodup) →
      (∀ e ∈ F3ViaB.residual tr.viaBPrivateFamily m, e.2 ≤ (F e.1).length) →
      ∃ c, F3ViaB.ListColouring (F3ViaB.residual tr.viaBPrivateFamily m) F c := by
  apply F3ViaB.nonempty_residual_list_colourable tr.viaBPrivateFamily_sublist tr.viaBPrivateFamily_pairwise
  · simpa using hT
  · intro h
    have he := tr.viaBPrivateFamily_length
    rw [h] at he
    simp at he
    omega

end EFLF3.Triangle
