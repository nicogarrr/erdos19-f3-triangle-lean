module

public import EFLF3.PrivateCoreGeometry
public import EFLF3.ViaBPrivateList
public import EFLF3.SmallPot

@[expose] public section

namespace EFLF3.Triangle

variable {S : LinearSpace} (tr : Triangle S)

/-- The normalized private core as a sublist of the fixed lexicographic census. -/
noncomputable def viaBPrivateFamily : List F3ViaB.Triple :=
  F3ViaB.triples.filter fun a => decide (a ∈ tr.privateCore)

@[simp] theorem mem_viaBPrivateFamily (a : CoreTriple) :
    a ∈ tr.viaBPrivateFamily ↔ a ∈ tr.privateCore := by
  simp [viaBPrivateFamily, F3ViaB.mem_triples]

private theorem f3Triples_nodup : F3ViaB.triples.Nodup := by decide

theorem viaBPrivateFamily_sublist : tr.viaBPrivateFamily.Sublist F3ViaB.triples :=
  List.filter_sublist

@[simp] theorem viaBPrivateFamily_length : tr.viaBPrivateFamily.length = tr.T := by
  have hn := (tr.viaBPrivateFamily_sublist).nodup f3Triples_nodup
  have he : tr.viaBPrivateFamily.toFinset = tr.privateCore := by ext a; simp
  calc
    tr.viaBPrivateFamily.length = tr.viaBPrivateFamily.toFinset.card := (List.toFinset_card_of_nodup hn).symm
    _ = tr.T := by rw [he,tr.card_privateCore]

private theorem compatible_of_core_compatible {a b : CoreTriple} (h : CoreCompatible a b) :
    F3ViaB.compatible a b = true := by
  rcases h with ⟨h₁,h₂,h₃⟩
  by_cases h0 : a.1 = b.1 <;> by_cases h1 : a.2.1 = b.2.1 <;> by_cases h2 : a.2.2 = b.2.2 <;>
    simp_all [F3ViaB.compatible,F3ViaB.equalCoords]

theorem viaBPrivateFamily_pairwise : tr.viaBPrivateFamily.Pairwise
    (fun a b => F3ViaB.compatible a b = true) := by
  have hn := (tr.viaBPrivateFamily_sublist).nodup f3Triples_nodup
  apply List.Pairwise.imp_of_mem ?_ hn
  intro a b ha hb hab
  exact compatible_of_core_compatible (tr.privateCore_valid a ((tr.mem_viaBPrivateFamily a).mp ha)
    b ((tr.mem_viaBPrivateFamily b).mp hb) hab)

private theorem nonzero_of_coreMeet {a b : CoreTriple} (h : coreMeet a b) : F3ViaB.equalCoords a b ≠ 0 := by
  rcases h with h | h | h
  all_goals simp [F3ViaB.equalCoords,h]

/-- For a small core there is a geometric optional reserve target, chosen before
any exterior colours or lists are set. Lists on that triple need four colours;
all other private triples need three. -/
theorem viaB_private_geometric_lists (hT : tr.T ≤ 6) :
    ∃ boost : Option Line, (∀ L, boost = some L → L ∈ tr.privateTriples) ∧
      ∀ A : tr.privateTriples → Finset (Fin 12),
        (∀ L : tr.privateTriples, 3 + (if boost = some L.val then 1 else 0) ≤ (A L).card) →
        HasListColouring (fun L M : tr.privateTriples => L ≠ M ∧ (L.val ∩ M.val).Nonempty) A := by
  classical
  obtain ⟨target, target_mem, hcolour⟩ := F3ViaB.small_private_list_colourable
    tr.viaBPrivateFamily_sublist tr.viaBPrivateFamily_pairwise (by simpa using hT)
  let boost := target.map tr.coreLine
  have hboost (b : CoreTriple) : boost = some (tr.coreLine b) ↔ target = some b := by
    cases target with
    | none => simp [boost]
    | some a => exact ⟨fun h => congrArg some (tr.coreLine_injective (Option.some.inj h)),
      fun h => congrArg (Option.map tr.coreLine) h⟩
  refine ⟨boost, ?_, ?_⟩
  · intro L hL
    cases h : target with
    | none => simp [boost,h] at hL
    | some b =>
      have eq : tr.coreLine b = L := Option.some.inj (by simpa [boost,h] using hL)
      rw [← eq]
      exact tr.mem_privateCore.mp ((tr.mem_viaBPrivateFamily b).mp (target_mem b h))
  · intro A hA
    let A' : CoreTriple → Finset (Fin 12) := fun b => if hb : b ∈ tr.privateCore then
      A (tr.privateCoreEquiv ⟨b,hb⟩) else ∅
    have hA' (b : CoreTriple) (hb : b ∈ tr.viaBPrivateFamily) :
        3 + (if target = some b then 1 else 0) ≤ (A' b).card := by
      have hp := (tr.mem_viaBPrivateFamily b).mp hb
      have h := hA (tr.privateCoreEquiv ⟨b,hp⟩)
      simpa only [A',dite_eq_left hp,privateCoreEquiv_apply,hboost b] using h
    obtain ⟨c,hc,hp⟩ := hcolour A' hA'
    let code (L : tr.privateTriples) := tr.privateCoreEquiv.symm L
    have hcode (L : tr.privateTriples) : tr.coreLine (code L).val = L.val :=
      congrArg Subtype.val (tr.privateCoreEquiv.apply_symm_apply L)
    have hmem (L : tr.privateTriples) : (code L).val ∈ tr.viaBPrivateFamily :=
      (tr.mem_viaBPrivateFamily _).mpr (code L).property
    refine ⟨fun L => c (code L).val, ?_, ?_⟩
    · intro L
      have hmemc := hc _ (hmem L)
      rw [show A' (code L).val = A (tr.privateCoreEquiv (code L)) by
        simp only [A',dite_eq_left (code L).property]] at hmemc
      have he : tr.privateCoreEquiv (code L) = L := tr.privateCoreEquiv.apply_symm_apply L
      rw [he] at hmemc
      exact hmemc
    · rintro L M ⟨hne,hint⟩
      apply hp _ (hmem L) _ (hmem M)
      · intro h
        exact hne (tr.privateCoreEquiv.symm.injective (Subtype.ext h))
      · apply nonzero_of_coreMeet
        rw [← tr.coreLine_inter_nonempty_iff, hcode L, hcode M]
        exact hint

end EFLF3.Triangle
