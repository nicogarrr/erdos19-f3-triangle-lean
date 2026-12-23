module

public import EFLF3.ViaBEmptyCoefficient
public import EFLF3.ViaBEmptyGeometry
import Mathlib.Tactic

@[expose] public section

namespace F3ViaB

private theorem empty_edge_index {e : Edge} (he : e ∈ emptyEdges) :
    ∃ i : Fin 27, emptyEdges[i.val]! = e := by
  obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp he
  have hb : i < 27 := empty_exponent_checks.1 ▸ hi
  refine ⟨⟨i,hb⟩, ?_⟩
  change emptyEdges[i]! = e
  rw [getElem!_pos emptyEdges i hi, heq]

private theorem empty_edge_mem (i : Fin 27) : emptyEdges[i.val]! ∈ emptyEdges := by
  have hi : i.val < emptyEdges.length := empty_exponent_checks.1.symm ▸ i.isLt
  rw [getElem!_pos emptyEdges i.val hi]
  exact List.getElem_mem _

/-- Alon–Tarsi list-colouring of the empty-core residual, for arbitrary lists
of at least six distinct colours on the first matching's residual edges. -/
theorem viaB_empty_residual_list_colourable : ViaBEmptyResidual := by
  classical
  intro F hnod hsize
  let L : Fin 27 → Finset Nat := fun i => (F emptyEdges[i.val]!).toFinset
  have hL (i : Fin 27) : emptyDegree i < (L i).card := by
    obtain ⟨e,he,hval⟩ := List.mem_map.mp (empty_edge_mem i)
    have hc : (L i).card = (F e.1).length := by
      change (F emptyEdges[i.val]!).toFinset.card = (F e.1).length
      rw [← hval, List.toFinset_card_of_nodup (hnod e he)]
    rw [hc]
    exact lt_of_lt_of_le (empty_exponents_lt_six i) (hsize e he)
  have hdeg : emptyDegree.degree = emptyBlocks.flatten.length := by
    rw [Finsupp.degree_eq_sum, empty_degree_check]
  have hnz : (EFLF3.conflictPolynomial emptyBlocks.flatten).coeff emptyDegree ≠ 0 := by
    rw [empty_conflict_coeff_eq_three]
    decide
  let enc : Nat ↪ Int := ⟨Int.ofNat,Int.ofNat_injective⟩
  obtain ⟨c, hc, hp⟩ := EFLF3.listColouring_of_coeff emptyAdj emptyBlocks.flatten
    empty_conflict_coverage emptyDegree hdeg hnz enc L hL
  let idx (e : Edge) : Fin 27 := if he : e ∈ emptyEdges then Classical.choose (empty_edge_index he) else 0
  have hidx (e : Edge) (he : e ∈ emptyEdges) : emptyEdges[(idx e).val]! = e := by
    unfold idx
    rw [dite_eq_left he]
    exact Classical.choose_spec (empty_edge_index he)
  have hm (e : Edge × Nat) (he : e ∈ residual [] matchings.head!) : e.1 ∈ emptyEdges :=
    List.mem_map_of_mem he
  refine ⟨fun e => c (idx e), ?_, ?_⟩
  · intro e he
    have h := List.mem_toFinset.mp (hc (idx e.1))
    rw [hidx _ (hm e he)] at h
    exact h
  · intro e he f hf hn ha
    apply hp
    refine ⟨?_, ?_⟩
    · intro h
      apply hn
      rw [← hidx _ (hm e he), ← hidx _ (hm f hf), h]
    · rw [hidx _ (hm e he), hidx _ (hm f hf)]
      exact ha

end F3ViaB

namespace EFLF3.Triangle

variable {S : LinearSpace} (tr : Triangle S)

/-- The empty-core geometry and the kernel-checked finite residual together. -/
theorem viaB_empty_cut (ht : tr.T = 0) : Colourable15 S :=
  tr.viaB_empty_cut_from_residual ht F3ViaB.viaB_empty_residual_list_colourable

end EFLF3.Triangle
