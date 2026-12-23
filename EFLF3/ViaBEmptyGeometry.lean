module

public import EFLF3.ViaBExteriorFinish

@[expose] public section

namespace F3ViaB

/-- The empty-core residual uses the first matching, which is the identity
matching in each pair of groups. All 27 edges require six colours. -/
theorem empty_residual_requirement {e : Edge × Nat}
    (he : e ∈ residual [] matchings.head!) : e.2 = 6 := by
  rw [residual, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    rfl
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    rfl

/-- The finite input needed for the geometry of the empty-core case. -/
def ViaBEmptyResidual : Prop := ∀ F : Edge → List Nat,
  (∀ e ∈ residual [] matchings.head!, (F e.1).Nodup) →
  (∀ e ∈ residual [] matchings.head!, 6 ≤ (F e.1).length) →
  ∃ c, ListColouring (residual [] matchings.head!) F c

end F3ViaB

namespace EFLF3.Triangle

open F3ViaB

variable {S : LinearSpace} (tr : Triangle S)

/-- An empty private core needs no private-list step and no reserved colour.
The exterior base still covers every exterior profile. Identity matchings are
applied to the genuine interior pairs by the common geometric finish. -/
theorem viaB_empty_cut_from_residual (ht : tr.T = 0) (hEmpty : ViaBEmptyResidual) :
    Colourable15 S := by
  have hfamily : tr.viaBPrivateFamily = [] :=
    List.length_eq_zero_iff.mp (tr.viaBPrivateFamily_length.trans ht)
  have htriples : tr.privateTriples = ∅ := Finset.card_eq_zero.mp ht
  have hbase : tr.viaBBase = tr.viaBExterior := by rw [tr.viaBBase_eq,htriples,Finset.union_empty]
  let I : Fin 3 ↪ Fin 15 := ⟨fun i => ⟨i.val,by have := i.isLt; omega⟩,
    fun _ _ h => Fin.ext (congrArg (fun x : Fin 15 => x.val) h)⟩
  let P : Finset (Fin 15) := Finset.univ.filter (fun c : Fin 15 => 3 ≤ c.val)
  have hP : P.card = 12 := by decide
  have hI (i : Fin 3) : I i ∉ P := by
    intro h
    have hi := (Finset.mem_filter.mp h).2
    change 3 ≤ i.val at hi
    omega
  obtain ⟨c,hc,hcp,_⟩ := tr.viaB_exterior_prepared I P hP hI none (by simp)
  have hm : matchings.head! ∈ matchings := by decide +kernel
  apply tr.viaB_finish_from_base hm I P hP hI c (hbase.symm ▸ hc) (hbase.symm ▸ hcp)
  rw [hfamily]
  intro F hnd hn
  exact hEmpty F hnd (fun e he => empty_residual_requirement he ▸ hn e he)

end EFLF3.Triangle
