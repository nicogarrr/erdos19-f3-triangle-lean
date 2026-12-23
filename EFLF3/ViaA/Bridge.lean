module

public import EFLF3.ViaA.ExteriorLong

@[expose] public section

namespace EFLF3.ViaA

open Finset

variable {S : LinearSpace} (tr : Triangle S)

theorem exteriorCoreLines_subset : exteriorCoreLines tr ⊆ S.lines := by
  intro L hL
  rcases Finset.mem_union.mp hL with h | h
  · exact (Finset.mem_filter.mp h).1
  · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1

theorem exteriorCoreLines_meets_outside {L : Line} (hL : L ∈ exteriorCoreLines tr) :
    (L ∩ tr.outside).Nonempty := by
  rcases Finset.mem_union.mp hL with h | h
  · exact (Finset.mem_filter.mp h).2.2.1
  · obtain ⟨p, hp, hL⟩ := Finset.mem_biUnion.mp h
    exact ⟨p, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2.1,hp⟩⟩

theorem privateTriple_is_core {L : Line} (hL : L ∈ tr.privateTriples) :
    ∀ x ∈ L, x ∉ tr.outside := by
  obtain ⟨_, hcard, ⟨a,ha⟩, ⟨b,hb⟩, ⟨c,hc⟩⟩ := tr.mem_privateTriples.mp hL
  obtain ⟨haL,ha⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbL,hb⟩ := Finset.mem_inter.mp hb
  obtain ⟨hcL,hc⟩ := Finset.mem_inter.mp hc
  obtain ⟨haA, haO⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbB, hbO⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨hcC, hcO⟩ := Finset.mem_sdiff.mp hc
  have hab : a ≠ b := fun h => haO (Finset.mem_union_left _ (h ▸ hbB))
  have hac : a ≠ c := fun h => haO (Finset.mem_union_right _ (h ▸ hcC))
  have hbc : b ≠ c := fun h => hbO (Finset.mem_union_left _ (h ▸ hcC))
  have hset : ({a,b,c} : Finset Point) = L := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [hcard, Finset.card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩]
  intro x hx ho
  rw [← hset] at hx
  have hex := (Finset.mem_sdiff.mp ho).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact hex (Finset.mem_union_left _ (Finset.mem_union_left _ haA))
  · exact hex (Finset.mem_union_left _ (Finset.mem_union_right _ hbB))
  · exact hex (Finset.mem_union_right _ hcC)

theorem exteriorCoreLines_disjoint_private : Disjoint (exteriorCoreLines tr) tr.privateTriples := by
  apply Finset.disjoint_left.mpr
  intro L hE hT
  obtain ⟨x,hx⟩ := exteriorCoreLines_meets_outside tr hE
  obtain ⟨hxL,hxO⟩ := Finset.mem_inter.mp hx
  exact privateTriple_is_core tr hT x hxL hxO

/-- The model-level output of exterior preparation, ready to use for private
list-coloring. Its palette is any specified twelve colors. -/
theorem model_exterior_ready_for_private (palette : Finset (Fin 15)) (hpalette : palette.card = 12) :
    ∃ c : Line → Fin 15,
      ProperOn (exteriorCoreLines tr) c ∧
      (∀ L ∈ exteriorCoreLines tr, c L ∈ palette) ∧
      ∀ Z ∈ tr.privateTriples,
        3 ≤ (palette \ (((exteriorCoreLines tr).filter fun L => (Z ∩ L).Nonempty).image c)).card := by
  obtain ⟨c,hc,hcp⟩ := model_colour_exterior_core tr palette hpalette
  exact ⟨c,hc,hcp,fun Z hZ => model_private_list_bound tr (exteriorCoreLines tr)
    (exteriorCoreLines_subset tr) (fun _ => exteriorCoreLines_meets_outside tr)
    Z (tr.mem_privateTriples.mp hZ).2.1 (privateTriple_is_core tr hZ) palette hpalette c⟩

/-- In the junction case (`t_y=0`) the same point-set bookkeeping gives `6-t_x`. -/
theorem model_junction_pair_list_bound (exterior triples : Finset Line)
    (hprev : exterior ⊆ S.lines) (hext : ∀ L ∈ exterior, (L ∩ tr.outside).Nonempty)
    (x y : Point) (hx : x ∉ tr.outside) (hy : y ∉ tr.outside)
    (hy0 : ∀ L ∈ triples, y ∉ L)
    (palette : Finset (Fin 15)) (hpalette : palette.card = 12)
    (colour : Line → Fin 15) :
    6 - (triples.filter fun L => x ∈ L).card ≤
      (palette \ (((exterior ∪ triples).filter fun L => x ∈ L ∨ y ∈ L).image colour)).card := by
  have he : (triples.filter fun L => y ∈ L) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro L hL
    exact hy0 L (Finset.mem_filter.mp hL).1 (Finset.mem_filter.mp hL).2
  simpa [he] using model_interior_pair_list_bound tr exterior triples hprev hext x y hx hy palette hpalette colour

end EFLF3.ViaA
