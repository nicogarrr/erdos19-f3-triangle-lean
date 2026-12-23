module

public import EFLF3.ViaA.ModelExterior
public import Mathlib.Tactic

@[expose] public section

namespace EFLF3.ViaA

open Finset

noncomputable section

variable {S : LinearSpace} (tr : Triangle S)

/-- The part of the exterior partition that meets the core and excludes pairs. -/
def exteriorCoreLong : Finset Line :=
  S.lines.filter fun L => 3 ≤ L.card ∧ (L ∩ tr.outside).Nonempty ∧ (L \ tr.outside).Nonempty

/-- The whole family to be colored before tackling the private triples. -/
def exteriorCoreLines : Finset Line :=
  exteriorCoreLong tr ∪ tr.outside.biUnion (rowPairs tr)

private theorem rowPair_one_outside {p : Point} (hp : p ∈ tr.outside)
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

/-- Extend an exterior long-line coloring across all three rows; no exact-choice
assumption is made about earlier colors. -/
theorem model_colour_exterior_pairs (palette : Finset (Fin 15)) (hpalette : palette.card = 12)
    (longColour : Line → Fin 15) (hlong : ProperOn (exteriorCoreLong tr) longColour)
    (hlongPal : ∀ L ∈ exteriorCoreLong tr, longColour L ∈ palette) :
    ∃ colour : Line → Fin 15, ProperOn (exteriorCoreLines tr) colour ∧
      (∀ L ∈ exteriorCoreLines tr, colour L ∈ palette) ∧
      ∀ L ∈ exteriorCoreLong tr, colour L = longColour L := by
  let stage := fun rows : Finset Point => exteriorCoreLong tr ∪ rows.biUnion (rowPairs tr)
  have hstage (rows : Finset Point) (hrows : rows ⊆ tr.outside) :
      ∃ c : Line → Fin 15, ProperOn (stage rows) c ∧
        (∀ L ∈ stage rows, c L ∈ palette) ∧
        ∀ L ∈ exteriorCoreLong tr, c L = longColour L := by
    induction rows using Finset.induction_on with
    | empty => exact ⟨longColour, by simpa [stage] using hlong,
        by simpa [stage] using hlongPal, fun _ _ => rfl⟩
    | @insert p rows hpn ih =>
      have hp := hrows (Finset.mem_insert_self p rows)
      obtain ⟨c, hc, hcp, hlongc⟩ := ih ((Finset.subset_insert p rows).trans hrows)
      let prev := stage rows
      have hrowMem (q : Point) (L : Line) (h : L ∈ rowPairs tr q) :
          L ∈ S.lines ∧ q ∈ L := by
        have ht := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
        exact ⟨ht.1, ht.2.1⟩
      have hpS : prev ⊆ S.lines := by
        intro L hL
        rcases Finset.mem_union.mp hL with h | h
        · exact (Finset.mem_filter.mp h).1
        · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp h
          exact (hrowMem q L hq).1
      have hpE : ∀ L ∈ prev, (L ∩ tr.outside).Nonempty := by
        intro L hL
        rcases Finset.mem_union.mp hL with h | h
        · exact (Finset.mem_filter.mp h).2.2.1
        · obtain ⟨q, hq, hqL⟩ := Finset.mem_biUnion.mp h
          exact ⟨q, Finset.mem_inter.mpr ⟨(hrowMem q L hqL).2, hrows (Finset.mem_insert_of_mem hq)⟩⟩
      have hpRow : prev.filter (fun L => p ∈ L) = rowLong tr p := by
        ext L
        constructor
        · intro hL
          obtain ⟨hprev, hpL⟩ := Finset.mem_filter.mp hL
          rcases Finset.mem_union.mp hprev with hlongL | hpairsL
          · obtain ⟨hLS, hcL, _, hcore⟩ := Finset.mem_filter.mp hlongL
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hLS,hpL,hcore⟩, hcL⟩
          · obtain ⟨q, hq, hqL⟩ := Finset.mem_biUnion.mp hpairsL
            have he := rowPair_one_outside tr (hrows (Finset.mem_insert_of_mem hq)) hqL hp hpL
            exact (hpn (he ▸ hq)).elim
        · intro hL
          obtain ⟨ha, hcard⟩ := Finset.mem_filter.mp hL
          obtain ⟨hLS, hpL, hcore⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨hLS, hcard, ⟨p, Finset.mem_inter.mpr ⟨hpL,hp⟩⟩, hcore⟩), hpL⟩
      have hdisj : Disjoint (rowPairs tr p) prev := by
        apply Finset.disjoint_left.mpr
        intro L ha hb
        have hL : L ∈ rowLong tr p := by
          rw [← hpRow]
          exact Finset.mem_filter.mpr ⟨hb, (hrowMem p L ha).2⟩
        have h₁ := (Finset.mem_filter.mp ha).2
        have h₂ := (Finset.mem_filter.mp hL).2
        omega
      have hsplit : stage (insert p rows) = rowPairs tr p ∪ prev := by
        simp only [stage, Finset.biUnion_insert, prev]
        ac_rfl
      obtain ⟨g, hgi, hg⟩ := model_exterior_row_hall tr hp prev hpS hpE hpRow palette hpalette c hcp hc
      let newColour : Line → Fin 15 := fun L => if h : L ∈ rowPairs tr p then g ⟨L,h⟩ else c L
      have hnew (L : Line) (hL : L ∈ rowPairs tr p) : newColour L = g ⟨L,hL⟩ := by
        simp [newColour, hL]
      have hold (L : Line) (hL : L ∈ prev) : newColour L = c L := by
        have hn : L ∉ rowPairs tr p := fun h => Finset.disjoint_left.mp hdisj h hL
        simp [newColour, hn]
      refine ⟨newColour, ?_, ?_, ?_⟩
      · rw [hsplit]
        intro L M hL hM hne hmeet
        rcases Finset.mem_union.mp hL with hL | hL <;> rcases Finset.mem_union.mp hM with hM | hM
        · rw [hnew L hL, hnew M hM]
          exact fun heq => hne (congrArg Subtype.val (hgi heq))
        · rw [hnew L hL, hold M hM]
          exact (hg ⟨L,hL⟩).2 M hM hmeet
        · rw [hold L hL, hnew M hM]
          exact Ne.symm ((hg ⟨M,hM⟩).2 L hL (by simpa [Finset.inter_comm] using hmeet))
        · rw [hold L hL, hold M hM]
          exact hc hL hM hne hmeet
      · rw [hsplit]
        intro L hL
        rcases Finset.mem_union.mp hL with hL | hL
        · rw [hnew L hL]
          exact (hg ⟨L,hL⟩).1
        · rw [hold L hL]
          exact hcp L hL
      · intro L hL
        rw [hold L (Finset.mem_union_left _ hL), hlongc L hL]
  exact hstage tr.outside (Finset.Subset.refl _)

end
end EFLF3.ViaA
