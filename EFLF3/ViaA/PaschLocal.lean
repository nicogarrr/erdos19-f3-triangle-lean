module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Contrapose

@[expose] public section

namespace EFLF3.ViaA

open Finset

/-- A private triple is encoded by its choice in each of the three groups. -/
abbrev PrivateCode := Fin 3 → Fin 3

/-- A four-triple Pasch is a clique of linear triples, so each pair agrees
in exactly one of its three coordinates. -/
def isPasch (s : Finset PrivateCode) : Bool :=
  s.card == 4 && decide (∀ a ∈ s, ∀ b ∈ s,
    a = b ∨ (Finset.univ.filter fun i : Fin 3 => a i = b i).card = 1)

def pt (a b c : Fin 3) : PrivateCode := ![a,b,c]

/-- Standard Pasch with active private coordinates 0 and 1 in every group. -/
def standardPasch : Finset PrivateCode := {pt 0 0 0, pt 0 1 1, pt 1 0 1, pt 1 1 0}

/-- Coordinatewise relabelling of the private points, without permuting groups. -/
def recode (p : Fin 3 → Equiv.Perm (Fin 3)) (t : PrivateCode) : PrivateCode := fun i => p i (t i)

/-- Among three exterior lines through a Pasch point, at most one may be a
quadruple and at most one a triple through the opposite junction. Such lines
cannot exhaust all three, so one admissible line remains. -/
theorem pasch_recolour_candidate {L : Type*} [DecidableEq L]
    (through quad junction : Finset L) (hthree : through.card = 3)
    (hquad : quad.card ≤ 1) (hjunction : junction.card ≤ 1) :
    ∃ i ∈ through, i ∉ quad ∧ i ∉ junction := by
  classical
  by_contra! hnone
  have hsub : through ⊆ quad ∪ junction := by
    intro i hi
    by_cases hq : i ∈ quad
    · exact Finset.mem_union_left _ hq
    · exact Finset.mem_union_right _ (hnone i hi hq)
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le quad junction)
  omega

/-- The old nonanchor colour of the selected line is unique among lines
meeting the target. Moving that line to an anchor increases that target's
available palette by one and cannot remove any nonanchor colour. -/
theorem pasch_free_colour {L C : Type*} [DecidableEq L] [DecidableEq C]
    (P : Finset C) (M : Finset L) (c : L → C) (a : L) (anchor : C)
    (ha : a ∈ M) (hold : c a ∈ P) (hanchor : anchor ∉ P)
    (huniq : ∀ b ∈ M, c b = c a → b = a) :
    let c' := Function.update c a anchor
    (P \ M.image c').card = (P \ M.image c).card + 1 := by
  classical
  let c' := Function.update c a anchor
  change (P \ M.image c').card = _
  have heq : P \ M.image c' = insert (c a) (P \ M.image c) := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro ⟨hz, hfresh⟩
      by_cases hza : z = c a
      · exact Or.inl hza
      · right
        refine ⟨hz, ?_⟩
        rintro ⟨b, hb, hc⟩
        have hba : b ≠ a := by
          intro h
          subst b
          exact hza hc.symm
        exact hfresh ⟨b, hb, by simpa [c', Function.update_of_ne hba] using hc⟩
    · rintro (rfl | ⟨hz, hprevious⟩)
      · refine ⟨hold, ?_⟩
        rintro ⟨b, hb, hc⟩
        by_cases hba : b = a
        · subst b
          have he : anchor = c a := by simpa [c'] using hc
          exact hanchor (he ▸ hold)
        · exact hba (huniq b hb (by simpa [c', Function.update_of_ne hba] using hc))
      · refine ⟨hz, ?_⟩
        rintro ⟨b, hb, hc⟩
        by_cases hba : b = a
        · subst b
          have he : anchor = z := by simpa [c'] using hc
          exact hanchor (he ▸ hz)
        · exact hprevious ⟨b, hb, by simpa [c', Function.update_of_ne hba] using hc⟩
  rw [heq, Finset.card_insert_of_notMem]
  exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem _ ha)

/-- An anchor update outside the palette can never shrink a nonanchor list. -/
theorem nonanchor_list_mono_after_update {L C : Type*} [DecidableEq L] [DecidableEq C]
    (P : Finset C) (M : Finset L) (c : L → C) (a : L) (anchor : C)
    (hanchor : anchor ∉ P) : P \ M.image c ⊆ P \ M.image (Function.update c a anchor) := by
  intro z hz
  obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hz
  refine Finset.mem_sdiff.mpr ⟨hp, ?_⟩
  intro hf
  obtain ⟨b, hb, hcb⟩ := Finset.mem_image.mp hf
  by_cases hba : b = a
  · subst b
    have he : anchor = z := by simpa using hcb
    exact hanchor (he ▸ hp)
  · exact hn (Finset.mem_image.mpr ⟨b, hb, by simpa [Function.update_of_ne hba] using hcb⟩)

end EFLF3.ViaA
