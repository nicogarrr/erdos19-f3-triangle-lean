module

public import EFLF3.SmallPot
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace EFLF3

open scoped BigOperators

/-- Adjacency in a complete graph whose parts are labelled by `Fin 3`.
The numbering of the vertices inside each part is immaterial. -/
@[expose] public def partAdj {ι : Type*} (part : ι → Fin 3) (i j : ι) : Prop :=
  part i ≠ part j

/-- If no distinct vertices of the same part share an available colour,
three available colours per vertex suffice, even without bounding part sizes.
In every Hall cut, each part needs three distinct colours per vertex. -/
public theorem threePartColouring_of_disjoint_lists {ι α : Type*}
    [Fintype ι] [DecidableEq α] (part : ι → Fin 3) (L : ι → Finset α)
    (hL : ∀ i, 3 ≤ (L i).card)
    (hd : ∀ i j, i ≠ j → part i = part j → Disjoint (L i) (L j)) :
    HasListColouring (partAdj part) L := by
  classical
  have hHall (s : Finset ι) : s.card ≤ (s.biUnion L).card := by
    let F : Fin 3 → Finset ι := fun i => s.filter fun v => part v = i
    have hF (i : Fin 3) : 3 * (F i).card ≤ (s.biUnion L).card := by
      have hdis : (F i : Set ι).PairwiseDisjoint L := by
        intro x hx y hy hne
        exact hd x y hne ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      have hle : ((F i).biUnion L).card ≤ (s.biUnion L).card :=
        Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset ..))
      calc
        3 * (F i).card = ∑ _v ∈ F i, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ v ∈ F i, (L v).card := Finset.sum_le_sum fun v _ => hL v
        _ = ((F i).biUnion L).card := (Finset.card_biUnion hdis).symm
        _ ≤ (s.biUnion L).card := hle
    have hsum : s.card = ∑ i : Fin 3, (F i).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    have ht : (∑ i : Fin 3, 3 * (F i).card) ≤ ∑ _i : Fin 3, (s.biUnion L).card :=
      Finset.sum_le_sum fun i _ => hF i
    rw [← Finset.mul_sum, ← hsum] at ht
    simp at ht
    omega
  obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hHall
  exact ⟨f, hf, fun i j hij heq => hij (congrArg part (hfinj heq))⟩

/-- Precolour a subset of one part, and extend a colouring of the remaining
vertices when those vertices have all avoided the preassigned colour. -/
public theorem threePartColouring_extend_oneColour {ι α : Type*} [DecidableEq α]
    (part : ι → Fin 3) (L : ι → Finset α) (p : ι → Prop) [DecidablePred p]
    (i : Fin 3) (c : α) (hpart : ∀ v, p v → part v = i)
    (hcol : ∀ v, p v → c ∈ L v)
    (hRest : HasListColouring (partAdj (fun v : {v // ¬ p v} => part v.val))
      (fun v : {v // ¬ p v} => (L v.val).erase c)) : HasListColouring (partAdj part) L := by
  obtain ⟨f, hf, hg⟩ := hRest
  let g : ι → α := fun v => if hv : p v then c else f ⟨v, hv⟩
  refine ⟨g, ?_, ?_⟩
  · intro v
    by_cases hv : p v
    · simpa [g, hv] using hcol v hv
    · simpa [g, hv] using Finset.mem_of_mem_erase (hf ⟨v, hv⟩)
  · intro v w hvw
    by_cases hv : p v <;> by_cases hw : p w
    · exact False.elim (hvw ((hpart v hv).trans (hpart w hw).symm))
    · simpa [g, hv, hw] using Ne.symm (Finset.ne_of_mem_erase (hf ⟨w, hw⟩))
    · simpa [g, hv, hw] using Finset.ne_of_mem_erase (hf ⟨v, hv⟩)
    · simpa [g, hv, hw] using hg ⟨v, hv⟩ ⟨w, hw⟩ hvw

end EFLF3
