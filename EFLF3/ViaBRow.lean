module

public import Mathlib.Combinatorics.Hall.Finite
public import EFLF3.Model

@[expose] public section

namespace EFLF3

/-- Complete one exterior row from a fixed palette. Either every list is as
large as the row, or small subsets are covered by the six-colour lower bound
and every larger subset sees every colour. -/
theorem viaB_row_completion {ι α : Type*} [Fintype ι] [DecidableEq α]
    (L : ι → Finset α) (palette : Finset α)
    (hcap : Fintype.card ι ≤ palette.card)
    (h : (∀ i, Fintype.card ι ≤ (L i).card) ∨
      ((∀ i, 6 ≤ (L i).card) ∧
      (∀ c ∈ palette, ((Finset.univ : Finset ι).filter fun i => c ∉ L i).card ≤ 6))) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' L).1
  intro s
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi⟩ := hs
    have h_i : (L i).card ≤ (s.biUnion L).card :=
      Finset.card_le_card (Finset.subset_biUnion_of_mem L hi)
    rcases h with h_all | ⟨h_low,h_missing⟩
    · exact (Finset.card_le_univ s).trans ((h_all i).trans h_i)
    · by_cases h_small : s.card ≤ 6
      · exact h_small.trans ((h_low i).trans h_i)
      · have h_palette : palette ⊆ s.biUnion L := by
          intro c hc
          by_contra h_no
          have hsub : s ⊆ (Finset.univ : Finset ι).filter (fun j => c ∉ L j) := by
            intro j hj
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            intro h_yes
            exact h_no (Finset.subset_biUnion_of_mem L hj h_yes)
          exact h_small ((Finset.card_le_card hsub).trans (h_missing c hc))
        exact (Finset.card_le_univ s).trans (hcap.trans (Finset.card_le_card h_palette))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- The exact numerical alternatives used in Vía B give the previous Hall
condition. `D = 12 - K`; a list loses at most two of the `12 - g` free colours. -/
theorem viaB_row_completion_numeric {ι α : Type*} [Fintype ι] [DecidableEq α]
    (L : ι → Finset α) (palette : Finset α) (K g : Nat)
    (hKg : g ≤ K) (hK : K ≤ 12)
    (hrow : Fintype.card ι = 12-K) (hpal : palette.card = 12-g)
    (hlist : ∀ i, 12-g-2 ≤ (L i).card)
    (hsmall : K-g ≤ 1 → g ≤ 4)
    (hmissing : ∀ c ∈ palette, ((Finset.univ : Finset ι).filter fun i => c ∉ L i).card ≤ 6) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  apply viaB_row_completion L palette (by omega)
  by_cases hlarge : K-g ≥ 2
  · left
    intro i
    have := hlist i
    omega
  · right
    refine ⟨?_,hmissing⟩
    intro i
    have := hlist i
    have := hsmall (by omega)
    omega

end EFLF3
