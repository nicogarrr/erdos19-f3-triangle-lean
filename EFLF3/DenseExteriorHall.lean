module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace EFLF3

/-- The vertices whose lists omit a given colour. -/
@[expose] public def omittedAt {ι α : Type*} [Fintype ι] [DecidableEq α]
    (L : ι → Finset α) (a : α) : Finset ι :=
  Finset.univ.filter fun i => a ∉ L i

/-- Hall's exterior-row check with at most three reserved colours. In the
hard case the palette has at least six colours, each vertex forbids at most
two of them, and at most one colour can be forbidden on five leaves. -/
public theorem dense_row_completion {ι α : Type*} [Fintype ι] [DecidableEq α]
    (P : Finset α) (L : ι → Finset α) (hsub : ∀ i, L i ⊆ P)
    (hN : Fintype.card ι ≤ P.card) (hsize : ∀ i, P.card - 2 ≤ (L i).card)
    (heasyOrPal : Fintype.card ι ≤ P.card - 2 ∨ 6 ≤ P.card)
    (h5 : ∀ a ∈ P, (omittedAt L a).card ≤ 5)
    (huniq : ∀ a ∈ P, ∀ b ∈ P, 4 < (omittedAt L a).card → 4 < (omittedAt L b).card → a = b) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp
  intro U
  let V := U.biUnion L
  change U.card ≤ V.card
  have hVU : V ⊆ P := Finset.biUnion_subset.mpr fun i _ => hsub i
  have hin (i : ι) (hi : i ∈ U) : (L i).card ≤ V.card := Finset.card_le_card fun a ha =>
    Finset.mem_biUnion.mpr ⟨i, hi, ha⟩
  have hVP := Finset.card_le_card hVU
  have hcardU := Finset.card_le_univ U
  have hmiss {a : α} (ha : a ∉ V) : U.card ≤ (omittedAt L a).card := by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm => ha (Finset.mem_biUnion.mpr ⟨i, hi, hm⟩)⟩
  by_cases hUn : U.Nonempty
  · obtain ⟨i, hi⟩ := hUn
    rcases heasyOrPal with hn | hp
    · exact (hcardU.trans (hn.trans (hsize i))).trans (hin i hi)
    have hv4 : 4 ≤ V.card := (by omega : 4 ≤ P.card - 2).trans ((hsize i).trans (hin i hi))
    by_cases hU4 : U.card ≤ 4
    · exact hU4.trans hv4
    by_cases hU5 : U.card = 5
    · have hdiff : (P \ V).card ≤ 1 := Finset.card_le_one.mpr (by
        intro a ha b hb
        have hap := (Finset.mem_sdiff.mp ha).1
        have hbp := (Finset.mem_sdiff.mp hb).1
        have ham := hmiss (Finset.mem_sdiff.mp ha).2
        have hbm := hmiss (Finset.mem_sdiff.mp hb).2
        exact huniq a hap b hbp (by omega) (by omega))
      rw [Finset.card_sdiff_of_subset hVU] at hdiff
      omega
    · have heq : P = V := Finset.Subset.antisymm (by
        intro a ha
        by_contra hn
        have hmiss' := hmiss hn
        have h5' := h5 a ha
        omega) hVU
      exact hcardU.trans (heq ▸ hN)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hUn]

/-- Parameter form matching the exterior rows: `K` covered interiors, `g`
precoloured lines, `k` reserved colours. The small-gap hypothesis is exactly
that three remaining long lines, and up to `k` fixed pairs, meet the row. -/
public theorem dense_row_completion_numeric {ι α : Type*} [Fintype ι] [DecidableEq α]
    (P : Finset α) (L : ι → Finset α) (K g k : ℕ)
    (hgK : g ≤ K) (hK : K ≤ 12) (hk : k ≤ 3)
    (hN : Fintype.card ι = 12 - K) (hP : P.card = 12 - g)
    (hsub : ∀ i, L i ⊆ P) (hsize : ∀ i, 12 - g - 2 ≤ (L i).card)
    (hsmall : K - g ≤ 1 → g ≤ 3 + k)
    (h5 : ∀ a ∈ P, (omittedAt L a).card ≤ 5)
    (huniq : ∀ a ∈ P, ∀ b ∈ P, 4 < (omittedAt L a).card → 4 < (omittedAt L b).card → a = b) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  apply dense_row_completion P L hsub (by omega) (by simpa only [hP] using hsize) _ h5 huniq
  by_cases h : K - g ≤ 1
  · have hh := hsmall h
    exact Or.inr (by omega)
  · exact Or.inl (by omega)

/-- The excess incidence of a colour is one fewer than the size of its fibre.
Repeated uses of each distinct reserved colour can be subtracted independently
from the count of colours blocked by the chosen incidences. -/
public theorem used_colours_plus_savings_le {ι α : Type*} [DecidableEq α]
    (F : Finset ι) (c : ι → α) (R : Finset α) :
    (F.image c).card + (∑ a ∈ R, ((F.filter fun i => c i = a).card - 1)) ≤ F.card := by
  classical
  let V := F.image c
  let sz (a : α) := (F.filter fun i => c i = a).card
  have hF : F.card = ∑ a ∈ V, sz a := Finset.card_eq_sum_card_image c F
  have hsz (a) (ha : a ∈ V) : 1 ≤ sz a := by
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp ha
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩
  have hR : ∑ a ∈ R, (sz a - 1) = ∑ a ∈ R ∩ V, (sz a - 1) := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro a _ hra
    have hav : a ∉ V := fun h => hra (Finset.mem_inter.mpr ⟨‹a ∈ R›, h⟩)
    have hz : (F.filter fun i => c i = a) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hav (Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
    simp [sz, hz]
  have hEq : V.card + ∑ a ∈ V, (sz a - 1) = ∑ a ∈ V, sz a := by
    calc
      _ = ∑ a ∈ V, (1 + (sz a - 1)) := by simp [Finset.sum_add_distrib]
      _ = _ := Finset.sum_congr rfl fun a ha => by have := hsz a ha; omega
  have hfinal : V.card + (∑ a ∈ R, (sz a - 1)) ≤ F.card := by
    calc
      _ = V.card + (∑ a ∈ R ∩ V, (sz a - 1)) := by rw [← hR]
      _ ≤ V.card + (∑ a ∈ V, (sz a - 1)) :=
        Nat.add_le_add_left (Finset.sum_le_sum_of_subset Finset.inter_subset_right) _
      _ = F.card := hEq.trans hF.symm
  simpa only [V, sz] using hfinal

end EFLF3
