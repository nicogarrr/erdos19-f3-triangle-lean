module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Max

namespace EFLF3

/-- A proper colouring from prescribed finite lists. -/
@[expose] public def HasListColouring {ι α : Type*} [DecidableEq α]
    (G : ι → ι → Prop) (L : ι → Finset α) : Prop :=
  ∃ f : ι → α, (∀ i, f i ∈ L i) ∧ (∀ i j, G i j → f i ≠ f j)

/-- A non-colourable `k`-list assignment has a non-colourable `k`-list
assignment on the same graph with fewer colours than vertices. -/
public theorem smallPot {ι α : Type*} [Fintype ι] [DecidableEq α]
    (G : ι → ι → Prop) (hG : ∀ i, ¬ G i i) (L : ι → Finset α) (k : ℕ)
    (hL : ∀ i, k ≤ (L i).card) (hbad : ¬ HasListColouring G L) :
    ∃ M : ι → Finset α, (∀ i, (M i).card = k) ∧
      (Finset.univ.biUnion M).card < Fintype.card ι ∧ ¬ HasListColouring G M := by
  classical
  let bad := (Finset.univ : Finset (Finset ι)).filter fun s => (s.biUnion L).card < s.card
  have hbadNonempty : bad.Nonempty := by
    by_contra! hn
    have hHall : ∀ s : Finset ι, s.card ≤ (s.biUnion L).card := by
      intro s
      by_contra! hs
      have hmem : s ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
      simp [hn] at hmem
    obtain ⟨g, hgInj, hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hHall
    exact hbad ⟨g, hg, fun i j hij heq => hG i ((hgInj heq).symm ▸ hij)⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image bad Finset.card hbadNonempty
  have hSbad : (S.biUnion L).card < S.card := (Finset.mem_filter.mp hS).2
  let P := S.biUnion L
  have hP : P.card < Fintype.card ι :=
    lt_of_lt_of_le hSbad (Finset.card_le_univ S)
  have hkP : k ≤ P.card := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hSbad)
    exact le_trans (hL i) (Finset.card_le_card (by
      intro a ha
      exact Finset.mem_biUnion.mpr ⟨i, hi, ha⟩))
  let J := {i : ι // i ∉ S}
  let Out : J → Finset α := fun i => L i.val \ P
  have houtHall : ∀ t : Finset J, t.card ≤ (t.biUnion Out).card := by
    intro t
    let U := t.map ⟨Subtype.val, Subtype.val_injective⟩
    have hUcard : U.card = t.card := Finset.card_map _
    have hSU : Disjoint S U := by
      rw [Finset.disjoint_left]
      intro i hi hui
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hui
      exact j.property hi
    have hcardSU : (S ∪ U).card = S.card + t.card := by
      rw [Finset.card_union_of_disjoint hSU, hUcard]
    have hunion : (S ∪ U).biUnion L = P ∪ t.biUnion Out := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff, U, P, Out]
      constructor
      · rintro ⟨i, hi | hU, ha⟩
        · exact Or.inl ⟨i, hi, ha⟩
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hU
          by_cases hal : ∃ i ∈ S, a ∈ L i
          · exact Or.inl hal
          · exact Or.inr ⟨j, hj, ha, hal⟩
      · rintro (⟨i, hi, ha⟩ | ⟨j, hj, ha, _⟩)
        · exact ⟨i, Or.inl hi, ha⟩
        · exact ⟨j.val, Or.inr (Finset.mem_map.mpr ⟨j, hj, rfl⟩), ha⟩
    by_contra! ht
    have hbigBad : S ∪ U ∈ bad := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hunion, hcardSU]
      have hle := Finset.card_union_le P (t.biUnion Out)
      change P.card < S.card at hSbad
      omega
    have hbig := hmax _ hbigBad
    rw [hcardSU] at hbig
    omega
  obtain ⟨g, hgInj, hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' Out).mp houtHall
  obtain ⟨Q, hQP, hQ⟩ := Finset.exists_subset_card_eq hkP
  have hex : ∀ i, ∃ M : Finset α, M ⊆ L i ∧ M.card = k := fun i =>
    Finset.exists_subset_card_eq (hL i)
  choose N hN hNk using hex
  let M : ι → Finset α := fun i => if i ∈ S then N i else Q
  refine ⟨M, fun i => ?_, ?_, ?_⟩
  · by_cases hi : i ∈ S <;> simp [M, hi, hNk, hQ]
  · apply lt_of_le_of_lt _ hP
    apply Finset.card_le_card
    intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    by_cases hr : i ∈ S
    · exact Finset.mem_biUnion.mpr ⟨i, hr, hN i (by simpa [M, hr] using hi)⟩
    · exact hQP (by simpa [M, hr] using hi)
  · rintro ⟨f, hf, hproper⟩
    let c : ι → α := fun i => if hi : i ∈ S then f i else g ⟨i, hi⟩
    have hcS : ∀ i ∈ S, f i ∈ L i := fun i hi => hN i (by simpa [M, hi] using hf i)
    have hcP : ∀ i ∈ S, f i ∈ P := fun i hi => Finset.mem_biUnion.mpr ⟨i, hi, hcS i hi⟩
    have hout : ∀ i : J, g i ∈ L i.val ∧ g i ∉ P := fun i => Finset.mem_sdiff.mp (hg i)
    apply hbad
    refine ⟨c, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ S
      · simpa [c, hi] using hcS i hi
      · simpa [c, hi] using (hout ⟨i, hi⟩).1
    · intro i j hij
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · simpa [c, hi, hj] using hproper i j hij
      · simpa [c, hi, hj] using (show f i ≠ g ⟨j, hj⟩ from fun heq =>
            (hout ⟨j, hj⟩).2 (heq ▸ hcP i hi))
      · simpa [c, hi, hj] using (show g ⟨i, hi⟩ ≠ f j from fun heq =>
            (hout ⟨i, hi⟩).2 (heq.symm ▸ hcP j hj))
      · have hne : g ⟨i, hi⟩ ≠ g ⟨j, hj⟩ := by
          intro heq
          have heq' : i = j := congrArg Subtype.val (hgInj heq)
          exact hG i (heq'.symm ▸ hij)
        simpa [c, hi, hj] using hne

end EFLF3
