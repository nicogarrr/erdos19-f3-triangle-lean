module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic

namespace EFLF3

private def candidatePairs {α : Type*} [DecidableEq α] (X Y : Finset α) : Finset (Finset α) :=
  ((X ×ˢ Y).filter fun p => p.1 ≠ p.2).image fun p => {p.1, p.2}

private theorem mem_candidatePairs {α : Type*} [DecidableEq α] {X Y : Finset α}
    {P : Finset α} : P ∈ candidatePairs X Y ↔
      ∃ x ∈ X, ∃ y ∈ Y, x ≠ y ∧ P = {x, y} := by
  simp [candidatePairs, Finset.mem_image, Finset.mem_filter, Finset.mem_product, eq_comm,
    and_assoc, and_left_comm]
  constructor
  · rintro ⟨a, b, hne, ha, hb, hP⟩
    exact ⟨a, ha, b, hne, hb, hP⟩
  · rintro ⟨a, ha, b, hne, hb, hP⟩
    exact ⟨a, b, hne, ha, hb, hP⟩

private theorem pair_left_inj {α : Type*} [DecidableEq α] {a b c : α}
    (hbc : b ≠ c) (hab : a ≠ b) : ({a, b} : Finset α) ≠ {a, c} := by
  intro h
  have hmem : b ∈ ({a, c} : Finset α) := h ▸ (by simp : b ∈ ({a, b} : Finset α))
  simp [Ne.symm hab, hbc] at hmem

private theorem three_sub_of_notMem_pair {α : Type*} [DecidableEq α]
    (X : Finset α) (a b : α) (hX : 3 ≤ X.card) : ∃ c ∈ X, c ≠ a ∧ c ≠ b := by
  have hpair : ({a,b} : Finset α).card ≤ 2 := by
    by_cases h : a = b <;> simp [h]
  obtain ⟨c, hc, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a,b} : Finset α)) (t := X) (by omega)
  exact ⟨c, hc, by simpa using hnot⟩

private theorem card_candidatePairs_ge_three {α : Type*} [DecidableEq α]
    (X Y : Finset α) (hX : 3 ≤ X.card) (hY : 2 ≤ Y.card) :
    3 ≤ (candidatePairs X Y).card := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Y.card)
  by_cases haX : a ∈ X <;> by_cases hbX : b ∈ X
  · obtain ⟨c, hc, hca, hcb⟩ := three_sub_of_notMem_pair X a b hX
    refine Finset.two_lt_card.mpr ⟨{a,b}, ?_, {a,c}, ?_, {b,c}, ?_, ?_, ?_, ?_⟩
    · exact mem_candidatePairs.mpr ⟨a, haX, b, hb, hab, rfl⟩
    · exact mem_candidatePairs.mpr ⟨c, hc, a, ha, hca, by ext z; simp [or_comm]⟩
    · exact mem_candidatePairs.mpr ⟨c, hc, b, hb, hcb, by ext z; simp [or_comm]⟩
    · exact pair_left_inj (Ne.symm hcb) hab
    · intro heq
      have : a ∈ ({b,c} : Finset α) := heq ▸ (by simp : a ∈ ({a,b} : Finset α))
      simp [hab, Ne.symm hca] at this
    · intro heq
      have : a ∈ ({b,c} : Finset α) := heq ▸ (by simp : a ∈ ({a,c} : Finset α))
      simp [hab, Ne.symm hca] at this
  · obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp
      (show 1 < (X.erase a).card by rw [Finset.card_erase_of_mem haX]; omega)
    have hca := Finset.ne_of_mem_erase hc
    have hcb : c ≠ b := fun h => hbX (h ▸ Finset.mem_of_mem_erase hc)
    have hdb : d ≠ b := fun h => hbX (h ▸ Finset.mem_of_mem_erase hd)
    have hda := Finset.ne_of_mem_erase hd
    refine Finset.two_lt_card.mpr ⟨{b,a}, ?_, {b,c}, ?_, {b,d}, ?_, ?_, ?_, ?_⟩
    · exact mem_candidatePairs.mpr ⟨a, haX, b, hb, hab, by ext z; simp [or_comm]⟩
    · exact mem_candidatePairs.mpr ⟨c, Finset.mem_of_mem_erase hc, b, hb, hcb, by ext z; simp [or_comm]⟩
    · exact mem_candidatePairs.mpr ⟨d, Finset.mem_of_mem_erase hd, b, hb, hdb, by ext z; simp [or_comm]⟩
    · exact pair_left_inj (Ne.symm hca) (Ne.symm hab)
    · exact pair_left_inj (Ne.symm hda) (Ne.symm hab)
    · exact pair_left_inj hcd (Ne.symm hcb)
  · obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp
      (show 1 < (X.erase b).card by rw [Finset.card_erase_of_mem hbX]; omega)
    have hcb := Finset.ne_of_mem_erase hc
    have hca : c ≠ a := fun h => haX (h ▸ Finset.mem_of_mem_erase hc)
    have hda : d ≠ a := fun h => haX (h ▸ Finset.mem_of_mem_erase hd)
    have hdb := Finset.ne_of_mem_erase hd
    refine Finset.two_lt_card.mpr ⟨{a,b}, ?_, {a,c}, ?_, {a,d}, ?_, ?_, ?_, ?_⟩
    · exact mem_candidatePairs.mpr ⟨b, hbX, a, ha, Ne.symm hab, by ext z; simp [or_comm]⟩
    · exact mem_candidatePairs.mpr ⟨c, Finset.mem_of_mem_erase hc, a, ha, hca, by ext z; simp [or_comm]⟩
    · exact mem_candidatePairs.mpr ⟨d, Finset.mem_of_mem_erase hd, a, ha, hda, by ext z; simp [or_comm]⟩
    · exact pair_left_inj (Ne.symm hcb) hab
    · exact pair_left_inj (Ne.symm hdb) hab
    · exact pair_left_inj hcd (Ne.symm hca)
  · obtain ⟨c, hc, d, hd, e, he, hcd, hce, hde⟩ := Finset.two_lt_card.mp (by omega : 2 < X.card)
    have ne_a : ∀ x ∈ X, x ≠ a := fun x hx h => haX (h ▸ hx)
    refine Finset.two_lt_card.mpr ⟨{a,c}, ?_, {a,d}, ?_, {a,e}, ?_, ?_, ?_, ?_⟩
    · exact mem_candidatePairs.mpr ⟨c, hc, a, ha, ne_a c hc, by ext z; simp [or_comm]⟩
    · exact mem_candidatePairs.mpr ⟨d, hd, a, ha, ne_a d hd, by ext z; simp [or_comm]⟩
    · exact mem_candidatePairs.mpr ⟨e, he, a, ha, ne_a e he, by ext z; simp [or_comm]⟩
    · exact pair_left_inj hcd (Ne.symm (ne_a c hc))
    · exact pair_left_inj hce (Ne.symm (ne_a c hc))
    · exact pair_left_inj hde (Ne.symm (ne_a d hd))

private theorem card_candidatePairs_ge_four {α : Type*} [DecidableEq α]
    (X Y : Finset α) (hX : 2 ≤ X.card) (hY : 2 ≤ Y.card) (hdis : Disjoint X Y) :
    4 ≤ (candidatePairs X Y).card := by
  classical
  have hxy (p : α × α) (hp : p ∈ X ×ˢ Y) : p.1 ≠ p.2 := by
    intro h
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    exact Finset.disjoint_left.mp hdis hx (h ▸ hy)
  have heq : (X ×ˢ Y).filter (fun p => p.1 ≠ p.2) = X ×ˢ Y :=
    Finset.filter_true_of_mem hxy
  unfold candidatePairs
  rw [heq, Finset.card_image_of_injOn]
  · rw [Finset.card_product]
    exact Nat.mul_le_mul hX hY
  · intro p hp q hq hh
    obtain ⟨hpX, hpY⟩ := Finset.mem_product.mp hp
    obtain ⟨hqX, hqY⟩ := Finset.mem_product.mp hq
    change ({p.1, p.2} : Finset α) = {q.1, q.2} at hh
    have hp1 : p.1 ∈ ({q.1, q.2} : Finset α) := hh ▸ (by simp : p.1 ∈ ({p.1,p.2} : Finset α))
    have hp2 : p.2 ∈ ({q.1, q.2} : Finset α) := hh ▸ (by simp : p.2 ∈ ({p.1,p.2} : Finset α))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    exact Prod.ext (hp1.resolve_right fun h => Finset.disjoint_left.mp hdis hpX (h ▸ hqY))
      (hp2.resolve_left fun h => Finset.disjoint_left.mp hdis hqX (h ▸ hpY))

private theorem choose_avoiding_pairs {ι α : Type*} [Fintype ι] [DecidableEq α]
    (X Y : Finset α) (L : ι → Finset α) (hL : ∀ i, 2 ≤ (L i).card)
    (hb : ((Finset.univ : Finset ι).filter fun i => (L i).card = 2).card <
      (candidatePairs X Y).card) :
    ∃ x ∈ X, ∃ y ∈ Y, x ≠ y ∧ ∀ i, ∃ a ∈ L i, a ≠ x ∧ a ≠ y := by
  classical
  let B := ((Finset.univ : Finset ι).filter fun i => (L i).card = 2).image L
  have hcard : B.card < (candidatePairs X Y).card := lt_of_le_of_lt Finset.card_image_le hb
  obtain ⟨P, hp, hpB⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨x, hx, y, hy, hxy, hPeq⟩ := mem_candidatePairs.mp hp
  refine ⟨x, hx, y, hy, hxy, fun i => ?_⟩
  by_contra! hn
  have hsub : L i ⊆ P := by
    intro a ha
    rw [hPeq]
    exact Finset.mem_insert.mpr (em (a = x) |>.imp id (fun h => Finset.mem_singleton.mpr (hn a ha h)))
  have hPc : P.card = 2 := hPeq ▸ Finset.card_pair hxy
  have hEq : L i = P := Finset.eq_of_subset_of_card_le hsub (hPc ▸ hL i)
  apply hpB
  refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hEq⟩
  rw [hEq, hPc]

/-- If at most two other vertices have two-element lists and the rest have
longer lists, two vertices with lists of lengths three and two can take
unequal colours while leaving a legal colour for each other vertex. -/
public theorem choose_pair_avoiding_two_blockers {ι α : Type*} [Fintype ι] [DecidableEq α]
    (X Y : Finset α) (L : ι → Finset α) (hX : 3 ≤ X.card) (hY : 2 ≤ Y.card)
    (hL : ∀ i, 2 ≤ (L i).card)
    (hb : ((Finset.univ : Finset ι).filter fun i => (L i).card = 2).card ≤ 2) :
    ∃ x ∈ X, ∃ y ∈ Y, x ≠ y ∧ ∀ i, ∃ a ∈ L i, a ≠ x ∧ a ≠ y := by
  classical
  exact choose_avoiding_pairs X Y L hL (lt_of_le_of_lt hb (card_candidatePairs_ge_three X Y hX hY))

/-- The colour-selection form of 2-list colourability of `K_{2,3}`.
The parts have two vertices and at most three vertices respectively. -/
public theorem choose_pair_bipartite_two_lists {ι α : Type*} [Fintype ι] [DecidableEq α]
    (X Y : Finset α) (L : ι → Finset α) (hι : Fintype.card ι ≤ 3)
    (hX : 2 ≤ X.card) (hY : 2 ≤ Y.card) (hL : ∀ i, 2 ≤ (L i).card) :
    ∃ x ∈ X, ∃ y ∈ Y, ∀ i, ∃ a ∈ L i, a ≠ x ∧ a ≠ y := by
  classical
  by_cases hdis : Disjoint X Y
  · have hfilter : ((Finset.univ : Finset ι).filter fun i => (L i).card = 2).card ≤ 3 :=
      le_trans (Finset.card_le_univ _) hι
    obtain ⟨x, hx, y, hy, _, hout⟩ := choose_avoiding_pairs X Y L hL
      (lt_of_le_of_lt hfilter (card_candidatePairs_ge_four X Y hX hY hdis))
    exact ⟨x, hx, y, hy, hout⟩
  · rw [Finset.not_disjoint_iff] at hdis
    obtain ⟨x, hx, hy⟩ := hdis
    refine ⟨x, hx, x, hy, fun i => ?_⟩
    obtain ⟨a, ha, hax⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {x}) (t := L i) (by simp; have := hL i; omega)
    exact ⟨a, ha, by simpa using hax, by simpa using hax⟩

end EFLF3
