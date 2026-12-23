module

public import EFLF3.Model
public import Mathlib.Data.Finset.Prod

public section

namespace EFLF3

namespace Triangle

variable {S : LinearSpace} (tr : Triangle S)

/-- There are exactly three private points on the first quintet. -/
theorem card_privateA : tr.privateA.card = 3 := by
  rw [privateA, Finset.card_sdiff, tr.A_card, Finset.inter_comm (_ ∪ _), Finset.inter_union_distrib_left,
    tr.AB_inter, Finset.inter_comm tr.A tr.C, tr.CA_inter]
  simp [Ne.symm tr.ca_ne_ab]

/-- There are exactly three private points on the second quintet. -/
theorem card_privateB : tr.privateB.card = 3 := by
  rw [privateB, Finset.card_sdiff, tr.B_card, Finset.inter_comm (_ ∪ _), Finset.inter_union_distrib_left,
    tr.BC_inter, Finset.inter_comm tr.B tr.A, tr.AB_inter]
  simp [Ne.symm tr.ab_ne_bc]

/-- There are exactly three private points on the third quintet. -/
theorem card_privateC : tr.privateC.card = 3 := by
  rw [privateC, Finset.card_sdiff, tr.C_card, Finset.inter_comm (_ ∪ _), Finset.inter_union_distrib_left,
    tr.CA_inter, Finset.inter_comm tr.C tr.B, tr.BC_inter]
  simp [Ne.symm tr.bc_ne_ca]

/-- There are exactly three points outside the three quintets. -/
theorem card_outside : tr.outside.card = 3 := by
  rw [outside, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_union, Finset.card_union tr.A tr.B, tr.A_card, tr.B_card, tr.C_card,
    tr.AB_inter, Finset.card_singleton, Finset.union_inter_distrib_right,
    Finset.inter_comm tr.A tr.C, tr.CA_inter, tr.BC_inter]
  simp [Ne.symm tr.bc_ne_ca]

@[simp] theorem mem_privateTriples {L : Line} : L ∈ tr.privateTriples ↔
    L ∈ S.lines ∧ L.card = 3 ∧ (L ∩ tr.privateA).Nonempty ∧
      (L ∩ tr.privateB).Nonempty ∧ (L ∩ tr.privateC).Nonempty := by
  simp [privateTriples]

@[simp] theorem mem_exteriorLongLines {L : Line} : L ∈ tr.exteriorLongLines ↔
    L ∈ S.lines ∧ (L.card = 3 ∨ L.card = 4) ∧ (L ∩ tr.outside).Nonempty := by
  simp [exteriorLongLines]

/-- A private triple is determined by one private point from each of the first
    two quintets. There are just nine such pairs. -/
theorem T_le_nine : tr.T ≤ 9 := by
  classical
  have witnesses : ∀ L : tr.privateTriples,
      ∃ p q : Point, p ∈ tr.privateA ∧ q ∈ tr.privateB ∧ p ∈ L.val ∧ q ∈ L.val := by
    intro L
    obtain ⟨p, hp⟩ := (tr.mem_privateTriples.mp L.property).2.2.1
    obtain ⟨q, hq⟩ := (tr.mem_privateTriples.mp L.property).2.2.2.1
    exact ⟨p, q, (Finset.mem_inter.mp hp).2, (Finset.mem_inter.mp hq).2,
      (Finset.mem_inter.mp hp).1, (Finset.mem_inter.mp hq).1⟩
  choose p q hp hq hpL hqL using witnesses
  let f : tr.privateTriples → (tr.privateA ×ˢ tr.privateB : Finset (Point × Point)) :=
    fun L => ⟨(p L, q L), Finset.mem_product.mpr ⟨hp L, hq L⟩⟩
  have hinj : Function.Injective f := by
    intro L M h
    have heq := congrArg Subtype.val h
    have hp_eq : p L = p M := congrArg Prod.fst heq
    have hq_eq : q L = q M := congrArg Prod.snd heq
    have hpq : p L ≠ q L := by
      intro hpq
      have hap : p L ∈ tr.A := (Finset.mem_sdiff.mp (hp L)).1
      have haq : q L ∉ tr.A := fun haq' =>
        (Finset.mem_sdiff.mp (hq L)).2 (Finset.mem_union.mpr (Or.inr haq'))
      exact haq (hpq ▸ hap)
    apply Subtype.ext
    exact S.pair_unique hpq (tr.mem_privateTriples.mp L.property).1
      (tr.mem_privateTriples.mp M.property).1 (hpL L) (hqL L)
      (hp_eq.symm ▸ hpL M) (hq_eq.symm ▸ hqL M)
  have hcard := Finset.card_le_card_of_injective hinj
  rw [Finset.card_product, tr.card_privateA, tr.card_privateB] at hcard
  exact hcard

/-- The putative census band with at least ten private triples is empty. -/
theorem no_T_ge_ten (h : 10 ≤ tr.T) : False := by
  have ht := tr.T_le_nine
  omega

end Triangle

end EFLF3
