module

public import EFLF3.Geometry

public section

namespace EFLF3

/-- Any two distinct lines of a linear space share at most one point. -/
theorem LinearSpace.inter_card_le_one (S : LinearSpace) {L M : Line}
    (hL : L ∈ S.lines) (hM : M ∈ S.lines) (hLM : L ≠ M) : (L ∩ M).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro p q hp hq
  by_contra hpq
  exact hLM (S.pair_unique hpq hL hM (Finset.mem_inter.mp hp).1
    (Finset.mem_inter.mp hq).1 (Finset.mem_inter.mp hp).2 (Finset.mem_inter.mp hq).2)

namespace Triangle

variable {S : LinearSpace} (tr : Triangle S)

/-- No line has more than five points. -/
theorem line_card_le_five (tr : Triangle S) {L : Line} (hL : L ∈ S.lines) : L.card ≤ 5 := by
  by_cases hA : L = tr.A
  · simp [hA, tr.A_card]
  by_cases hB : L = tr.B
  · simp [hB, tr.B_card]
  by_cases hC : L = tr.C
  · simp [hC, tr.C_card]
  exact (tr.other_line_card_le_four hL hA hB hC).trans (by decide)

private theorem no_point_on_two {L U V W : Line} (hL : L ∈ S.lines)
    (hU : U ∈ S.lines) (hV : V ∈ S.lines) (hW : W ∈ S.lines)
    (hLU : L ≠ U) (hLV : L ≠ V) (hLW : L ≠ W)
    (hLong : 3 ≤ L.card) (hCover : ∀ q ∈ L, q ∈ U ∨ q ∈ V ∨ q ∈ W)
    {p : Point} (hpL : p ∈ L) (hpU : p ∈ U) (hpV : p ∈ V) : False := by
  have hSub : L.erase p ⊆ L ∩ W := by
    intro q hq
    obtain ⟨hqp, hqL⟩ := Finset.mem_erase.mp hq
    refine Finset.mem_inter.mpr ⟨hqL, ?_⟩
    rcases hCover q hqL with hqU | hqV | hqW
    · exact (hLU (S.pair_unique hqp hL hU hqL hpL hqU hpU)).elim
    · exact (hLV (S.pair_unique hqp hL hV hqL hpL hqV hpV)).elim
    · exact hqW
  have hcard := (Finset.card_le_card hSub).trans (S.inter_card_le_one hL hW hLW)
  rw [Finset.card_erase_of_mem hpL] at hcard
  omega

private theorem mem_cover_of_not_outside {L : Line}
    (hOutside : ¬ (L ∩ tr.outside).Nonempty) {p : Point} (hp : p ∈ L) :
    p ∈ tr.A ∨ p ∈ tr.B ∨ p ∈ tr.C := by
  have hp' : p ∉ tr.outside := fun h => hOutside ⟨p, Finset.mem_inter.mpr ⟨hp, h⟩⟩
  simp only [outside, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
    Finset.mem_union, or_assoc] at hp'
  exact hp'

/-- A long line contained in the core, other than the three quintets,
    is a private triple. -/
theorem mem_privateTriples_of_internal {L : Line} (hL : L ∈ S.lines)
    (hA : L ≠ tr.A) (hB : L ≠ tr.B) (hC : L ≠ tr.C)
    (hLong : 3 ≤ L.card) (hOutside : ¬ (L ∩ tr.outside).Nonempty) : L ∈ tr.privateTriples := by
  have hCover : ∀ p ∈ L, p ∈ tr.A ∨ p ∈ tr.B ∨ p ∈ tr.C :=
    fun _ hp => tr.mem_cover_of_not_outside hOutside hp
  have hAB {p : Point} (hp : p ∈ L) (hpA : p ∈ tr.A) (hpB : p ∈ tr.B) : False :=
    no_point_on_two hL tr.A_mem tr.B_mem tr.C_mem hA hB hC hLong hCover hp hpA hpB
  have hBC {p : Point} (hp : p ∈ L) (hpB : p ∈ tr.B) (hpC : p ∈ tr.C) : False :=
    no_point_on_two hL tr.B_mem tr.C_mem tr.A_mem hB hC hA hLong
      (fun q hq => by simpa [or_comm, or_left_comm, or_assoc] using hCover q hq) hp hpB hpC
  have hCA {p : Point} (hp : p ∈ L) (hpC : p ∈ tr.C) (hpA : p ∈ tr.A) : False :=
    no_point_on_two hL tr.C_mem tr.A_mem tr.B_mem hC hA hB hLong
      (fun q hq => by simpa [or_comm, or_left_comm, or_assoc] using hCover q hq) hp hpC hpA
  let a := L ∩ tr.privateA
  let b := L ∩ tr.privateB
  let c := L ∩ tr.privateC
  have hSub : L ⊆ a ∪ b ∪ c := by
    intro p hp
    simp only [a, b, c, privateA, privateB, privateC, Finset.mem_union,
      Finset.mem_inter, Finset.mem_sdiff, hp, true_and]
    rcases hCover p hp with hpA | hpB | hpC
    · exact Or.inl (Or.inl ⟨hpA, fun h => h.elim (hAB hp hpA) (fun h => hCA hp h hpA)⟩)
    · exact Or.inl (Or.inr ⟨hpB, fun h => h.elim (hBC hp hpB) (fun h => hAB hp h hpB)⟩)
    · exact Or.inr ⟨hpC, fun h => h.elim (hCA hp hpC) (fun h => hBC hp h hpC)⟩
  have ha : a.card ≤ 1 := by
    refine (Finset.card_le_card (?_ : a ⊆ L ∩ tr.A)).trans (S.inter_card_le_one hL tr.A_mem hA)
    intro p hp
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp).1,
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp).2).1⟩
  have hb : b.card ≤ 1 := by
    refine (Finset.card_le_card (?_ : b ⊆ L ∩ tr.B)).trans (S.inter_card_le_one hL tr.B_mem hB)
    intro p hp
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp).1,
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp).2).1⟩
  have hc : c.card ≤ 1 := by
    refine (Finset.card_le_card (?_ : c ⊆ L ∩ tr.C)).trans (S.inter_card_le_one hL tr.C_mem hC)
    intro p hp
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp).1,
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp).2).1⟩
  have hSum := Finset.card_le_card hSub
  have hUpper := Finset.card_union_le (a ∪ b) c
  have hUpper' := Finset.card_union_le a b
  exact tr.mem_privateTriples.mpr ⟨hL, by omega,
    Finset.card_pos.mp (by omega : 0 < a.card), Finset.card_pos.mp (by omega : 0 < b.card),
    Finset.card_pos.mp (by omega : 0 < c.card)⟩

/-- Each long nonanchor line is private or exterior. -/
theorem long_line_partition {L : Line} (hL : L ∈ S.lines)
    (hA : L ≠ tr.A) (hB : L ≠ tr.B) (hC : L ≠ tr.C) (hLong : 3 ≤ L.card) :
    L ∈ tr.privateTriples ∨ L ∈ tr.exteriorLongLines := by
  by_cases hOutside : (L ∩ tr.outside).Nonempty
  · have hCard := tr.other_line_card_le_four hL hA hB hC
    exact Or.inr (tr.mem_exteriorLongLines.mpr ⟨hL, by omega, hOutside⟩)
  · exact Or.inl (tr.mem_privateTriples_of_internal hL hA hB hC hLong hOutside)

end Triangle

end EFLF3
