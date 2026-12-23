module

public import EFLF3.Incidence
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace EFLF3

open scoped BigOperators

namespace LinearSpace

variable (S : LinearSpace)

/-- At a fixed point, the other points on lines through it are disjoint.
One can count contacts in any fixed set not containing the fixed point. -/
public theorem contact_card_eq_sum (F : Finset Line) (p : Point) (W : Finset Point)
    (hF : F ⊆ S.lines) (hp : ∀ L ∈ F, p ∈ L) (hw : p ∉ W) :
    (F.biUnion fun L => L ∩ W).card = ∑ L ∈ F, (L ∩ W).card := by
  classical
  apply Finset.card_biUnion
  intro L hL M hM hne
  change Disjoint (L ∩ W) (M ∩ W)
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨hxL, hxW⟩ := Finset.mem_inter.mp hx
  have hn : p ≠ x := fun he => hw (he.symm ▸ hxW)
  exact hne (S.pair_unique hn (hF hL) (hF hM) (hp L hL) hxL (hp M hM) (Finset.mem_inter.mp hy).1)

public theorem contact_sum_le (F : Finset Line) (p : Point) (W : Finset Point)
    (hF : F ⊆ S.lines) (hp : ∀ L ∈ F, p ∈ L) (hw : p ∉ W) :
    (∑ L ∈ F, (L ∩ W).card) ≤ W.card := by
  classical
  rw [← S.contact_card_eq_sum F p W hF hp hw]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))

public theorem through_point_card_le_contacts (F : Finset Line) (p : Point) (W : Finset Point)
    (hF : F ⊆ S.lines) (hp : ∀ L ∈ F, p ∈ L) (hw : p ∉ W)
    (hTouch : ∀ L ∈ F, (L ∩ W).Nonempty) : F.card ≤ W.card := by
  classical
  calc
    F.card = ∑ _ ∈ F, 1 := by simp
    _ ≤ ∑ L ∈ F, (L ∩ W).card := Finset.sum_le_sum fun L hL => Finset.card_pos.mpr (hTouch L hL)
    _ ≤ W.card := S.contact_sum_le F p W hF hp hw

/-- At most seven long lines through a point in a space with fifteen points. -/
public theorem long_at_point_card_le_seven (F : Finset Line) (p : Point)
    (hF : F ⊆ S.lines) (hp : ∀ L ∈ F, p ∈ L) (hLong : ∀ L ∈ F, 3 ≤ L.card) :
    F.card ≤ 7 := by
  classical
  let W := (Finset.univ : Finset Point).erase p
  have hW : W.card = 14 := by simp [W, Finset.card_erase_of_mem]
  have hBound := S.contact_sum_le F p W hF hp (by simp [W])
  have hset (L) : L ∩ W = L.erase p := by
    ext x
    simp [W, and_comm]
  have hle : 2 * F.card ≤ ∑ L ∈ F, (L ∩ W).card := by
    rw [Nat.mul_comm, ← Finset.sum_const_nat (fun _ _ => rfl)]
    exact Finset.sum_le_sum fun L hL => by
      have := hLong L hL
      rw [hset, Finset.card_erase_of_mem (hp L hL)]
      omega
  omega

/-- Equality in the seven-line bound forces seven triples, and every point
other than the centre lies on one of these triples. -/
public theorem long_at_point_seven_saturated (F : Finset Line) (p : Point)
    (hF : F ⊆ S.lines) (hp : ∀ L ∈ F, p ∈ L) (hLong : ∀ L ∈ F, 3 ≤ L.card)
    (hcard : F.card = 7) : (∀ L ∈ F, L.card = 3) ∧
      ∀ x : Point, x ≠ p → ∃ L ∈ F, x ∈ L := by
  classical
  let W := (Finset.univ : Finset Point).erase p
  let C := F.biUnion fun L => L ∩ W
  let sz (L : Line) := (L ∩ W).card
  have hW : W.card = 14 := by simp [W, Finset.card_erase_of_mem]
  have hCW : C ⊆ W := Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right)
  have hC := S.contact_card_eq_sum F p W hF hp (by simp [W])
  have hset (L) : L ∩ W = L.erase p := by ext x; simp [W, and_comm]
  have hsz (L) (hL : L ∈ F) : 2 ≤ sz L := by
    have := hLong L hL
    simp only [sz, hset, Finset.card_erase_of_mem (hp L hL)]
    omega
  have hle : 2 * F.card ≤ ∑ L ∈ F, sz L := by
    rw [Nat.mul_comm, ← Finset.sum_const_nat (fun _ _ => rfl)]
    exact Finset.sum_le_sum hsz
  change C.card = ∑ L ∈ F, sz L at hC
  have hWle : W.card ≤ C.card := by omega
  refine ⟨?_, ?_⟩
  · intro L hL
    have hr : (F.erase L).card = 6 := by rw [Finset.card_erase_of_mem hL, hcard]
    have hh : 2 * (F.erase L).card ≤ ∑ M ∈ F.erase L, sz M := by
      rw [Nat.mul_comm, ← Finset.sum_const_nat (fun _ _ => rfl)]
      exact Finset.sum_le_sum (fun M hM => hsz M (Finset.mem_of_mem_erase hM))
    have hsumeq : (∑ M ∈ F.erase L, sz M) + sz L = ∑ M ∈ F, sz M := Finset.sum_erase_add _ _ hL
    have hcle := Finset.card_le_card hCW
    have hszEq : sz L = L.card - 1 := by simp [sz, hset, Finset.card_erase_of_mem (hp L hL)]
    have hhL := hLong L hL
    omega
  · intro x hx
    have hEq := Finset.eq_of_subset_of_card_le hCW hWle
    have hxW : x ∈ W := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
    obtain ⟨L, hL, hxL⟩ := Finset.mem_biUnion.mp (hEq.symm ▸ hxW : x ∈ C)
    exact ⟨L, hL, (Finset.mem_inter.mp hxL).1⟩

end LinearSpace

namespace Triangle

variable {S : LinearSpace} (tr : Triangle S)

/-- At most three exterior contacts at a nonexterior point. -/
public theorem outside_contact_card_le_three (F : Finset Line) (p : Point)
    (hF : F ⊆ S.lines) (hpF : ∀ L ∈ F, p ∈ L) (hp : p ∉ tr.outside)
    (he : ∀ L ∈ F, (L ∩ tr.outside).Nonempty) : F.card ≤ 3 := by
  simpa only [tr.card_outside] using S.through_point_card_le_contacts F p tr.outside hF hpF hp he

/-- At most two lines through an exterior point can contain another exterior. -/
public theorem multiOutside_at_row_le_two (F : Finset Line) (p : Point)
    (hF : F ⊆ S.lines) (hpF : ∀ L ∈ F, p ∈ L) (hp : p ∈ tr.outside)
    (he : ∀ L ∈ F, 2 ≤ (L ∩ tr.outside).card) : F.card ≤ 2 := by
  classical
  let W := tr.outside.erase p
  have hW : W.card = 2 := by rw [Finset.card_erase_of_mem hp, tr.card_outside]
  have hw : p ∉ W := by simp [W]
  have hTouch (L : Line) (hL : L ∈ F) : (L ∩ W).Nonempty := by
    have hq : p ∈ L ∩ tr.outside := Finset.mem_inter.mpr ⟨hpF L hL, hp⟩
    have hh : (L ∩ W) = (L ∩ tr.outside).erase p := by
      ext x
      simp [W, and_left_comm]
    rw [hh, ← Finset.card_pos, Finset.card_erase_of_mem hq]
    have := he L hL
    omega
  simpa only [hW] using S.through_point_card_le_contacts F p W hF hpF hw hTouch

/-- Every line containing at least two outside points owns a distinct pair
of the three outside points. -/
public theorem multiOutside_card_le_three (F : Finset Line) (hF : F ⊆ S.lines)
    (he : ∀ L ∈ F, 2 ≤ (L ∩ tr.outside).card) : F.card ≤ 3 := by
  classical
  have hx (L : F) : ∃ a ∈ L.val ∩ tr.outside, ∃ b ∈ L.val ∩ tr.outside, a ≠ b :=
    Finset.one_lt_card.mp (he L.val L.property)
  choose a ha b hb hab using hx
  let f : F → tr.outside.powersetCard 2 := fun L =>
    ⟨{a L, b L}, Finset.mem_powersetCard.mpr ⟨by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (Finset.mem_inter.mp (ha L)).2
        · obtain rfl := Finset.mem_singleton.mp hx
          exact (Finset.mem_inter.mp (hb L)).2,
      Finset.card_pair (hab L)⟩⟩
  have hinj : Function.Injective f := by
    intro L M h
    have hset : ({a L, b L} : Finset Point) = {a M, b M} := congrArg Subtype.val h
    have hsub : ({a L, b L} : Finset Point) ⊆ M.val := by
      rw [hset]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (Finset.mem_inter.mp (ha M)).1
      · obtain rfl := Finset.mem_singleton.mp hx
        exact (Finset.mem_inter.mp (hb M)).1
    exact Subtype.ext (S.pair_unique (hab L) (hF L.property) (hF M.property)
      (Finset.mem_inter.mp (ha L)).1 (Finset.mem_inter.mp (hb L)).1 (hsub (by simp)) (hsub (by simp)))
  have hc := Finset.card_le_card_of_injective hinj
  rw [Finset.card_powersetCard, tr.card_outside] at hc
  exact hc

end Triangle
end EFLF3
