module

public import EFLF3.ViaBPrivateGeometry
public import EFLF3.Incidence
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace EFLF3.Triangle

variable {S : LinearSpace} (tr : Triangle S)

def viaBAnchor (i : Fin 3) : Line := if i = 0 then tr.A else if i = 1 then tr.B else tr.C

def viaBJunction (i : Fin 3) : Point := if i = 0 then tr.bc else if i = 1 then tr.ca else tr.ab

theorem viaBAnchor_mem (i : Fin 3) : tr.viaBAnchor i ∈ S.lines := by
  fin_cases i
  exacts [tr.A_mem,tr.B_mem,tr.C_mem]

theorem viaBAnchor_card (i : Fin 3) : (tr.viaBAnchor i).card = 5 := by
  fin_cases i
  exacts [tr.A_card,tr.B_card,tr.C_card]

private theorem ab_mem : tr.ab ∈ tr.A ∧ tr.ab ∈ tr.B :=
  Finset.mem_inter.mp (tr.AB_inter.symm ▸ Finset.mem_singleton_self tr.ab)
private theorem bc_mem : tr.bc ∈ tr.B ∧ tr.bc ∈ tr.C :=
  Finset.mem_inter.mp (tr.BC_inter.symm ▸ Finset.mem_singleton_self tr.bc)
private theorem ca_mem : tr.ca ∈ tr.C ∧ tr.ca ∈ tr.A :=
  Finset.mem_inter.mp (tr.CA_inter.symm ▸ Finset.mem_singleton_self tr.ca)

private theorem ab_not_mem : tr.ab ∉ tr.C := by
  intro h
  have hm : tr.ab ∈ tr.B ∩ tr.C := Finset.mem_inter.mpr ⟨tr.ab_mem.2,h⟩
  exact tr.ab_ne_bc (Finset.mem_singleton.mp (tr.BC_inter ▸ hm))
private theorem bc_not_mem : tr.bc ∉ tr.A := by
  intro h
  have hm : tr.bc ∈ tr.A ∩ tr.B := Finset.mem_inter.mpr ⟨h,tr.bc_mem.1⟩
  exact tr.ab_ne_bc (Finset.mem_singleton.mp (tr.AB_inter ▸ hm)).symm
private theorem ca_not_mem : tr.ca ∉ tr.B := by
  intro h
  have hm : tr.ca ∈ tr.B ∩ tr.C := Finset.mem_inter.mpr ⟨h,tr.ca_mem.1⟩
  exact tr.bc_ne_ca (Finset.mem_singleton.mp (tr.BC_inter ▸ hm)).symm

theorem viaBJunction_mem_anchor_iff (i j : Fin 3) :
    tr.viaBJunction i ∈ tr.viaBAnchor j ↔ i ≠ j := by
  fin_cases i <;> fin_cases j
  · exact iff_of_false tr.bc_not_mem (by decide)
  · exact iff_of_true tr.bc_mem.1 (by decide)
  · exact iff_of_true tr.bc_mem.2 (by decide)
  · exact iff_of_true tr.ca_mem.2 (by decide)
  · exact iff_of_false tr.ca_not_mem (by decide)
  · exact iff_of_true tr.ca_mem.1 (by decide)
  · exact iff_of_true tr.ab_mem.1 (by decide)
  · exact iff_of_true tr.ab_mem.2 (by decide)
  · exact iff_of_false tr.ab_not_mem (by decide)

theorem viaBPrivate_mem_anchor_iff (i j x : Fin 3) :
    tr.privatePoint i x ∈ tr.viaBAnchor j ↔ i = j := by
  have hp := tr.privatePoint_mem i x
  fin_cases i <;> fin_cases j
  all_goals simp only [Fin.reduceFinMk] at *
  · exact iff_of_true (Finset.mem_sdiff.mp hp).1 trivial
  · exact iff_of_false (fun hm => (Finset.mem_sdiff.mp hp).2 (Finset.mem_union_left _ hm)) (by decide)
  · exact iff_of_false (fun hm => (Finset.mem_sdiff.mp hp).2 (Finset.mem_union_right _ hm)) (by decide)
  · exact iff_of_false (fun hm => (Finset.mem_sdiff.mp hp).2 (Finset.mem_union_right _ hm)) (by decide)
  · exact iff_of_true (Finset.mem_sdiff.mp hp).1 trivial
  · exact iff_of_false (fun hm => (Finset.mem_sdiff.mp hp).2 (Finset.mem_union_left _ hm)) (by decide)
  · exact iff_of_false (fun hm => (Finset.mem_sdiff.mp hp).2 (Finset.mem_union_left _ hm)) (by decide)
  · exact iff_of_false (fun hm => (Finset.mem_sdiff.mp hp).2 (Finset.mem_union_right _ hm)) (by decide)
  · exact iff_of_true (Finset.mem_sdiff.mp hp).1 trivial

theorem viaBAnchor_injective : Function.Injective tr.viaBAnchor := by
  intro i j h
  by_contra hij
  have hm : tr.viaBJunction i ∈ tr.viaBAnchor j := (tr.viaBJunction_mem_anchor_iff i j).mpr hij
  exact (tr.viaBJunction_mem_anchor_iff i i).mp (h.symm ▸ hm) rfl

theorem viaBJunction_injective : Function.Injective tr.viaBJunction := by
  intro i j h
  by_contra hij
  have hm := (tr.viaBJunction_mem_anchor_iff i j).mpr hij
  exact (tr.viaBJunction_mem_anchor_iff j j).mp (h ▸ hm) rfl

theorem viaBPrivate_ne_junction (i j x : Fin 3) : tr.privatePoint i x ≠ tr.viaBJunction j := by
  intro h
  obtain ⟨k,hki,hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by clear * - i j; revert i j; decide
  have hm := (tr.viaBJunction_mem_anchor_iff j k).mpr hkj.symm
  exact hki.symm ((tr.viaBPrivate_mem_anchor_iff i k x).mp (h.symm ▸ hm))

private theorem mem_privatePart_of_anchor (i : Fin 3) {p : Point}
    (hi : p ∈ tr.viaBAnchor i) (hn : ∀ j : Fin 3, j ≠ i → p ∉ tr.viaBAnchor j) :
    p ∈ tr.privatePart i := by
  fin_cases i
  · exact Finset.mem_sdiff.mpr ⟨hi, fun h => (Finset.mem_union.mp h).elim (hn 1 (by decide)) (hn 2 (by decide))⟩
  · exact Finset.mem_sdiff.mpr ⟨hi, fun h => (Finset.mem_union.mp h).elim (hn 2 (by decide)) (hn 0 (by decide))⟩
  · exact Finset.mem_sdiff.mpr ⟨hi, fun h => (Finset.mem_union.mp h).elim (hn 0 (by decide)) (hn 1 (by decide))⟩

private theorem common_anchor_is_junction (i j : Fin 3) (hij : i ≠ j) {p : Point}
    (hi : p ∈ tr.viaBAnchor i) (hj : p ∈ tr.viaBAnchor j) : ∃ k, tr.viaBJunction k = p := by
  have hab (ha : p ∈ tr.A) (hb : p ∈ tr.B) : ∃ k, tr.viaBJunction k = p :=
    ⟨2,(Finset.mem_singleton.mp (tr.AB_inter ▸ Finset.mem_inter.mpr ⟨ha,hb⟩)).symm⟩
  have hbc (hb : p ∈ tr.B) (hc : p ∈ tr.C) : ∃ k, tr.viaBJunction k = p :=
    ⟨0,(Finset.mem_singleton.mp (tr.BC_inter ▸ Finset.mem_inter.mpr ⟨hb,hc⟩)).symm⟩
  have hca (hc : p ∈ tr.C) (ha : p ∈ tr.A) : ∃ k, tr.viaBJunction k = p :=
    ⟨1,(Finset.mem_singleton.mp (tr.CA_inter ▸ Finset.mem_inter.mpr ⟨hc,ha⟩)).symm⟩
  fin_cases i <;> fin_cases j
  exacts [False.elim (hij rfl),hab hi hj,hca hj hi,hab hj hi,False.elim (hij rfl),
    hbc hi hj,hca hi hj,hbc hj hi,False.elim (hij rfl)]

/-- Every interior point is either private in one of the anchors, or one of the
three pairwise intersections. -/
theorem viaB_interior_point_cases {p : Point} (hp : p ∉ tr.outside) :
    (∃ i x, tr.privatePoint i x = p) ∨ (∃ i, tr.viaBJunction i = p) := by
  classical
  have hUnion : p ∈ tr.A ∪ tr.B ∪ tr.C := by
    by_contra hn
    exact hp (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p,hn⟩)
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, p ∈ tr.viaBAnchor i := by
    rcases Finset.mem_union.mp hUnion with h | hc
    · rcases Finset.mem_union.mp h with ha | hb
      · exact ⟨0,ha⟩
      · exact ⟨1,hb⟩
    · exact ⟨2,hc⟩
  by_cases h : ∃ j : Fin 3, j ≠ i ∧ p ∈ tr.viaBAnchor j
  · obtain ⟨j,hji,hj⟩ := h
    exact Or.inr (tr.common_anchor_is_junction i j hji.symm hi hj)
  · have hn (j : Fin 3) (hji : j ≠ i) : p ∉ tr.viaBAnchor j := fun hj => h ⟨j,hji,hj⟩
    have hpriv := tr.mem_privatePart_of_anchor i hi hn
    let a : tr.privatePart i := ⟨p,hpriv⟩
    exact Or.inl ⟨i,(tr.privateLabel i).symm a, congrArg Subtype.val ((tr.privateLabel i).apply_symm_apply a)⟩

theorem viaBJunction_not_outside (i : Fin 3) : tr.viaBJunction i ∉ tr.outside := by
  fin_cases i
  · exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ tr.bc_mem.2)
  · exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ tr.ca_mem.1)
  · exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_left _ tr.ab_mem.1))

theorem viaBPrivate_not_outside (i x : Fin 3) : tr.privatePoint i x ∉ tr.outside := by
  have hm := (tr.viaBPrivate_mem_anchor_iff i i x).mpr rfl
  fin_cases i
  · exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
  · exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
  · exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hm)

/-- The only interior pairs other than anchor-contained pairs are a pair of
private points in distinct parts or a private point paired with the opposite junction. -/
theorem viaB_internal_pair_cases (L : Line) (hL : L ∈ S.lines) (hc : L.card = 2)
    (hn : ∀ i : Fin 3, L ≠ tr.viaBAnchor i) (hi : ∀ v ∈ L, v ∉ tr.outside) :
    (∃ (i j x y : Fin 3), i < j ∧ L = {tr.privatePoint i x,tr.privatePoint j y}) ∨
    (∃ (i x : Fin 3), L = {tr.privatePoint i x,tr.viaBJunction i}) := by
  obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp hc
  have hp (i : Fin 3) (ha : u ∈ tr.viaBAnchor i) (hb : v ∈ tr.viaBAnchor i) : False :=
    hn i (S.pair_unique huv hL (tr.viaBAnchor_mem i) (by simp) (by simp) ha hb)
  rcases tr.viaB_interior_point_cases (hi u (by simp)) with ⟨i,x,rfl⟩ | ⟨i,rfl⟩ <;>
    rcases tr.viaB_interior_point_cases (hi v (by simp)) with ⟨j,y,rfl⟩ | ⟨j,rfl⟩
  · have hne : i ≠ j := by
      intro h
      subst j
      exact hp i ((tr.viaBPrivate_mem_anchor_iff i i x).mpr rfl)
        ((tr.viaBPrivate_mem_anchor_iff i i y).mpr rfl)
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨i,j,x,y,h,rfl⟩
    · exact Or.inl ⟨j,i,y,x,h,Finset.pair_comm _ _⟩
  · have h : i = j := Classical.byContradiction fun hn => hp i
      ((tr.viaBPrivate_mem_anchor_iff i i x).mpr rfl) ((tr.viaBJunction_mem_anchor_iff j i).mpr (Ne.symm hn))
    subst j
    exact Or.inr ⟨i,x,rfl⟩
  · have h : i = j := Classical.byContradiction fun hn => hp j
      ((tr.viaBJunction_mem_anchor_iff i j).mpr hn) ((tr.viaBPrivate_mem_anchor_iff j j y).mpr rfl)
    subst j
    exact Or.inr ⟨i,y,Finset.pair_comm _ _⟩
  · obtain ⟨k,hki,hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by clear * - i j; revert i j; decide
    exact False.elim (hp k ((tr.viaBJunction_mem_anchor_iff i k).mpr hki.symm)
      ((tr.viaBJunction_mem_anchor_iff j k).mpr hkj.symm))

end EFLF3.Triangle
