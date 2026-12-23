module

public import EFLF3.DenseNine
import Mathlib.Tactic

namespace EFLF3.Triangle

variable {S : LinearSpace} (tr : Triangle S)

/-- Arbitrary labels for the three exterior points. -/
@[expose] public noncomputable def exteriorLabel : Fin 3 ≃ tr.outside :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, tr.card_outside])).symm

@[expose] public noncomputable def exteriorPoint (i : Fin 3) : Point :=
  (tr.exteriorLabel i).val

public theorem exteriorPoint_mem (i : Fin 3) : tr.exteriorPoint i ∈ tr.outside :=
  (tr.exteriorLabel i).property

public theorem exteriorPoint_injective : Function.Injective tr.exteriorPoint :=
  fun _ _ h => tr.exteriorLabel.injective (Subtype.ext h)

/-- The (possibly long) line joining an interior point and an exterior row. -/
@[expose] public noncomputable def rowLine (x : Point) (i : Fin 3) : Line :=
  if h : x ≠ tr.exteriorPoint i then (S.pair_exists h).choose else ∅

public theorem rowLine_spec {x : Point} (hx : x ∉ tr.outside) (i : Fin 3) :
    tr.rowLine x i ∈ S.lines ∧ x ∈ tr.rowLine x i ∧ tr.exteriorPoint i ∈ tr.rowLine x i := by
  unfold rowLine
  split
  · rename_i h
    exact (S.pair_exists h).choose_spec
  · rename_i h
    exact False.elim (h (fun he => hx (he.symm ▸ tr.exteriorPoint_mem i)))

/-- Eligibility for a reserve: the three exterior contacts use three lines,
so each such line itself contains exactly one exterior point. -/
@[expose] public def allRowsSeparate (x : Point) : Prop := Function.Injective (tr.rowLine x)

public theorem rowLine_exterior_unique {x : Point} (hx : x ∉ tr.outside) (hs : tr.allRowsSeparate x)
    (i : Fin 3) {p : Point} (hp : p ∈ tr.rowLine x i) (he : p ∈ tr.outside) : p = tr.exteriorPoint i := by
  obtain ⟨j,hj⟩ := tr.exteriorLabel.surjective ⟨p,he⟩
  have hJ : tr.exteriorPoint j = p := congrArg Subtype.val hj
  have hiSpec := tr.rowLine_spec hx i
  have hjSpec := tr.rowLine_spec hx j
  have hxp : x ≠ p := fun heq => hx (heq.symm ▸ he)
  have hEq := S.pair_unique hxp hiSpec.1 hjSpec.1 hiSpec.2.1 hp hjSpec.2.1 (hJ ▸ hjSpec.2.2)
  have hij := hs hEq
  exact hJ.symm.trans (congrArg tr.exteriorPoint hij.symm)

private theorem privatePoint_not_outside (i x : Fin 3) : tr.privatePoint i x ∉ tr.outside :=
  Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i)
    (tr.privatePart_subset_anchorAt i (tr.privatePoint_mem i x))

/-- Every exterior line through an interior point is its contact line in one
of the three exterior rows. This is useful even when the rows coincide. -/
public theorem rowLine_cover {x : Point} (hx : x ∉ tr.outside) {L : Line} (hL : L ∈ S.lines)
    (hxL : x ∈ L) (he : (L ∩ tr.outside).Nonempty) : ∃ i, tr.rowLine x i = L := by
  obtain ⟨p, hp⟩ := he
  obtain ⟨hpL,hpE⟩ := Finset.mem_inter.mp hp
  obtain ⟨i,hi⟩ := tr.exteriorLabel.surjective ⟨p,hpE⟩
  have hie : tr.exteriorPoint i = p := congrArg Subtype.val hi
  have hs := tr.rowLine_spec hx i
  have hn : x ≠ p := fun he => hx (he.symm ▸ hpE)
  exact ⟨i,S.pair_unique hn hs.1 hL hs.2.1 (hie ▸ hs.2.2) hxL hpL⟩

public theorem exterior_through_not_separate_le_two {x : Point} (hx : x ∉ tr.outside)
    (hns : ¬ tr.allRowsSeparate x) (F : Finset Line) (hF : F ⊆ S.lines)
    (hL : ∀ L ∈ F, x ∈ L) (he : ∀ L ∈ F, (L ∩ tr.outside).Nonempty) : F.card ≤ 2 := by
  classical
  have hsub : F ⊆ Finset.univ.image (tr.rowLine x) := by
    intro L h
    obtain ⟨i,hi⟩ := tr.rowLine_cover hx (hF h) (hL L h) (he L h)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _,hi⟩
  have hlt : (Finset.univ.image (tr.rowLine x)).card < (Finset.univ : Finset (Fin 3)).card := by
    apply lt_of_le_of_ne Finset.card_image_le
    intro he
    apply hns
    have hin := Finset.card_image_iff.mp he
    intro a b hab
    exact hin (Finset.mem_univ a) (Finset.mem_univ b) hab
  have hl := Finset.card_le_card hsub
  simp only [Finset.card_univ, Fintype.card_fin] at hlt
  omega

/-- Saturated private points do not share an exterior line, even if the two
points belong to the same quintet. -/
public theorem nine_exterior_line_unique_private (hT : tr.T = 9) {L : Line} (hL : L ∈ S.lines)
    {p : Point} (hpL : p ∈ L) (hp : p ∈ tr.outside) (i j : Fin 3) {x y : Point}
    (hx : x ∈ tr.privatePart i) (hy : y ∈ tr.privatePart j) (hxL : x ∈ L) (hyL : y ∈ L) : x = y := by
  by_contra hxy
  by_cases hij : i = j
  · subst j
    have ht := S.pair_unique hxy hL (tr.anchorAt_mem i) hxL hyL
      (tr.privatePart_subset_anchorAt i hx) (tr.privatePart_subset_anchorAt i hy)
    exact Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i) (ht ▸ hpL) hp
  · obtain ⟨M,hM,hxM,hyM⟩ := tr.nine_cross_covered hT i j hij x hx y hy
    have ht := S.pair_unique hxy hL (tr.mem_privateTriples.mp hM).1 hxL hyL hxM hyM
    obtain ⟨a,ha⟩ := tr.exists_coreLine M hM
    obtain ⟨k,hk⟩ := tr.mem_coreLine.mp ((ht.trans ha.symm) ▸ hpL : p ∈ tr.coreLine a)
    exact tr.privatePoint_not_outside k _ (hk.symm ▸ hp)

private theorem secant_in_one_of_two_anchors {s : Point} (hs : s ∈ tr.secants)
    {i j : Fin 3} (hij : i ≠ j) : s ∈ tr.anchorAt i ∨ s ∈ tr.anchorAt j := by
  have hab : s = tr.ab → s ∈ tr.A ∧ s ∈ tr.B := by
    rintro rfl
    apply Finset.mem_inter.mp
    rw [tr.AB_inter]; simp
  have hbc : s = tr.bc → s ∈ tr.B ∧ s ∈ tr.C := by
    rintro rfl
    apply Finset.mem_inter.mp
    rw [tr.BC_inter]; simp
  have hca : s = tr.ca → s ∈ tr.C ∧ s ∈ tr.A := by
    rintro rfl
    apply Finset.mem_inter.mp
    rw [tr.CA_inter]; simp
  simp only [secants, Finset.mem_insert, Finset.mem_singleton] at hs
  fin_cases i <;> fin_cases j <;> simp only [anchorAt] at * <;>
    first | exact (hij rfl).elim | (rcases hs with h|h|h <;> first
      | exact Or.inl (hab h).1 | exact Or.inl (hab h).2 | exact Or.inl (hbc h).1
      | exact Or.inl (hbc h).2 | exact Or.inl (hca h).1 | exact Or.inl (hca h).2
      | exact Or.inr (hab h).1 | exact Or.inr (hab h).2 | exact Or.inr (hbc h).1
      | exact Or.inr (hbc h).2 | exact Or.inr (hca h).1 | exact Or.inr (hca h).2)

private theorem anchor_overlap_impossible {L : Line} (hL : L ∈ S.lines) {p : Point}
    (hpL : p ∈ L) (hp : p ∈ tr.outside) (i : Fin 3) {x y : Point}
    (hx : x ∈ tr.anchorAt i) (hy : y ∈ tr.anchorAt i) (hxL : x ∈ L) (hyL : y ∈ L)
    (hxy : x ≠ y) : False := by
  have he := S.pair_unique hxy hL (tr.anchorAt_mem i) hxL hyL hx hy
  exact Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i) (he ▸ hpL) hp

private theorem privatePoint_not_secant (i : Fin 3) (x : Fin 3) : tr.privatePoint i x ∉ tr.secants := by
  intro hs
  let p := tr.privatePoint i x
  have hp : p ∈ tr.privatePart i := tr.privatePoint_mem i x
  change p ∈ tr.secants at hs
  have hab : p = tr.ab → p ∈ tr.A ∧ p ∈ tr.B := by
    intro h
    rw [h]
    apply Finset.mem_inter.mp
    rw [tr.AB_inter]; simp
  have hbc : p = tr.bc → p ∈ tr.B ∧ p ∈ tr.C := by
    intro h
    rw [h]
    apply Finset.mem_inter.mp
    rw [tr.BC_inter]; simp
  have hca : p = tr.ca → p ∈ tr.C ∧ p ∈ tr.A := by
    intro h
    rw [h]
    apply Finset.mem_inter.mp
    rw [tr.CA_inter]; simp
  simp only [secants, Finset.mem_insert, Finset.mem_singleton] at hs
  fin_cases i
  · have hn := (Finset.mem_sdiff.mp hp).2
    exact hn (Finset.mem_union.mpr (hs.elim (fun h => Or.inl (hab h).2)
      (fun h => h.elim (fun h => Or.inl (hbc h).1) (fun h => Or.inr (hca h).1))))
  · have hn := (Finset.mem_sdiff.mp hp).2
    exact hn (Finset.mem_union.mpr (hs.elim (fun h => Or.inr (hab h).1)
      (fun h => h.elim (fun h => Or.inl (hbc h).2) (fun h => Or.inl (hca h).1))))
  · have hn := (Finset.mem_sdiff.mp hp).2
    exact hn (Finset.mem_union.mpr (hs.elim (fun h => Or.inl (hab h).1)
      (fun h => h.elim (fun h => Or.inr (hbc h).1) (fun h => Or.inl (hca h).2))))

/-- In the full core, assigning two private points from different parts to
separate rows gives disjoint exterior lines, provided each point has three
separate contacts. -/
public theorem nine_distinct_rows_reserve_disjoint (hT : tr.T = 9)
    (i j u v a b : Fin 3) (hij : i ≠ j) (hab : a ≠ b)
    (hu : tr.allRowsSeparate (tr.privatePoint i u)) (hv : tr.allRowsSeparate (tr.privatePoint j v)) :
    Disjoint (tr.rowLine (tr.privatePoint i u) a) (tr.rowLine (tr.privatePoint j v) b) := by
  rw [Finset.disjoint_left]
  intro s hs1 hs2
  let x := tr.privatePoint i u
  let y := tr.privatePoint j v
  have hx := tr.privatePoint_not_outside i u
  have hy := tr.privatePoint_not_outside j v
  by_cases hs : s ∈ tr.outside
  · exact hab (tr.exteriorPoint_injective ((tr.rowLine_exterior_unique hx hu a hs1 hs).symm.trans
      (tr.rowLine_exterior_unique hy hv b hs2 hs)))
  have hX := tr.rowLine_spec hx a
  have hY := tr.rowLine_spec hy b
  by_cases hsc : s ∈ tr.secants
  · rcases tr.secant_in_one_of_two_anchors hsc hij with hsA | hsB
    · exact tr.anchor_overlap_impossible hX.1 hX.2.2 (tr.exteriorPoint_mem a) i
        (tr.privatePart_subset_anchorAt i (tr.privatePoint_mem i u)) hsA hX.2.1 hs1
        (fun h => tr.privatePoint_not_secant i u (h.symm ▸ hsc))
    · exact tr.anchor_overlap_impossible hY.1 hY.2.2 (tr.exteriorPoint_mem b) j
        (tr.privatePart_subset_anchorAt j (tr.privatePoint_mem j v)) hsB hY.2.1 hs2
        (fun h => tr.privatePoint_not_secant j v (h.symm ▸ hsc))
  · obtain ⟨k,hk⟩ := tr.exists_privatePart_of_not_outside_of_not_secant hs hsc
    have hxEq := tr.nine_exterior_line_unique_private hT hX.1 hX.2.2 (tr.exteriorPoint_mem a) i k
      (tr.privatePoint_mem i u) hk hX.2.1 hs1
    have hyEq := tr.nine_exterior_line_unique_private hT hY.1 hY.2.2 (tr.exteriorPoint_mem b) j k
      (tr.privatePoint_mem j v) hk hY.2.1 hs2
    exact hij ((tr.privatePoint_eq_iff i j u v).mp (hxEq.trans hyEq.symm)).1

/-- Label of the selected point for a reserve, in the actual private part. -/
@[expose] public def reserveLabel (p : CoreAction) (r i : Fin 3) : Fin 3 :=
  coord (actCore p (reserveTransversal r)) i

public theorem reserveLabel_injective (p : CoreAction) (i : Fin 3) :
    Function.Injective (fun r => reserveLabel p r i) := by
  intro a b h
  fin_cases i
  · exact (reserveTransversal_part_bijective (perm3 p.1 0)).1 (perm3_injective p.2.1 h)
  · exact (reserveTransversal_part_bijective (perm3 p.1 1)).1 (perm3_injective p.2.2.1 h)
  · exact (reserveTransversal_part_bijective (perm3 p.1 2)).1 (perm3_injective p.2.2.2 h)

/-- Three reserves for the order-nine core: reserve `r` uses the row `i`
contact at its selected point in part `i`, whenever that point is eligible. -/
@[expose] public noncomputable def nineReserveLine (p : CoreAction) (r i : Fin 3) : Line :=
  tr.rowLine (tr.privatePoint i (reserveLabel p r i)) i

public theorem nineReserve_disjoint_same_colour (hT : tr.T = 9) (p : CoreAction)
    (r i j : Fin 3) (hij : i ≠ j)
    (hi : tr.allRowsSeparate (tr.privatePoint i (reserveLabel p r i)))
    (hj : tr.allRowsSeparate (tr.privatePoint j (reserveLabel p r j))) :
    Disjoint (tr.nineReserveLine p r i) (tr.nineReserveLine p r j) :=
  tr.nine_distinct_rows_reserve_disjoint hT i j _ _ i j hij hij hi hj

public theorem nineReserve_injective (hT : tr.T = 9) (p : CoreAction) :
    Function.Injective (fun x : Fin 3 × Fin 3 => tr.nineReserveLine p x.1 x.2) := by
  rintro ⟨r,i⟩ ⟨s,j⟩ h
  have hi := tr.rowLine_spec (tr.privatePoint_not_outside i (reserveLabel p r i)) i
  have hj := tr.rowLine_spec (tr.privatePoint_not_outside j (reserveLabel p s j)) j
  change tr.nineReserveLine p r i = tr.nineReserveLine p s j at h
  have hh : tr.privatePoint j (reserveLabel p s j) ∈ tr.nineReserveLine p r i := h.symm ▸ hj.2.1
  have he := tr.nine_exterior_line_unique_private hT hi.1 hi.2.2 (tr.exteriorPoint_mem i) i j
    (tr.privatePoint_mem i _) (tr.privatePoint_mem j _) hi.2.1 hh
  obtain ⟨rfl,he⟩ := (tr.privatePoint_eq_iff i j ..).mp he
  exact Prod.ext (reserveLabel_injective p i he) rfl

end EFLF3.Triangle
