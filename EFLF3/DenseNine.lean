module

public import EFLF3.DenseExteriorGreedy
import Mathlib.Tactic

namespace EFLF3.Triangle

open scoped BigOperators

variable {S : LinearSpace} (tr : Triangle S)

@[expose] public def anchorAt (i : Fin 3) : Line :=
  if i = 0 then tr.A else if i = 1 then tr.B else tr.C

@[expose] public def secants : Finset Point := {tr.ab, tr.bc, tr.ca}

public theorem card_secants : tr.secants.card = 3 := by
  simp [secants, tr.ab_ne_bc, tr.bc_ne_ca, tr.ca_ne_ab.symm]

public theorem anchorAt_mem (i : Fin 3) : tr.anchorAt i ∈ S.lines := by
  fin_cases i
  exacts [tr.A_mem, tr.B_mem, tr.C_mem]

public theorem anchorAt_disjoint_outside (i : Fin 3) : Disjoint (tr.anchorAt i) tr.outside := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have hh := (Finset.mem_sdiff.mp hy).2
  apply hh
  fin_cases i
  exacts [Finset.mem_union_left _ (Finset.mem_union_left _ hx),
    Finset.mem_union_left _ (Finset.mem_union_right _ hx), Finset.mem_union_right _ hx]

public theorem privatePart_subset_anchorAt (i : Fin 3) : tr.privatePart i ⊆ tr.anchorAt i := by
  intro x hx
  fin_cases i <;> exact (Finset.mem_sdiff.mp hx).1

private theorem ab_mem : tr.ab ∈ tr.A ∧ tr.ab ∈ tr.B := by
  apply Finset.mem_inter.mp
  rw [tr.AB_inter]
  simp
private theorem bc_mem : tr.bc ∈ tr.B ∧ tr.bc ∈ tr.C := by
  apply Finset.mem_inter.mp
  rw [tr.BC_inter]
  simp
private theorem ca_mem : tr.ca ∈ tr.C ∧ tr.ca ∈ tr.A := by
  apply Finset.mem_inter.mp
  rw [tr.CA_inter]
  simp

public theorem not_outside_of_mem_secants {x : Point} (hx : x ∈ tr.secants) : x ∉ tr.outside := by
  simp only [secants, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside 0) tr.ab_mem.1
  · exact Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside 1) tr.bc_mem.1
  · exact Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside 2) tr.ca_mem.1

private theorem mem_anchors_of_not_outside {x : Point} (hx : x ∉ tr.outside) :
    x ∈ tr.A ∨ x ∈ tr.B ∨ x ∈ tr.C := by
  by_contra! hn
  exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hh =>
    (Finset.mem_union.mp hh).elim (fun h => (Finset.mem_union.mp h).elim hn.1 hn.2.1) hn.2.2⟩)

/-- An interior point that is not a secant is private to a quintet. -/
public theorem exists_privatePart_of_not_outside_of_not_secant {x : Point} (hx : x ∉ tr.outside)
    (hs : x ∉ tr.secants) : ∃ i : Fin 3, x ∈ tr.privatePart i := by
  have hab (ha : x ∈ tr.A) (hb : x ∈ tr.B) : False := by
    have hm : x ∈ tr.A ∩ tr.B := Finset.mem_inter.mpr ⟨ha,hb⟩
    rw [tr.AB_inter] at hm
    exact hs (by simpa [secants] using Or.inl (Finset.mem_singleton.mp hm) : x ∈ tr.secants)
  have hbc (hb : x ∈ tr.B) (hc : x ∈ tr.C) : False := by
    have hm : x ∈ tr.B ∩ tr.C := Finset.mem_inter.mpr ⟨hb,hc⟩
    rw [tr.BC_inter] at hm
    have he := Finset.mem_singleton.mp hm
    exact hs (by simp [secants, he])
  have hca (hc : x ∈ tr.C) (ha : x ∈ tr.A) : False := by
    have hm : x ∈ tr.C ∩ tr.A := Finset.mem_inter.mpr ⟨hc,ha⟩
    rw [tr.CA_inter] at hm
    have he := Finset.mem_singleton.mp hm
    exact hs (by simp [secants, he])
  rcases tr.mem_anchors_of_not_outside hx with ha | hb | hc
  · refine ⟨0, Finset.mem_sdiff.mpr ⟨ha,?_⟩⟩
    exact fun hm => (Finset.mem_union.mp hm).elim (hab ha) (fun hc => hca hc ha)
  · refine ⟨1, Finset.mem_sdiff.mpr ⟨hb,?_⟩⟩
    exact fun hm => (Finset.mem_union.mp hm).elim (hbc hb) (fun ha => hab ha hb)
  · refine ⟨2, Finset.mem_sdiff.mpr ⟨hc,?_⟩⟩
    exact fun hm => (Finset.mem_union.mp hm).elim (hca hc) (fun hb => hbc hb hc)

private theorem privatePoint_surj (i : Fin 3) (x : Point) (hx : x ∈ tr.privatePart i) :
    ∃ t, tr.privatePoint i t = x := by
  obtain ⟨t, ht⟩ := (tr.privateLabel i).surjective ⟨x,hx⟩
  exact ⟨t, congrArg Subtype.val ht⟩

/-- With nine private triples every cross-private pair is used. This follows
from injectivity into the 3×3 grid, without classifying the whole core. -/
public theorem nine_cross_covered (hT : tr.T = 9) (i j : Fin 3) (hij : i ≠ j)
    (x : Point) (hx : x ∈ tr.privatePart i) (y : Point) (hy : y ∈ tr.privatePart j) :
    ∃ L ∈ tr.privateTriples, x ∈ L ∧ y ∈ L := by
  let f : tr.privateCore → Fin 3 × Fin 3 := fun a => (coord a.val i, coord a.val j)
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply tr.coreLine_injective
    have hi := congrArg Prod.fst he
    have hj := congrArg Prod.snd he
    change coord a.val i = coord b.val i at hi
    change coord a.val j = coord b.val j at hj
    have hn : tr.privatePoint i (coord a.val i) ≠ tr.privatePoint j (coord a.val j) :=
      fun he => hij ((tr.privatePoint_eq_iff i j ..).mp he).1
    have hA := (tr.mem_privateTriples.mp (tr.mem_privateCore.mp a.property)).1
    have hB := (tr.mem_privateTriples.mp (tr.mem_privateCore.mp b.property)).1
    exact S.pair_unique hn hA hB (tr.point_mem_coreLine a.val i) (tr.point_mem_coreLine a.val j)
      (hi.symm ▸ tr.point_mem_coreLine b.val i) (hj.symm ▸ tr.point_mem_coreLine b.val j)
  have hc : Fintype.card tr.privateCore = Fintype.card (Fin 3 × Fin 3) := by
    rw [Fintype.card_coe, tr.card_privateCore, hT, Fintype.card_prod, Fintype.card_fin]
  have hsurj := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩).2
  obtain ⟨u, hu⟩ := tr.privatePoint_surj i x hx
  obtain ⟨v, hv⟩ := tr.privatePoint_surj j y hy
  obtain ⟨a, he⟩ := hsurj (u,v)
  have hi : coord a.val i = u := congrArg Prod.fst he
  have hj : coord a.val j = v := congrArg Prod.snd he
  refine ⟨tr.coreLine a.val, tr.mem_privateCore.mp a.property, ?_, ?_⟩
  · rw [← hu, ← hi]; exact tr.point_mem_coreLine _ _
  · rw [← hv, ← hj]; exact tr.point_mem_coreLine _ _

private theorem line_contains_exterior_ne_anchor {L : Line} {p : Point} (hL : p ∈ L)
    (hp : p ∈ tr.outside) (i : Fin 3) : L ≠ tr.anchorAt i :=
  fun h => Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i) (h ▸ hL) hp

private theorem outside_line_three_if_secant_gen {L U V W : Line} {p s : Point}
    (hL : L ∈ S.lines) (hU : U ∈ S.lines) (hV : V ∈ S.lines) (hW : W ∈ S.lines)
    (hnU : L ≠ U) (hnV : L ≠ V) (hnW : L ≠ W) (hsU : s ∈ U) (hsV : s ∈ V)
    (hp : p ∈ L) (hs : s ∈ L) (hsn : s ≠ p)
    (hcover : ∀ x ∈ L, x ≠ p → x ∈ U ∨ x ∈ V ∨ x ∈ W) : L.card ≤ 3 := by
  have hsub : (L.erase p).erase s ⊆ L ∩ W := by
    intro x hx
    obtain ⟨hxs,hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxp,hxL⟩ := Finset.mem_erase.mp hx
    refine Finset.mem_inter.mpr ⟨hxL,?_⟩
    rcases hcover x hxL hxp with hu | hv | hw
    · exact (hnU (S.pair_unique hxs hL hU hxL hs hu hsU)).elim
    · exact (hnV (S.pair_unique hxs hL hV hxL hs hv hsV)).elim
    · exact hw
  have hc := (Finset.card_le_card hsub).trans (S.inter_card_le_one hL hW hnW)
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hsn,hs⟩), Finset.card_erase_of_mem hp] at hc
  omega

/-- A one-exterior line through a secant has at most three points. -/
public theorem oneExterior_card_le_three_of_secant {L : Line} {p s : Point}
    (hL : L ∈ S.lines) (hpL : p ∈ L) (hp : p ∈ tr.outside)
    (hUnique : ∀ x ∈ L, x ≠ p → x ∉ tr.outside) (hsL : s ∈ L) (hs : s ∈ tr.secants) :
    L.card ≤ 3 := by
  have hsp : s ≠ p := fun h => tr.not_outside_of_mem_secants hs (h.symm ▸ hp)
  have he (i : Fin 3) := tr.line_contains_exterior_ne_anchor hpL hp i
  have hcover (x) (hx : x ∈ L) (hn : x ≠ p) := tr.mem_anchors_of_not_outside (hUnique x hx hn)
  simp only [secants, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact outside_line_three_if_secant_gen hL tr.A_mem tr.B_mem tr.C_mem (he 0) (he 1) (he 2)
      tr.ab_mem.1 tr.ab_mem.2 hpL hsL hsp hcover
  · exact outside_line_three_if_secant_gen hL tr.B_mem tr.C_mem tr.A_mem (he 1) (he 2) (he 0)
      tr.bc_mem.1 tr.bc_mem.2 hpL hsL hsp (fun x hx hn => by simpa [or_comm, or_left_comm, or_assoc] using hcover x hx hn)
  · exact outside_line_three_if_secant_gen hL tr.C_mem tr.A_mem tr.B_mem (he 2) (he 0) (he 1)
      tr.ca_mem.1 tr.ca_mem.2 hpL hsL hsp (fun x hx hn => by simpa [or_comm, or_left_comm, or_assoc] using hcover x hx hn)

private theorem privateLine_not_exterior {L : Line} (hL : L ∈ tr.privateTriples) :
    ¬ (L ∩ tr.outside).Nonempty := by
  obtain ⟨a, rfl⟩ := tr.exists_coreLine L hL
  rintro ⟨p, hp⟩
  obtain ⟨i, rfl⟩ := tr.mem_coreLine.mp (Finset.mem_inter.mp hp).1
  exact Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i)
    (tr.privatePart_subset_anchorAt i (tr.privatePoint_mem i _)) (Finset.mem_inter.mp hp).2

/-- If all nine private triples occur, any long line with precisely one
outside point contains a secant: otherwise it would reuse a private pair. -/
public theorem nine_oneExterior_has_secant (hT : tr.T = 9) {L : Line} {p : Point}
    (hL : L ∈ S.lines) (hc : 3 ≤ L.card) (hpL : p ∈ L) (hp : p ∈ tr.outside)
    (hUnique : ∀ x ∈ L, x ≠ p → x ∉ tr.outside) : (L ∩ tr.secants).Nonempty := by
  by_contra hns
  have hc' : 1 < (L.erase p).card := by rw [Finset.card_erase_of_mem hpL]; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hc'
  obtain ⟨hxp,hxL⟩ := Finset.mem_erase.mp hx
  obtain ⟨hyp,hyL⟩ := Finset.mem_erase.mp hy
  have hpriv (x) (hxL : x ∈ L) (hxp : x ≠ p) :=
    tr.exists_privatePart_of_not_outside_of_not_secant (hUnique x hxL hxp)
      (fun hs => hns ⟨x, Finset.mem_inter.mpr ⟨hxL,hs⟩⟩)
  obtain ⟨i,hi⟩ := hpriv x hxL hxp
  obtain ⟨j,hj⟩ := hpriv y hyL hyp
  have hin : i ≠ j := by
    rintro rfl
    exact tr.line_contains_exterior_ne_anchor hpL hp i (S.pair_unique hxy hL (tr.anchorAt_mem i)
      hxL hyL (tr.privatePart_subset_anchorAt i hi) (tr.privatePart_subset_anchorAt i hj))
  obtain ⟨M,hM,hxM,hyM⟩ := tr.nine_cross_covered hT i j hin x hi y hj
  have he := S.pair_unique hxy hL (tr.mem_privateTriples.mp hM).1 hxL hyL hxM hyM
  exact tr.privateLine_not_exterior hM ⟨p, Finset.mem_inter.mpr ⟨he ▸ hpL,hp⟩⟩

/-- With nine private triples, all unfixed long exterior lines can be
precoloured with nine nonreserved colours. -/
public theorem nine_precolour_longs {α : Type*} [DecidableEq α] (hT : tr.T = 9)
    (F : Finset Line) (hF : F ⊆ tr.exteriorLongLines) (P : Finset α) (hP : 9 ≤ P.card) :
    ∃ f : Line → α, ProperOn F f ∧ ∀ L ∈ F, f L ∈ P := by
  classical
  have hFL (L : Line) (h : L ∈ F) := tr.mem_exteriorLongLines.mp (hF h)
  apply tr.colour_exterior_deletion F (fun L h => (hFL L h).1) (fun L h => (hFL L h).2.2) P (by omega)
  intro H hHF hsingle
  obtain ⟨L,hL,h1⟩ := hsingle
  obtain ⟨p, hpL, hp, hpUniq⟩ : ∃ p ∈ L, p ∈ tr.outside ∧ ∀ x ∈ L, x ≠ p → x ∉ tr.outside := by
    have hpos := Finset.card_pos.mp (show 0 < (L ∩ tr.outside).card by omega)
    obtain ⟨p, hp⟩ := hpos
    refine ⟨p,(Finset.mem_inter.mp hp).1,(Finset.mem_inter.mp hp).2,?_⟩
    intro x hx hn he
    exact hn (Finset.card_le_one.mp (by omega) x (Finset.mem_inter.mpr ⟨hx,he⟩) p hp)
  let R := H.filter fun M => p ∈ M
  let Q := R.filter fun M => 2 ≤ (M ∩ tr.outside).card
  let J := R \ Q
  have hQ : Q.card ≤ 2 := tr.multiOutside_at_row_le_two Q p
    (fun M hm => (hFL M (hHF ((Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1))).1)
    (fun M hm => (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2) hp (fun M hm => (Finset.mem_filter.mp hm).2)
  have hJ : J.card ≤ 3 := by
    rw [← tr.card_secants]
    apply S.through_point_card_le_contacts J p tr.secants
      (fun M hm => (hFL M (hHF ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).1))).1)
      (fun M hm => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2)
      (fun h => tr.not_outside_of_mem_secants h hp)
    intro M hm
    obtain ⟨hm, hnQ⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨hmH, hMp⟩ := Finset.mem_filter.mp hm
    obtain ⟨hMS, hMc, _⟩ := hFL M (hHF hmH)
    have hm1 : (M ∩ tr.outside).card ≤ 1 := by
      have hn : ¬ 2 ≤ (M ∩ tr.outside).card := fun hh => hnQ (Finset.mem_filter.mpr ⟨hm,hh⟩)
      omega
    exact tr.nine_oneExterior_has_secant hT hMS (by omega) hMp hp (fun x hx hn hxp =>
      hn (Finset.card_le_one.mp hm1 x (Finset.mem_inter.mpr ⟨hx,hxp⟩) p (Finset.mem_inter.mpr ⟨hMp,hp⟩)))
  have hRc : R.card ≤ 5 := by
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (s := R) (fun M => 2 ≤ (M ∩ tr.outside).card))
    change J.card + Q.card = R.card at hc
    omega
  obtain ⟨hLS,hLc,_⟩ := hFL L (hHF hL)
  obtain ⟨s,hs⟩ := tr.nine_oneExterior_has_secant hT hLS (by omega) hpL hp hpUniq
  have h3 := tr.oneExterior_card_le_three_of_secant hLS hpL hp hpUniq (Finset.mem_inter.mp hs).1 (Finset.mem_inter.mp hs).2
  have hdeg := tr.oneExterior_line_degree_le H (fun M hM => (hFL M (hHF hM)).1)
    (fun M hM => (hFL M (hHF hM)).2.2) L hL p hpL hpUniq
  change (lineNeighbours H L).card ≤ R.card - 1 + 2 * (L.card - 1) at hdeg
  exact ⟨L,hL,by omega⟩

end EFLF3.Triangle
