module

public import EFLF3.DenseNineExterior
import Mathlib.Tactic

namespace EFLF3.Triangle

variable {S : LinearSpace} (tr : Triangle S)

public theorem eight_normal_form (hT : tr.T = 8) :
    ∃ p : CoreAction, tr.privateCore = (denseRepresentative 4).image (actCore p) := by
  obtain ⟨r,p,hr⟩ := tr.classify_privateCore (by omega)
  have hc : (denseRepresentative r).card = 8 := by
    have hh := congrArg Finset.card hr
    rw [tr.card_privateCore, hT, Finset.card_image_of_injective _ (actCore_injective p)] at hh
    exact hh.symm
  have onlyEight : ∀ r : Fin 6, (denseRepresentative r).card = 8 → r = 4 := by decide +kernel
  obtain rfl := onlyEight r hc
  exact ⟨p,hr⟩

@[expose] public def symAt (p : CoreAction) (i : Fin 3) : Fin 6 :=
  if i = 0 then p.2.1 else if i = 1 then p.2.2.1 else p.2.2.2

public theorem coord_sym (p : CoreAction) (a : CoreTriple) (i : Fin 3) :
    coord (actCore p a) i = perm3 (symAt p i) (coord a (perm3 p.1 i)) := by
  fin_cases i <;> rfl

@[expose] public noncomputable def eightLowPoint (p : CoreAction) (i : Fin 3) : Point :=
  tr.privatePoint i (coord (actCore p (0,0,0)) i)

public theorem eightLowPoint_injective (p : CoreAction) : Function.Injective (tr.eightLowPoint p) := by
  intro i j h
  exact ((tr.privatePoint_eq_iff i j ..).mp h).1

/-- If two private points occur together on an exterior line, they are
both from the omitted triple in the eight-core normal form. -/
public theorem eight_cross_on_exterior_low (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 4).image (actCore p))
    {L : Line} (hL : L ∈ S.lines) {e x y : Point} (heL : e ∈ L) (he : e ∈ tr.outside)
    (hxL : x ∈ L) (hyL : y ∈ L) (hxy : x ≠ y)
    {i j : Fin 3} (hx : x ∈ tr.privatePart i) (hy : y ∈ tr.privatePart j) :
    x = tr.eightLowPoint p i ∧ y = tr.eightLowPoint p j := by
  have hAnchor (k : Fin 3) : L ≠ tr.anchorAt k := fun eq =>
    Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside k) (eq ▸ heL) he
  have hij : i ≠ j := by
    rintro rfl
    exact hAnchor i (S.pair_unique hxy hL (tr.anchorAt_mem i) hxL hyL
      (tr.privatePart_subset_anchorAt i hx) (tr.privatePart_subset_anchorAt i hy))
  obtain ⟨a,ha⟩ := (tr.privateLabel i).surjective ⟨x,hx⟩
  obtain ⟨b,hb⟩ := (tr.privateLabel j).surjective ⟨y,hy⟩
  have hax : tr.privatePoint i a = x := congrArg Subtype.val ha
  have hby : tr.privatePoint j b = y := congrArg Subtype.val hb
  have hs (q : Fin 6) : Function.Surjective (perm3 q) :=
    (Finite.injective_iff_surjective.mp (perm3_injective q))
  obtain ⟨u,hu⟩ := hs (symAt p i) a
  obtain ⟨v,hv⟩ := hs (symAt p j) b
  have hIJ : perm3 p.1 i ≠ perm3 p.1 j := fun h => hij (perm3_injective _ h)
  have hz : ¬ (u ≠ 0 ∨ v ≠ 0) := by
    intro hn
    obtain ⟨t,ht,htu,htv⟩ := (dense4_pair_covered_iff _ _ u v hIJ).mpr hn
    have hti : coord (actCore p t) i = a := by rw [coord_sym, htu,hu]
    have htj : coord (actCore p t) j = b := by rw [coord_sym, htv,hv]
    have hc : actCore p t ∈ tr.privateCore := by rw [hNorm]; exact Finset.mem_image_of_mem _ ht
    have hS := (tr.mem_privateTriples.mp (tr.mem_privateCore.mp hc)).1
    have hxM : x ∈ tr.coreLine (actCore p t) := by rw [← hax,← hti]; exact tr.point_mem_coreLine _ _
    have hyM : y ∈ tr.coreLine (actCore p t) := by rw [← hby,← htj]; exact tr.point_mem_coreLine _ _
    have eq := S.pair_unique hxy hL hS hxL hyL hxM hyM
    obtain ⟨k,hk⟩ := tr.mem_coreLine.mp (eq ▸ heL)
    exact Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside k)
      (tr.privatePart_subset_anchorAt k (hk ▸ tr.privatePoint_mem k _)) he
  push Not at hz
  have hzero : ∀ k : Fin 3, coord ((0,0,0) : CoreTriple) k = 0 := by decide +kernel
  constructor
  · rw [← hax, eightLowPoint, coord_sym, hzero, ← hz.1, hu]
  · rw [← hby, eightLowPoint, coord_sym, hzero, ← hz.2, hv]

public theorem eight_threeInteriorLines_le_one (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 4).image (actCore p)) : tr.threeInteriorLines.card ≤ 1 := by
  have lowContain (L : Line) (hM : L ∈ tr.threeInteriorLines) :
      L ∩ tr.interior = Finset.univ.image (tr.eightLowPoint p) := by
    obtain ⟨hFam,h3⟩ := Finset.mem_filter.mp hM
    obtain ⟨hS,hE,_⟩ := tr.mem_exteriorCoreFamily.mp hFam
    obtain ⟨e,he⟩ := hE
    obtain ⟨heL,heE⟩ := Finset.mem_inter.mp he
    have hne (i : Fin 3) : L ≠ tr.anchorAt i := fun eq =>
      Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i) (eq ▸ heL) heE
    have h4 := tr.other_line_card_le_four hS (hne 0) (hne 1) (hne 2)
    have hsplit := Finset.card_sdiff_add_card_inter L tr.outside
    have hpos := Finset.card_pos.mpr (show (L ∩ tr.outside).Nonempty from ⟨e,he⟩)
    rw [← tr.inter_interior] at hsplit
    have hUniq (x) (hx : x ∈ L) (hn : x ≠ e) : x ∉ tr.outside := by
      intro hxo
      exact hn (Finset.card_le_one.mp (by omega) x (Finset.mem_inter.mpr ⟨hx,hxo⟩) e he)
    have hNoSec (x) (hx : x ∈ L) : x ∉ tr.secants := by
      intro hs
      have h := tr.oneExterior_card_le_three_of_secant hS heL heE hUniq hx hs
      omega
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hxL := (Finset.mem_inter.mp hx).1
      have hxi := tr.mem_interior.mp (Finset.mem_inter.mp hx).2
      obtain ⟨i,hi⟩ := tr.exists_privatePart_of_not_outside_of_not_secant hxi (hNoSec x hxL)
      have exY : ∃ y ∈ L ∩ tr.interior, x ≠ y := by
        obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < (L ∩ tr.interior).card by omega)
        by_cases h : x = a
        · exact ⟨b,hb,h.symm ▸ hab⟩
        · exact ⟨a,ha,h⟩
      obtain ⟨y,hy,hyn⟩ := exY
      have hyL := (Finset.mem_inter.mp hy).1
      have hyi := tr.mem_interior.mp (Finset.mem_inter.mp hy).2
      obtain ⟨j,hj⟩ := tr.exists_privatePart_of_not_outside_of_not_secant hyi (hNoSec y hyL)
      have hl := tr.eight_cross_on_exterior_low p hNorm hS heL heE hxL hyL hyn hi hj
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hl.1.symm⟩
    · rw [Finset.card_image_of_injective _ (tr.eightLowPoint_injective p)]
      simpa using h3
  apply Finset.card_le_one.mpr
  intro L hL M hM
  have hS (L : Line) (hL : L ∈ tr.threeInteriorLines) :=
    (tr.mem_exteriorCoreFamily.mp (Finset.mem_filter.mp hL).1).1
  have hLow (L : Line) (hL : L ∈ tr.threeInteriorLines) (i : Fin 3) : tr.eightLowPoint p i ∈ L := by
    apply Finset.mem_of_mem_inter_left
    rw [lowContain L hL]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact S.pair_unique (fun h => (by decide : (0 : Fin 3) ≠ 1) (tr.eightLowPoint_injective p h))
    (hS L hL) (hS M hM) (hLow L hL 0) (hLow L hL 1) (hLow M hM 0) (hLow M hM 1)


/-- A long one-exterior line without a secant has all of its interior
points among the three low points. -/
public theorem eight_cross_line_interior_low (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 4).image (actCore p))
    {L : Line} (hS : L ∈ S.lines) (h3 : 3 ≤ L.card) {e : Point} (heL : e ∈ L)
    (heE : e ∈ tr.outside) (hOne : (L ∩ tr.outside).card ≤ 1)
    (hNoSec : ¬ (L ∩ tr.secants).Nonempty) :
    L ∩ tr.interior ⊆ Finset.univ.image (tr.eightLowPoint p) := by
  have hsplit := Finset.card_sdiff_add_card_inter L tr.outside
  rw [← tr.inter_interior] at hsplit
  intro x hx
  obtain ⟨hxL,hxi⟩ := Finset.mem_inter.mp hx
  have hOutX := tr.mem_interior.mp hxi
  have hSec (u) (hu : u ∈ L) : u ∉ tr.secants := by
    intro hu2
    exact hNoSec ⟨u,Finset.mem_inter.mpr ⟨hu,hu2⟩⟩
  obtain ⟨i,hi⟩ := tr.exists_privatePart_of_not_outside_of_not_secant hOutX (hSec x hxL)
  have exY : ∃ y ∈ L ∩ tr.interior, x ≠ y := by
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < (L ∩ tr.interior).card by omega)
    by_cases h : x = a
    · exact ⟨b,hb,h.symm ▸ hab⟩
    · exact ⟨a,ha,h⟩
  obtain ⟨y,hy,hyn⟩ := exY
  obtain ⟨hyL,hyi⟩ := Finset.mem_inter.mp hy
  obtain ⟨j,hj⟩ := tr.exists_privatePart_of_not_outside_of_not_secant (tr.mem_interior.mp hyi) (hSec y hyL)
  have hl := tr.eight_cross_on_exterior_low p hNorm hS heL heE hxL hyL hyn hi hj
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hl.1.symm⟩

/-- At a fixed exterior row at most one long line lacks a secant and has
only one exterior point. -/
public theorem eight_cross_row_le_one (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 4).image (actCore p))
    (H : Finset Line) (hH : H ⊆ tr.exteriorCoreLong) (e : Point) (he : e ∈ tr.outside) :
    (H.filter fun L => e ∈ L ∧ (L ∩ tr.outside).card = 1 ∧ ¬ (L ∩ tr.secants).Nonempty).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro L hL M hM
  by_contra hne
  obtain ⟨hLH,heL,hLO,hLN⟩ := Finset.mem_filter.mp hL
  obtain ⟨hMH,heM,hMO,hMN⟩ := Finset.mem_filter.mp hM
  have hfl (N) (hN : N ∈ H) := tr.exteriorCoreLong_iff.mp (hH hN)
  have hS (N) (hN : N ∈ H) := (tr.mem_exteriorCoreFamily.mp (hfl N hN).1).1
  have hl := tr.eight_cross_line_interior_low p hNorm (hS L hLH) (hfl L hLH).2 heL he hLO.le hLN
  have hm := tr.eight_cross_line_interior_low p hNorm (hS M hMH) (hfl M hMH).2 heM he hMO.le hMN
  have hd : Disjoint (L ∩ tr.interior) (M ∩ tr.interior) := by
    apply Finset.disjoint_left.mpr
    intro x hxL hxM
    have hxNE : x ≠ e := fun h => tr.mem_interior.mp (Finset.mem_inter.mp hxL).2 (h.symm ▸ he)
    exact hne (S.pair_unique hxNE (hS L hLH) (hS M hMH) (Finset.mem_inter.mp hxL).1 heL
      (Finset.mem_inter.mp hxM).1 heM)
  have hs := Finset.card_le_card (Finset.union_subset hl hm)
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (tr.eightLowPoint_injective p)] at hs
  have hsL := Finset.card_sdiff_add_card_inter L tr.outside
  have hsM := Finset.card_sdiff_add_card_inter M tr.outside
  rw [← tr.inter_interior] at hsL hsM
  have hLc := (hfl L hLH).2
  have hMc := (hfl M hMH).2
  simp only [Finset.card_univ, Fintype.card_fin] at hs
  omega

end EFLF3.Triangle
