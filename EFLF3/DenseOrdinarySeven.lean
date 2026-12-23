module

public import EFLF3.DenseOrdinaryExterior
import Mathlib.Tactic

namespace EFLF3.Triangle

open scoped BigOperators
variable {S : LinearSpace} (tr : Triangle S)

private theorem out_private (i u : Fin 3) : tr.privatePoint i u ∉ tr.outside :=
  Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i)
    (tr.privatePart_subset_anchorAt i (tr.privatePoint_mem i u))

private theorem exterior_core_disjoint_private : Disjoint tr.exteriorCoreFamily tr.privateTriples := by
  rw [Finset.disjoint_left]
  intro L hDL hPL
  obtain ⟨a,rfl⟩ := tr.exists_coreLine L hPL
  obtain ⟨x,hx⟩ := (tr.mem_exteriorCoreFamily.mp hDL).2.1
  obtain ⟨i,rfl⟩ := tr.mem_coreLine.mp (Finset.mem_inter.mp hx).1
  exact tr.out_private i _ (Finset.mem_inter.mp hx).2

/-- Either of the two ordinary seven-core representatives needs only
three available colours at each private triple. -/
public theorem seven_ordinary_exterior_and_private {α : Type*} [DecidableEq α] (enc : α ↪ ℤ)
    (p : CoreAction) (k : Fin 6) (hk : k = 0 ∨ k = 1)
    (hNorm : tr.privateCore = (denseRepresentative k).image (actCore p))
    (P : Finset α) (hP : P.card = 12) (reserved : α) (hRP : reserved ∈ P) :
    ∃ f : Line → α, ProperOn (tr.exteriorCoreFamily ∪ tr.privateTriples) f ∧
      ∀ L ∈ tr.exteriorCoreFamily ∪ tr.privateTriples, f L ∈ P := by
  obtain ⟨pre,hPre,hPreP,_⟩ := tr.ordinary_colour_exterior P hP reserved hRP ∅ (Finset.empty_subset _)
    (by simp)
  have hk3 (a : CoreTriple) : denseListSize k a = 3 := by rcases hk with rfl | rfl <;> simp [denseListSize]
  obtain ⟨f,hf,hKeep,hfP⟩ := tr.extend_dense_private_colour enc k p hNorm P tr.exteriorCoreFamily pre hPre
    (tr.exterior_core_disjoint_private) (fun a => by
      rw [hk3,tr.denseGeometricEquiv_apply_val]
      exact tr.exterior_private_list_three P hP.ge tr.exteriorCoreFamily (Finset.Subset.refl _) pre (actCore p a.val))
  refine ⟨f,hf,?_⟩
  intro L hL
  rcases Finset.mem_union.mp hL with hE | hPL
  · rw [hKeep L hE]; exact hPreP L hE
  · exact hfP L hPL

/-- In the boosted representative, the central point in the transformed
position 1 is saturated against every other private part. -/
private theorem boosted_central_saturated (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 3).image (actCore p))
    (i : Fin 3) (hi : perm3 p.1 i = 1) {L : Line} (hS : L ∈ S.lines) {e : Point}
    (heL : e ∈ L) (he : e ∈ tr.outside) (hxL : tr.paschCentral p i ∈ L)
    (j : Fin 3) {y : Point} (hy : y ∈ tr.privatePart j) (hyL : y ∈ L) : y = tr.paschCentral p i := by
  by_contra hn
  have hij := tr.privParts_distinct hS (fun h => hn h.symm) hxL hyL heL he (tr.privatePoint_mem i _) hy
  have hIJ : (1 : Fin 3) ≠ perm3 p.1 j := fun h => hij (perm3_injective _ (hi.trans h))
  obtain ⟨b,hb⟩ := (tr.privateLabel j).surjective ⟨y,hy⟩
  have hby : tr.privatePoint j b = y := congrArg Subtype.val hb
  have hsur := Finite.injective_iff_surjective.mp (perm3_injective (symAt p j))
  obtain ⟨v,hv⟩ := hsur b
  have hc : ∀ j v : Fin 3, 1 ≠ j → ∃ t ∈ denseRepresentative 3, coord t 1 = 0 ∧ coord t j = v := by decide +kernel
  obtain ⟨t,ht,hti,htj⟩ := hc _ v hIJ
  have hzero : ∀ k : Fin 3, coord ((0,0,0) : CoreTriple) k = 0 := by decide +kernel
  have hiC : coord (actCore p t) i = coord (actCore p (0,0,0)) i := by rw [coord_sym,coord_sym,hi,hti,hzero]
  have hjC : coord (actCore p t) j = b := by rw [coord_sym,htj,hv]
  have htC : actCore p t ∈ tr.privateCore := by rw [hNorm]; exact Finset.mem_image_of_mem _ ht
  have hxc : tr.paschCentral p i ∈ tr.coreLine (actCore p t) := by
    rw [paschCentral,← hiC]; exact tr.point_mem_coreLine _ _
  have hyc : y ∈ tr.coreLine (actCore p t) := by
    rw [← hby,← hjC]; exact tr.point_mem_coreLine _ _
  exact tr.exterior_cannot_meet_core_pair hS (fun h => hn h.symm) hxL hyL heL he htC hxc hyc

private theorem boosted_contact_short (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 3).image (actCore p))
    (i : Fin 3) (hi : perm3 p.1 i = 1) (a : Fin 3) (hs : tr.allRowsSeparate (tr.paschCentral p i)) :
    (tr.rowLine (tr.paschCentral p i) a).card ≤ 3 := by
  let x := tr.paschCentral p i
  let e := tr.exteriorPoint a
  let L := tr.rowLine x a
  have hx := tr.out_private i (coord (actCore p (0,0,0)) i)
  obtain ⟨hS,hxL,heL⟩ := tr.rowLine_spec hx a
  have he := tr.exteriorPoint_mem a
  have hUniq (z : Point) (hz : z ∈ L) (hne : z ≠ e) : z ∉ tr.outside :=
    fun h => hne (tr.rowLine_exterior_unique hx hs a hz h)
  by_contra! h4
  have hNS (z : Point) (hz : z ∈ L) : z ∉ tr.secants := by
    intro h
    have h3 := tr.oneExterior_card_le_three_of_secant hS heL he hUniq hz h
    change 3 < L.card at h4
    change L.card ≤ 3 at h3
    omega
  have hEx : ∃ z ∈ L.erase e, z ≠ x := by
    have heL' : e ∈ L := heL
    have hCard : 1 < (L.erase e).card := by rw [Finset.card_erase_of_mem heL']; change 3 < L.card at h4; omega
    obtain ⟨u,hu,v,hv,hne⟩ := Finset.one_lt_card.mp hCard
    by_cases h : u = x
    · exact ⟨v,hv,fun hh => hne (h.trans hh.symm)⟩
    · exact ⟨u,hu,h⟩
  obtain ⟨z,hz,hzx⟩ := hEx
  obtain ⟨hze,hzL⟩ := Finset.mem_erase.mp hz
  obtain ⟨j,hj⟩ := tr.exists_privatePart_of_not_outside_of_not_secant (hUniq z hzL hze) (hNS z hzL)
  exact hzx (tr.boosted_central_saturated p hNorm i hi hS heL he hxL j hj hzL)

private theorem disjoint_contact_of_short {q : CoreTriple} (hq : q ∈ tr.privateCore)
    (i j : Fin 3) (hij : i ≠ j)
    (hy : tr.allRowsSeparate (tr.privatePoint j (coord q j)))
    (hShort : (tr.rowLine (tr.privatePoint i (coord q i)) 0).card ≤ 3) :
    ∃ b : Fin 3, b ≠ 0 ∧ Disjoint (tr.rowLine (tr.privatePoint i (coord q i)) 0)
      (tr.rowLine (tr.privatePoint j (coord q j)) b) := by
  let x := tr.privatePoint i (coord q i)
  let y := tr.privatePoint j (coord q j)
  let X := tr.rowLine x 0
  let Y (a : Fin 3) := tr.rowLine y a
  let e := tr.exteriorPoint 0
  have hxo := tr.out_private i (coord q i)
  have hyo := tr.out_private j (coord q j)
  have hxy : x ≠ y := fun h => hij ((tr.privatePoint_eq_iff i j ..).mp h).1
  obtain ⟨hXS,hxX,heX⟩ := tr.rowLine_spec hxo 0
  have hY (a : Fin 3) := tr.rowLine_spec hyo a
  have heO := tr.exteriorPoint_mem 0
  have hyNot : y ∉ X := fun h => tr.exterior_cannot_meet_core_pair hXS hxy hxX h heX heO hq
    (tr.point_mem_coreLine q i) (tr.point_mem_coreLine q j)
  have hxNot (a : Fin 3) : x ∉ Y a := fun h => tr.exterior_cannot_meet_core_pair (hY a).1 hxy h (hY a).2.1
    (hY a).2.2 (tr.exteriorPoint_mem a) hq (tr.point_mem_coreLine q i) (tr.point_mem_coreLine q j)
  have heNot (a : Fin 3) (ha : a ≠ 0) : e ∉ Y a := by
    intro heY
    exact ha (tr.exteriorPoint_injective (tr.rowLine_exterior_unique hyo hy a heY heO)).symm
  have hxo' : x ∉ tr.outside := hxo
  have heO' : e ∈ tr.outside := heO
  have hxNE : x ≠ e := fun h => hxo' (h.symm ▸ heO')
  have hc : ((X.erase e).erase x).card ≤ 1 := by
    have hxX' : x ∈ X := hxX
    have heX' : e ∈ X := heX
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxNE,hxX'⟩),Finset.card_erase_of_mem heX']
    change X.card ≤ 3 at hShort
    omega
  have hMux (a : Fin 3) (ha : a ≠ 0) (h : ¬ Disjoint X (Y a)) :
      ∃ z ∈ (X.erase e).erase x, z ∈ Y a := by
    rw [Finset.disjoint_left] at h
    push Not at h
    obtain ⟨z,hzX,hzY⟩ := h
    have hze : z ≠ e := fun hh => heNot a ha (hh ▸ hzY)
    have hzx : z ≠ x := fun hh => hxNot a (hh ▸ hzY)
    exact ⟨z,Finset.mem_erase.mpr ⟨hzx,Finset.mem_erase.mpr ⟨hze,hzX⟩⟩,hzY⟩
  by_contra! h
  obtain ⟨u,hu,huy⟩ := hMux 1 (by decide) (h 1 (by decide))
  obtain ⟨v,hv,hvy⟩ := hMux 2 (by decide) (h 2 (by decide))
  have huv := Finset.card_le_one.mp hc u hu v hv
  have hne : y ≠ v := fun h => hyNot (h.symm ▸ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
  have heq := S.pair_unique hne (hY 1).1 (hY 2).1 (hY 1).2.1 (huv ▸ huy) (hY 2).2.1 hvy
  exact (by decide : (1 : Fin 3) ≠ 2) (hy heq)


/-- A private list increases to four if some point lacks three distinct
exterior contacts, or if two distinct blocking lines share a colour. -/
public theorem exterior_private_list_four {α : Type*} [DecidableEq α]
    (P : Finset α) (hP : 12 ≤ P.card) (pre : Line → α) (a : CoreTriple)
    (hGain : (∃ i : Fin 3, ¬ tr.allRowsSeparate (tr.privatePoint i (coord a i))) ∨
      ∃ L ∈ tr.exteriorCoreFamily, ∃ M ∈ tr.exteriorCoreFamily,
        L ≠ M ∧ (tr.coreLine a ∩ L).Nonempty ∧ (tr.coreLine a ∩ M).Nonempty ∧ pre L = pre M) :
    4 ≤ (remainingColours P tr.exteriorCoreFamily pre (tr.coreLine a)).card := by
  classical
  let D := tr.exteriorCoreFamily
  let U := D.filter fun M => (tr.coreLine a ∩ M).Nonempty
  let n (i : Fin 3) := (D.filter fun M => tr.privatePoint i (coord a i) ∈ M).card
  have hD (M) (hM : M ∈ D) := tr.mem_exteriorCoreFamily.mp hM
  have hU : U.card ≤ ∑ i : Fin 3, n i := by
    change (D.filter fun M => (tr.coreLine a ∩ M).Nonempty).card ≤ _
    rw [tr.coreLine_blockers_eq]
    exact Finset.card_biUnion_le
  have hN (i : Fin 3) : n i ≤ 3 := tr.exterior_incidence_le_three D (fun M hM => (hD M hM).1)
    (fun M hM => (hD M hM).2.1) _ (tr.out_private i _)
  have hB : (U.image pre).card ≤ 8 := by
    rcases hGain with ⟨i,hi⟩ | ⟨L,hL,M,hM,hne,hIntL,hIntM,hSame⟩
    · have h2 : n i ≤ 2 := tr.exterior_through_not_separate_le_two (tr.out_private i _) hi _
        (fun M hM => (hD M (Finset.mem_filter.mp hM).1).1) (fun M hM => (Finset.mem_filter.mp hM).2)
        (fun M hM => (hD M (Finset.mem_filter.mp hM).1).2.1)
      have hSum : (∑ j : Fin 3, n j) ≤ 8 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        calc
          _ ≤ (∑ _ ∈ (Finset.univ : Finset (Fin 3)).erase i, 3) + 2 :=
            Nat.add_le_add (Finset.sum_le_sum (fun j _ => hN j)) h2
          _ = 8 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      exact Finset.card_image_le.trans (hU.trans hSum)
    · have h9 : (∑ j : Fin 3, n j) ≤ 9 :=
        (Finset.sum_le_sum (fun j _ => hN j)).trans (by simp)
      have hLt : (U.image pre).card < U.card := by
        apply lt_of_le_of_ne Finset.card_image_le
        intro hEq
        exact hne ((Finset.card_image_iff.mp hEq) (Finset.mem_filter.mpr ⟨hL,hIntL⟩)
          (Finset.mem_filter.mpr ⟨hM,hIntM⟩) hSame)
      omega
  change 4 ≤ (P \ U.image pre).card
  rw [Finset.card_sdiff]
  have hb : ((U.image pre) ∩ P).card ≤ 8 := (Finset.card_le_card Finset.inter_subset_left).trans hB
  omega

/-- The exterior phase of representative 3 supplies the needed reserve
exactly when all three central points have distinct exterior contacts. -/
private theorem boosted_exterior_setup {α : Type*} [DecidableEq α]
    (p : CoreAction) (hNorm : tr.privateCore = (denseRepresentative 3).image (actCore p))
    (P : Finset α) (hP : P.card = 12) (reserved : α) (hRP : reserved ∈ P) :
    ∃ f : Line → α, ProperOn tr.exteriorCoreFamily f ∧
      (∀ L ∈ tr.exteriorCoreFamily, f L ∈ P) ∧
      4 ≤ (remainingColours P tr.exteriorCoreFamily f (tr.coreLine (actCore p (0,0,0)))).card := by
  classical
  let q : CoreTriple := actCore p (0,0,0)
  by_cases hAll : ∀ i : Fin 3, tr.allRowsSeparate (tr.paschCentral p i)
  · obtain ⟨i,hi⟩ := (Finite.injective_iff_surjective.mp (perm3_injective p.1)) 1
    obtain ⟨j,hij⟩ := (by decide +kernel : ∀ i : Fin 3, ∃ j : Fin 3, i ≠ j) i
    have hq : q ∈ tr.privateCore := by
      rw [hNorm]
      exact Finset.mem_image_of_mem _ (by decide +kernel)
    have hShort := tr.boosted_contact_short p hNorm i hi 0 (hAll i)
    obtain ⟨b,_,hDis⟩ := tr.disjoint_contact_of_short hq i j hij (hAll j) hShort
    let L := tr.rowLine (tr.paschCentral p i) 0
    let M := tr.rowLine (tr.paschCentral p j) b
    let R : Finset Line := {L,M}
    have inFamily (k a : Fin 3) : tr.rowLine (tr.paschCentral p k) a ∈ tr.exteriorCoreFamily := by
      obtain ⟨hS,hX,hE⟩ := tr.rowLine_spec (tr.out_private k (coord q k)) a
      exact tr.mem_exteriorCoreFamily.mpr ⟨hS,⟨_,Finset.mem_inter.mpr ⟨hE,tr.exteriorPoint_mem a⟩⟩,
        ⟨_,Finset.mem_inter.mpr ⟨hX,tr.mem_interior.mpr (tr.out_private k _)⟩⟩⟩
    have hL : L ∈ tr.exteriorCoreFamily := inFamily i 0
    have hM : M ∈ tr.exteriorCoreFamily := inFamily j b
    have hD : Disjoint L M := hDis
    have hR : R ⊆ tr.exteriorCoreFamily := by simp [R,Finset.insert_subset_iff,hL,hM]
    have hMono (U V : Line) (hU : U ∈ R) (hV : V ∈ R) (hne : U ≠ V) : Disjoint U V := by
      simp only [R,Finset.mem_insert,Finset.mem_singleton] at hU hV
      rcases hU with rfl | rfl <;> rcases hV with rfl | rfl
      · exact (hne rfl).elim
      · exact hD
      · exact hD.symm
      · exact (hne rfl).elim
    obtain ⟨f,hf,hfP,hFix⟩ := tr.ordinary_colour_exterior P hP reserved hRP R hR hMono
    have hNE : L ≠ M := fun h => Finset.disjoint_left.mp hD (tr.rowLine_spec (tr.out_private i _) 0).2.2
      (h ▸ (tr.rowLine_spec (tr.out_private i _) 0).2.2)
    have hInt (k a : Fin 3) : (tr.coreLine q ∩ tr.rowLine (tr.paschCentral p k) a).Nonempty := by
      exact ⟨_, Finset.mem_inter.mpr ⟨tr.point_mem_coreLine q k,(tr.rowLine_spec (tr.out_private k (coord q k)) a).2.1⟩⟩
    have hCol : f L = f M :=
      (hFix L (Finset.mem_insert_self _ _)).trans (hFix M (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).symm
    exact ⟨f,hf,hfP,tr.exterior_private_list_four P hP.ge f q
      (Or.inr ⟨L,hL,M,hM,hNE,hInt i 0,hInt j b,hCol⟩)⟩
  · push Not at hAll
    obtain ⟨i,hi⟩ := hAll
    obtain ⟨f,hf,hfP,_⟩ := tr.ordinary_colour_exterior P hP reserved hRP ∅ (Finset.empty_subset _) (by simp)
    exact ⟨f,hf,hfP,tr.exterior_private_list_four P hP.ge f q (Or.inl ⟨i,hi⟩)⟩

/-- Complete the third (one-reserve) seven-core exterior and private phase. -/
public theorem seven_boosted_exterior_and_private {α : Type*} [DecidableEq α] (enc : α ↪ ℤ)
    (p : CoreAction) (hNorm : tr.privateCore = (denseRepresentative 3).image (actCore p))
    (P : Finset α) (hP : P.card = 12) (reserved : α) (hRP : reserved ∈ P) :
    ∃ f : Line → α, ProperOn (tr.exteriorCoreFamily ∪ tr.privateTriples) f ∧
      ∀ L ∈ tr.exteriorCoreFamily ∪ tr.privateTriples, f L ∈ P := by
  obtain ⟨pre,hPre,hPreP,hBoost⟩ := tr.boosted_exterior_setup p hNorm P hP reserved hRP
  obtain ⟨f,hf,hKeep,hfP⟩ := tr.extend_dense_private_colour enc 3 p hNorm P tr.exteriorCoreFamily pre hPre
    (tr.exterior_core_disjoint_private) (fun a => by
      rw [tr.denseGeometricEquiv_apply_val]
      by_cases ha : a.val = (0,0,0)
      · rw [ha]
        simpa [denseListSize] using hBoost
      · simpa [denseListSize,ha] using tr.exterior_private_list_three P hP.ge tr.exteriorCoreFamily
          (Finset.Subset.refl _) pre (actCore p a.val))
  refine ⟨f,hf,?_⟩
  intro L hL
  rcases Finset.mem_union.mp hL with hE | hPL
  · rw [hKeep L hE]; exact hPreP L hE
  · exact hfP L hPL

end EFLF3.Triangle
