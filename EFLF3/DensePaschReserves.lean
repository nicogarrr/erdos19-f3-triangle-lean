module

public import EFLF3.DensePaschMenus
public import EFLF3.DenseFixedPalette
import Mathlib.Tactic

namespace EFLF3.Triangle

open scoped BigOperators
variable {S : LinearSpace} (tr : Triangle S)

@[expose] public def paschTags (sel : Fin 3 → RowCode) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter fun t => t.2.castSucc = sel t.1

@[expose] public noncomputable def paschFixed (p : CoreAction) (sel : Fin 3 → RowCode) : Finset Line :=
  (paschTags sel).image fun t => tr.rowLine (tr.paschCentral p t.1) t.2

private theorem centralOut (p : CoreAction) (i : Fin 3) : tr.paschCentral p i ∉ tr.outside :=
  Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i)
    (tr.privatePart_subset_anchorAt i (tr.privatePoint_mem i _))

private theorem centralSpec (p : CoreAction) (i a : Fin 3) :
    tr.rowLine (tr.paschCentral p i) a ∈ S.lines ∧
    tr.paschCentral p i ∈ tr.rowLine (tr.paschCentral p i) a ∧
    tr.exteriorPoint a ∈ tr.rowLine (tr.paschCentral p i) a :=
  tr.rowLine_spec (tr.centralOut p i) a

private theorem centralTagEq (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 2).image (actCore p))
    {i j a b : Fin 3} (ha : rowAllowed (tr.paschMenu p i) a.castSucc)
    (he : tr.rowLine (tr.paschCentral p i) a = tr.rowLine (tr.paschCentral p j) b) : i = j ∧ a = b := by
  have him := tr.paschMenu_allowed_spec p hNorm i a ha
  have hX := tr.centralSpec p i a
  have hY := tr.centralSpec p j b
  have hx : tr.paschCentral p j ∈ tr.rowLine (tr.paschCentral p i) a := he.symm ▸ hY.2.1
  have heP := him.2 j _ (tr.privatePoint_mem j _) hx
  have heE := him.1 (tr.exteriorPoint b) (he.symm ▸ hY.2.2) (tr.exteriorPoint_mem b)
  exact ⟨((tr.privatePoint_eq_iff j i ..).mp heP).1.symm, (tr.exteriorPoint_injective heE).symm⟩

private theorem paschFixed_card (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 2).image (actCore p))
    (sel : Fin 3 → RowCode) (hSel : permittedReservation (tr.paschMenu p) sel) :
    (tr.paschFixed p sel).card - 1 = reserveSavings sel := by
  classical
  have hTag (t : Fin 3 × Fin 3) (ht : t ∈ paschTags sel) : t.2.castSucc = sel t.1 :=
    (Finset.mem_filter.mp ht).2
  have hTagEq : ((paschTags sel).image Prod.fst) = Finset.univ.filter fun i => sel i ≠ 3 := by
    ext i
    constructor
    · intro hi
      obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hi
      subst i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => (by omega : t.2.val ≠ 3) (congrArg Fin.val ((hTag t ht).trans h))⟩
    · intro hi
      have hne := (Finset.mem_filter.mp hi).2
      have hv : (sel i).val < 3 := by
        have hb := (sel i).isLt
        by_contra! h
        apply hne
        apply Fin.ext
        change (sel i).val = 3
        omega
      exact Finset.mem_image.mpr ⟨(i,⟨(sel i).val,hv⟩),Finset.mem_filter.mpr ⟨Finset.mem_univ _,Fin.ext rfl⟩,rfl⟩
  have hA : (tr.paschFixed p sel).card = (paschTags sel).card := by
    apply Finset.card_image_iff.mpr
    intro t ht u hu he
    have hA : rowAllowed (tr.paschMenu p t.1) t.2.castSucc := hTag t ht ▸ hSel.1 t.1
    exact Prod.ext (tr.centralTagEq p hNorm hA he).1 (tr.centralTagEq p hNorm hA he).2
  have hB : ((paschTags sel).image Prod.fst).card = (paschTags sel).card := by
    apply Finset.card_image_iff.mpr
    intro t ht u hu he
    change t.1 = u.1 at he
    have he2 := (hTag t ht).trans ((congrArg sel he).trans (hTag u hu).symm)
    exact Prod.ext he (Fin.ext (congrArg (fun x : RowCode => x.val) he2))
  simp only [reserveSavings, ← hTagEq, hA, hB]

public theorem paschFixed_sub (p : CoreAction) (sel : Fin 3 → RowCode) :
    tr.paschFixed p sel ⊆ tr.exteriorCoreFamily := by
  intro L hL
  obtain ⟨⟨i,a⟩,_,rfl⟩ := Finset.mem_image.mp hL
  obtain ⟨hS,hX,hE⟩ := tr.centralSpec p i a
  exact tr.mem_exteriorCoreFamily.mpr ⟨hS,⟨_,Finset.mem_inter.mpr ⟨hE,tr.exteriorPoint_mem a⟩⟩,
    ⟨_,Finset.mem_inter.mpr ⟨hX,tr.mem_interior.mpr (tr.centralOut p i)⟩⟩⟩

private theorem paschFixed_mono (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 2).image (actCore p))
    (sel : Fin 3 → RowCode) (hSel : permittedReservation (tr.paschMenu p) sel)
    (L M : Line) (hL : L ∈ tr.paschFixed p sel) (hM : M ∈ tr.paschFixed p sel)
    (hne : L ≠ M) : Disjoint L M := by
  obtain ⟨⟨i,a⟩,hI,rfl⟩ := Finset.mem_image.mp hL
  obtain ⟨⟨j,b⟩,hJ,rfl⟩ := Finset.mem_image.mp hM
  have ha : a.castSucc = sel i := (Finset.mem_filter.mp hI).2
  have hb : b.castSucc = sel j := (Finset.mem_filter.mp hJ).2
  have hij : i ≠ j := by
    intro he
    have hAB := ha.trans ((congrArg sel he).trans hb.symm)
    obtain rfl : a = b := Fin.ext (congrArg (fun x : RowCode => x.val) hAB)
    exact hne (he ▸ rfl)
  have hab : a ≠ b := by
    intro he
    have hIJ := ha.symm.trans ((congrArg Fin.castSucc he).trans hb)
    have hs : sel i ≠ 3 := fun h => (by omega : a.val ≠ 3) (congrArg Fin.val (ha.trans h))
    exact hij (hSel.2 i j hIJ hs)
  obtain ⟨hEa,hGa⟩ := tr.paschMenu_allowed_spec p hNorm i a (ha ▸ hSel.1 i)
  obtain ⟨hEb,hGb⟩ := tr.paschMenu_allowed_spec p hNorm j b (hb ▸ hSel.1 j)
  exact tr.distinct_rows_single_good_disjoint i j _ _ a b hij hab hEa hEb hGa hGb

private theorem paschFixed_row_le_one (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 2).image (actCore p))
    (sel : Fin 3 → RowCode) (hSel : permittedReservation (tr.paschMenu p) sel) (a : Fin 3) :
    ((tr.paschFixed p sel).filter fun L => tr.exteriorPoint a ∈ L).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro L hL M hM
  obtain ⟨hhL,haL⟩ := Finset.mem_filter.mp hL
  obtain ⟨hhM,haM⟩ := Finset.mem_filter.mp hM
  by_contra hn
  exact Finset.disjoint_left.mp (tr.paschFixed_mono p hNorm sel hSel L M hhL hhM hn) haL haM


private theorem paschFixed_no_reuse (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 2).image (actCore p))
    (sel alt : Fin 3 → RowCode) (hs : permittedReservation (tr.paschMenu p) sel)
    (hDiff : ∀ i, sel i ≠ 3 → alt i ≠ 3 → sel i ≠ alt i) :
    Disjoint (tr.paschFixed p sel) (tr.paschFixed p alt) := by
  rw [Finset.disjoint_left]
  intro L hL hM
  obtain ⟨⟨i,a⟩,hI,haL⟩ := Finset.mem_image.mp hL
  obtain ⟨⟨j,b⟩,hJ,hbL⟩ := Finset.mem_image.mp hM
  have ha : a.castSucc = sel i := (Finset.mem_filter.mp hI).2
  have hb : b.castSucc = alt j := (Finset.mem_filter.mp hJ).2
  obtain ⟨rfl,rfl⟩ := tr.centralTagEq p hNorm (ha ▸ hs.1 i) (haL.trans hbL.symm)
  have hsa : sel i ≠ 3 := fun h => (by omega : a.val ≠ 3) (congrArg Fin.val (ha.trans h))
  have hsb : alt i ≠ 3 := fun h => (by omega : a.val ≠ 3) (congrArg Fin.val (hb.trans h))
  exact hDiff i hsa hsb (ha.symm.trans hb)

/-- Realize the two-reserve table as a complete proper exterior colouring. -/
public theorem pasch_colour_exterior {α : Type*} [DecidableEq α]
    (p : CoreAction) (hNorm : tr.privateCore = (denseRepresentative 2).image (actCore p))
    (P : Finset α) (hP : P.card = 12) (reserved : Fin 2 ↪ α) (hRP : ∀ i, reserved i ∈ P) :
    ∃ sel alt : Fin 3 → RowCode, ∃ f : Line → α, ProperOn tr.exteriorCoreFamily f ∧
      (∀ L ∈ tr.exteriorCoreFamily, f L ∈ P) ∧
      rowDegree (tr.paschMenu p 0) + rowDegree (tr.paschMenu p 1) + rowDegree (tr.paschMenu p 2) ≤
        5 + ((tr.paschFixed p sel).card - 1) + ((tr.paschFixed p alt).card - 1) ∧
      (∀ L ∈ tr.paschFixed p sel, f L = reserved 0) ∧ (∀ L ∈ tr.paschFixed p alt, f L = reserved 1) := by
  classical
  obtain ⟨sel,alt,hSel,hAlt,hDiff,hSave⟩ := doublePasch_reserve_plan (tr.paschMenu p)
    (tr.paschMenu_admissible p) (fun i j h => tr.paschMenu_one_row_distinct p hNorm i j h)
  let R (i : Fin 2) := tr.paschFixed p (if i = 0 then sel else alt)
  let U := Finset.univ.biUnion R
  let D := U ∪ tr.exteriorCoreLong
  let used := Finset.univ.map reserved
  have hR0 : R 0 = tr.paschFixed p sel := by simp [R]
  have hR1 : R 1 = tr.paschFixed p alt := by simp [R]
  have hSelector (i : Fin 2) : permittedReservation (tr.paschMenu p) (if i = 0 then sel else alt) := by
    split <;> assumption
  have hMono (i : Fin 2) := tr.paschFixed_mono p hNorm (if i = 0 then sel else alt) (hSelector i)
  have hNo := tr.paschFixed_no_reuse p hNorm sel alt hSel hDiff
  have hTag (i j : Fin 2) (L : Line) (hi : L ∈ R i) (hj : L ∈ R j) : i = j := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (Finset.disjoint_left.mp hNo (hR0 ▸ hi) (hR1 ▸ hj)).elim
    · exact (Finset.disjoint_left.mp hNo (hR0 ▸ hj) (hR1 ▸ hi)).elim
    · rfl
  have hUsed : used ⊆ P := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    exact hRP i
  have hu2 : used.card = 2 := by simp [used]
  have hP10 : 10 ≤ (P \ used).card := by rw [Finset.card_sdiff_of_subset hUsed, hP, hu2]
  obtain ⟨base,hBase,hBaseP⟩ := tr.pasch_precolour_longs p hNorm (tr.exteriorCoreLong \ U) Finset.sdiff_subset (P \ used) hP10
  obtain ⟨pre,hPre,hPreP,hFix⟩ := colour_with_fixed_fibres R tr.exteriorCoreLong P reserved hRP hMono hTag base hBase hBaseP
  have hD : D ⊆ tr.exteriorCoreFamily := by
    apply Finset.union_subset
    · apply Finset.biUnion_subset.mpr
      exact fun i _ => tr.paschFixed_sub p _
    · exact fun L hL => (tr.exteriorCoreLong_iff.mp hL).1
  have hPair (a : Fin 3) : ((rowCentres D (tr.exteriorPoint a)).filter fun L => L.card = 2).card ≤ 3 := by
    have hsub : ((rowCentres D (tr.exteriorPoint a)).filter fun L => L.card = 2) ⊆
        Finset.univ.biUnion (fun i => (R i).filter fun L => tr.exteriorPoint a ∈ L) := by
      intro L hL
      obtain ⟨hRow,h2⟩ := Finset.mem_filter.mp hL
      obtain ⟨hDL,he⟩ := Finset.mem_filter.mp hRow
      rcases Finset.mem_union.mp hDL with hU | hLong
      · obtain ⟨i,hi,hL⟩ := Finset.mem_biUnion.mp hU
        exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hL,he⟩⟩
      · have h3 := (tr.exteriorCoreLong_iff.mp hLong).2
        omega
    have hCard := Finset.card_le_card hsub
    have hBound := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin 2)))
      (t := fun i => (R i).filter fun L => tr.exteriorPoint a ∈ L)
    have h1 (i : Fin 2) : ((R i).filter fun L => tr.exteriorPoint a ∈ L).card ≤ 1 :=
      tr.paschFixed_row_le_one p hNorm _ (hSelector i) a
    have hSum : (∑ i : Fin 2, ((R i).filter fun L => tr.exteriorPoint a ∈ L).card) ≤ 2 :=
      (Finset.sum_le_sum (fun i _ => h1 i)).trans (by simp)
    omega
  obtain ⟨f,hf,hfP,hKeep⟩ := tr.complete_dense_exterior P hP D hD Finset.subset_union_right pre hPre hPreP hPair
    (by rw [tr.pasch_threeInteriorLines_empty p hNorm]; simp)
  have hAll (i : Fin 2) (L : Line) (hL : L ∈ R i) : f L = reserved i :=
    (hKeep L (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hL⟩))).trans (hFix i L hL)
  refine ⟨sel,alt,f,hf,hfP,?_,?_,?_⟩
  · rw [tr.paschFixed_card p hNorm sel hSel,tr.paschFixed_card p hNorm alt hAlt]
    exact hSave
  · intro L hL; exact hAll 0 L (hR0.symm ▸ hL)
  · intro L hL; exact hAll 1 L (hR1.symm ▸ hL)

end EFLF3.Triangle
