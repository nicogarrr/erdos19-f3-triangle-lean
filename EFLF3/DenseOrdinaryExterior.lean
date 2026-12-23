module

public import EFLF3.DensePaschPrivate
import Mathlib.Tactic

namespace EFLF3.Triangle

open scoped BigOperators
variable {S : LinearSpace} (tr : Triangle S)

/-- The general one-reserve Hall step: in the hard case all lists have six
colours, and an available colour can be omitted from at most six lists. -/
public theorem ordinary_geometric_row_hall {α : Type*} [DecidableEq α] (P : Finset α) (D : Finset Line)
    (pre : Line → α) (p : Point) (hp : p ∈ tr.outside) (hD : D ⊆ tr.exteriorCoreFamily)
    (hProper : ProperOn D pre) (hPre : ∀ L ∈ D, pre L ∈ P) (hP : P.card = 12)
    (hPair : ((rowCentres D p).filter fun L => L.card = 2).card ≤ 1) :
    ∃ f : tr.rowFresh D p → α, Function.Injective f ∧ ∀ i, f i ∈ tr.rowLists P D pre p i := by
  classical
  obtain ⟨hgK,hK,hSmall⟩ := tr.dense_row_counts D hD p hp 1 hPair
  have hPal := rowPalette_card P D pre p hP hPre hProper
  have hL (x) := tr.rowLists_card_lower P D pre p hp hD x
  have hCard : Fintype.card (tr.rowFresh D p) = 12 - (tr.rowSpanned D p).card := by
    rw [Fintype.card_coe,tr.card_rowFresh]
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (tr.rowLists P D pre p)).mp
  intro U
  by_cases hn : U.Nonempty
  · obtain ⟨i,hi⟩ := hn
    have hlist := Finset.card_le_card (Finset.subset_biUnion_of_mem (tr.rowLists P D pre p) hi)
    have hu := Finset.card_le_univ U
    by_cases heasy : 2 ≤ (tr.rowSpanned D p).card - (rowCentres D p).card
    · have hl := hL i
      omega
    · have hg := hSmall (by omega)
      by_cases h6 : U.card ≤ 6
      · have hl := hL i
        omega
      · have hSub : rowPalette P D pre p ⊆ U.biUnion (tr.rowLists P D pre p) := by
          intro c hc
          by_contra hNo
          have hMiss : U ⊆ omittedAt (tr.rowLists P D pre p) c := by
            intro a ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => hNo (Finset.mem_biUnion.mpr ⟨a,ha,h⟩)⟩
          have hnum := (Finset.card_le_card hMiss).trans
            (tr.rowLists_omission_bound_general P D pre p hp hD hProper c hc)
          omega
        have hCap := Finset.card_le_card hSub
        omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

public theorem complete_ordinary_exterior {α : Type*} [DecidableEq α]
    (P : Finset α) (hP : P.card = 12) (D : Finset Line)
    (hD : D ⊆ tr.exteriorCoreFamily) (hLong : tr.exteriorCoreLong ⊆ D)
    (pre : Line → α) (hProper : ProperOn D pre) (hPre : ∀ L ∈ D, pre L ∈ P)
    (hPair : ∀ i : Fin 3, ((rowCentres D (tr.exteriorPoint i)).filter fun L => L.card = 2).card ≤ 1) :
    ∃ f : Line → α, ProperOn tr.exteriorCoreFamily f ∧
      (∀ L ∈ tr.exteriorCoreFamily, f L ∈ P) ∧ ∀ L ∈ D, f L = pre L :=
  tr.complete_exterior_with_row_choice P 1 D hD hLong pre hProper hPre hPair
    (fun F hF f hf hfP i hi => tr.ordinary_geometric_row_hall P F f (tr.exteriorPoint i)
      (tr.exteriorPoint_mem i) hF hf hfP hP hi)


/-- Eleven colours suffice for the exterior-core long lines, with no dense
core hypothesis and no restriction on how many exterior quads occur. -/
public theorem ordinary_precolour_longs {α : Type*} [DecidableEq α]
    (F : Finset Line) (hF : F ⊆ tr.exteriorCoreLong) (P : Finset α) (hP : 11 ≤ P.card) :
    ∃ f : Line → α, ProperOn F f ∧ ∀ L ∈ F, f L ∈ P := by
  classical
  have long (L) (hLF : L ∈ F) := tr.exteriorCoreLong_iff.mp (hF hLF)
  have fam (L) (hLF : L ∈ F) := tr.mem_exteriorCoreFamily.mp (long L hLF).1
  apply tr.colour_exterior_deletion F (fun L hLF => (fam L hLF).1) (fun L hLF => (fam L hLF).2.1) P (by omega)
  intro H hHF hSingle
  have hS (L) (hLH : L ∈ H) := (fam L (hHF hLH)).1
  have hE (L) (hLH : L ∈ H) := (fam L (hHF hLH)).2.1
  have h3 (L) (hLH : L ∈ H) := (long L (hHF hLH)).2
  have hUniq {L : Line} {e : Point} (hOne : (L ∩ tr.outside).card = 1) (he : e ∈ L ∩ tr.outside)
      (x : Point) (hx : x ∈ L) (hn : x ≠ e) : x ∉ tr.outside := by
    intro heX
    exact hn (Finset.card_le_one.mp hOne.le x (Finset.mem_inter.mpr ⟨hx,heX⟩) e he)
  have h4 (L) (hLH : L ∈ H) : L.card ≤ 4 := by
    obtain ⟨e,he⟩ := hE L hLH
    have hNe (i : Fin 3) : L ≠ tr.anchorAt i := fun h =>
      Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i) (h ▸ (Finset.mem_inter.mp he).1) (Finset.mem_inter.mp he).2
    exact tr.other_line_card_le_four (hS L hLH) (hNe 0) (hNe 1) (hNe 2)
  by_cases hTri : ∃ L ∈ H, (L ∩ tr.outside).card = 1 ∧ L.card = 3
  · obtain ⟨L,hL,hOne,hThree⟩ := hTri
    obtain ⟨e,he⟩ := hE L hL
    have heL := (Finset.mem_inter.mp he).1
    let R := H.filter fun M => e ∈ M
    have hR := S.long_at_point_card_le_seven R e (fun M hM => hS M (Finset.mem_filter.mp hM).1)
      (fun M hM => (Finset.mem_filter.mp hM).2) (fun M hM => h3 M (Finset.mem_filter.mp hM).1)
    have hd := tr.oneExterior_line_degree_le H hS hE L hL e heL (hUniq hOne he)
    change (lineNeighbours H L).card ≤ R.card - 1 + 2 * (L.card - 1) at hd
    exact ⟨L,hL,by omega⟩
  · obtain ⟨Q,hQ,hOne⟩ := hSingle
    obtain ⟨e,he⟩ := hE Q hQ
    obtain ⟨heQ,heE⟩ := Finset.mem_inter.mp he
    let R := H.filter fun L => e ∈ L
    let M := (R.erase Q).filter fun L => 2 ≤ (L ∩ tr.outside).card
    let W := (Finset.univ : Finset Point).erase e
    have hQR : Q ∈ R := Finset.mem_filter.mpr ⟨hQ,heQ⟩
    have hCount : Q.card = 4 := by
      have hU := h4 Q hQ
      have hL := h3 Q hQ
      have hn : Q.card ≠ 3 := fun h => hTri ⟨Q,hQ,hOne,h⟩
      omega
    have hSum := S.contact_sum_le R e W (fun L hL => hS L (Finset.mem_filter.mp hL).1)
      (fun L hL => (Finset.mem_filter.mp hL).2) (by simp [W])
    have hW : W.card = 14 := by simp [W]
    have hInter (L : Line) : L ∩ W = L.erase e := by ext x; simp [W,and_comm]
    rw [← Finset.sum_erase_add _ _ hQR,hInter Q,Finset.card_erase_of_mem heQ,hCount,hW] at hSum
    have hM : M.card ≤ 2 := tr.multiOutside_at_row_le_two M e
      (fun L hL => hS L (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hL).1)).1)
      (fun L hL => (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hL).1)).2) heE
      (fun L hL => (Finset.mem_filter.mp hL).2)
    have hSpend : 3 * (R.erase Q).card ≤ (∑ L ∈ R.erase Q, (L ∩ W).card) + M.card := by
      have hB (L : Line) (hL : L ∈ R.erase Q) : 3 ≤ (L ∩ W).card + (if L ∈ M then 1 else 0) := by
        obtain ⟨hLH,heL⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hL)
        rw [hInter L,Finset.card_erase_of_mem heL]
        by_cases hLM : L ∈ M
        · simp only [hLM,ite_true]; have := h3 L hLH; omega
        · simp only [hLM,ite_false]
          have hOneL : (L ∩ tr.outside).card = 1 := by
            have hPos := Finset.card_pos.mpr (hE L hLH)
            have hn : ¬ 2 ≤ (L ∩ tr.outside).card := fun h => hLM (Finset.mem_filter.mpr ⟨hL,h⟩)
            omega
          have hn : L.card ≠ 3 := fun h => hTri ⟨L,hLH,hOneL,h⟩
          have hLl := h3 L hLH
          omega
      calc
        _ = ∑ _ ∈ R.erase Q, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ L ∈ R.erase Q, ((L ∩ W).card + if L ∈ M then 1 else 0) := Finset.sum_le_sum hB
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          have hh : (R.erase Q).filter (fun L => L ∈ M) = M := by ext L; simp [M]
          simp [hh]
    rw [Finset.card_erase_of_mem hQR] at hSpend
    have hR : R.card - 1 ≤ 4 := by omega
    have hd := tr.oneExterior_line_degree_le H hS hE Q hQ e heQ (hUniq hOne he)
    change (lineNeighbours H Q).card ≤ R.card - 1 + 2 * (Q.card - 1) at hd
    exact ⟨Q,hQ,by omega⟩

/-- A proper monochromatic reserve family is preserved in the complete
ordinary exterior colouring. It may be empty. -/
public theorem ordinary_colour_exterior {α : Type*} [DecidableEq α]
    (P : Finset α) (hP : P.card = 12) (reserved : α) (hRP : reserved ∈ P)
    (R : Finset Line) (hR : R ⊆ tr.exteriorCoreFamily)
    (hMono : ∀ L M, L ∈ R → M ∈ R → L ≠ M → Disjoint L M) :
    ∃ f : Line → α, ProperOn tr.exteriorCoreFamily f ∧
      (∀ L ∈ tr.exteriorCoreFamily, f L ∈ P) ∧ ∀ L ∈ R, f L = reserved := by
  classical
  let r : Unit ↪ α := ⟨fun _ => reserved, fun _ _ _ => Subsingleton.elim _ _⟩
  let U : Unit → Finset Line := fun _ => R
  let D := R ∪ tr.exteriorCoreLong
  let used := Finset.univ.map r
  have he : Finset.univ.biUnion U = R := by ext L; simp [U]
  have hU : used ⊆ P := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    exact hRP
  have hUsed1 : used.card = 1 := by simp [used]
  have hP11 : 11 ≤ (P \ used).card := by rw [Finset.card_sdiff_of_subset hU,hUsed1,hP]
  obtain ⟨base,hBase,hBaseP⟩ := tr.ordinary_precolour_longs (tr.exteriorCoreLong \ Finset.univ.biUnion U)
    Finset.sdiff_subset (P \ used) hP11
  obtain ⟨pre,hPre,hPreP,hFix⟩ := colour_with_fixed_fibres U tr.exteriorCoreLong P r
    (fun _ => hRP) (fun _ => hMono) (fun i j _ _ _ => Subsingleton.elim i j) base hBase hBaseP
  rw [he] at hPre hPreP
  have hD : D ⊆ tr.exteriorCoreFamily := Finset.union_subset hR (fun L hL => (tr.exteriorCoreLong_iff.mp hL).1)
  have hPair (i : Fin 3) : ((rowCentres D (tr.exteriorPoint i)).filter fun L => L.card = 2).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro L hL M hM
    have hOn (N : Line) (hN : N ∈ (rowCentres D (tr.exteriorPoint i)).filter fun L => L.card = 2) :
        N ∈ R ∧ tr.exteriorPoint i ∈ N := by
      obtain ⟨hRow,h2⟩ := Finset.mem_filter.mp hN
      obtain ⟨hND,hi⟩ := Finset.mem_filter.mp hRow
      rcases Finset.mem_union.mp hND with hR | hLong
      · exact ⟨hR,hi⟩
      · have h3 := (tr.exteriorCoreLong_iff.mp hLong).2
        omega
    by_contra hne
    exact Finset.disjoint_left.mp (hMono L M (hOn L hL).1 (hOn M hM).1 hne) (hOn L hL).2 (hOn M hM).2
  obtain ⟨f,hf,hfP,hKeep⟩ := tr.complete_ordinary_exterior P hP D hD Finset.subset_union_right pre hPre hPreP hPair
  exact ⟨f,hf,hfP,fun L hL => (hKeep L (Finset.mem_union_left _ hL)).trans (hFix () L hL)⟩

end EFLF3.Triangle
