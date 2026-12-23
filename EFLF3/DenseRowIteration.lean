module

public import EFLF3.DenseRowHallModel
import Mathlib.Tactic

namespace EFLF3.Triangle

variable {S : LinearSpace} (tr : Triangle S)

/-- All lines from a fresh leaf to an exterior row; the old long-line stage
ensures that these lines are genuine pairs. -/
@[expose] public noncomputable def freshLines (D : Finset Line) (i : Fin 3) : Finset Line :=
  (Finset.univ : Finset (tr.rowFresh D (tr.exteriorPoint i))).image fun x => tr.rowLine x.val i

public theorem freshLine_spec (D : Finset Line) (hLong : tr.exteriorCoreLong ⊆ D)
    (i : Fin 3) (x : tr.rowFresh D (tr.exteriorPoint i)) :
    tr.rowLine x.val i ∈ tr.exteriorCoreFamily ∧ tr.rowLine x.val i ∉ D ∧
      tr.rowLine x.val i = {x.val, tr.exteriorPoint i} := by
  obtain ⟨hxI,hxNot⟩ := Finset.mem_sdiff.mp x.property
  have hxE := tr.mem_interior.mp hxI
  obtain ⟨hS,hxL,hpL⟩ := tr.rowLine_spec hxE i
  let L := tr.rowLine x.val i
  let p := tr.exteriorPoint i
  have hFam : L ∈ tr.exteriorCoreFamily := tr.mem_exteriorCoreFamily.mpr
    ⟨hS,⟨p,Finset.mem_inter.mpr ⟨hpL,tr.exteriorPoint_mem i⟩⟩,⟨x.val,Finset.mem_inter.mpr ⟨hxL,hxI⟩⟩⟩
  have hNot : L ∉ D := by
    intro hDL
    exact hxNot (Finset.mem_biUnion.mpr ⟨L,Finset.mem_filter.mpr ⟨hDL,hpL⟩,Finset.mem_inter.mpr ⟨hxL,hxI⟩⟩)
  have h2 : L.card = 2 := by
    have hlen : 2 ≤ L.card := S.line_card_min hS
    have hn : ¬ 3 ≤ L.card := fun h => hNot (hLong ((tr.exteriorCoreLong_iff).mpr ⟨hFam,h⟩))
    omega
  have hxp : x.val ≠ p := fun h => hxE (h.symm ▸ tr.exteriorPoint_mem i)
  have he : ({x.val,p} : Line) = L := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hxL
      · obtain rfl := Finset.mem_singleton.mp hq
        exact hpL
    · rw [h2, Finset.card_pair hxp]
  exact ⟨hFam,hNot,he.symm⟩

public theorem mem_freshLines (D : Finset Line) (i : Fin 3) (L : Line) : L ∈ tr.freshLines D i ↔
    ∃ x : tr.rowFresh D (tr.exteriorPoint i), tr.rowLine x.val i = L := by
  simp [freshLines]

public theorem freshLines_sub_exteriorCore (D : Finset Line) (hLong : tr.exteriorCoreLong ⊆ D) (i : Fin 3) :
    tr.freshLines D i ⊆ tr.exteriorCoreFamily := by
  intro L hL
  obtain ⟨x,rfl⟩ := (tr.mem_freshLines D i L).mp hL
  exact (tr.freshLine_spec D hLong i x).1

public theorem freshLines_not_at_other_rows (D : Finset Line) (hLong : tr.exteriorCoreLong ⊆ D)
    (i j : Fin 3) (hij : i ≠ j) (L : Line) (hL : L ∈ tr.freshLines D i) : tr.exteriorPoint j ∉ L := by
  obtain ⟨x,rfl⟩ := (tr.mem_freshLines D i L).mp hL
  rw [(tr.freshLine_spec D hLong i x).2.2]
  intro ha
  rcases Finset.mem_insert.mp ha with h | h
  · exact tr.mem_interior.mp (Finset.mem_sdiff.mp x.property).1 (h ▸ tr.exteriorPoint_mem j)
  · exact hij (tr.exteriorPoint_injective (Finset.mem_singleton.mp h).symm)

/-- A row is filled after adding its fresh genuine pairs. -/
public theorem fill_row_coverage (D : Finset Line) (hD : D ⊆ tr.exteriorCoreFamily) (i : Fin 3) (L : Line)
    (hL : L ∈ tr.exteriorCoreFamily) (hpL : tr.exteriorPoint i ∈ L) :
    L ∈ D ∪ tr.freshLines D i := by
  classical
  by_cases hDL : L ∈ D
  · exact Finset.mem_union_left _ hDL
  · apply Finset.mem_union_right
    obtain ⟨hS,_,hI⟩ := tr.mem_exteriorCoreFamily.mp hL
    obtain ⟨x,hx⟩ := hI
    obtain ⟨hxL,hxI⟩ := Finset.mem_inter.mp hx
    have hxE := tr.mem_interior.mp hxI
    have hxp : x ≠ tr.exteriorPoint i := fun h => hxE (h.symm ▸ tr.exteriorPoint_mem i)
    have hxF : x ∈ tr.rowFresh D (tr.exteriorPoint i) := by
      refine Finset.mem_sdiff.mpr ⟨hxI,?_⟩
      intro hxS
      obtain ⟨M,hM,hm⟩ := Finset.mem_biUnion.mp hxS
      obtain ⟨hDM,hpM⟩ := Finset.mem_filter.mp hM
      have he := S.pair_unique hxp hS (tr.mem_exteriorCoreFamily.mp (hD hDM)).1
        hxL hpL (Finset.mem_inter.mp hm).1 hpM
      exact hDL (he.symm ▸ hDM)
    have hs := tr.rowLine_spec hxE i
    exact (tr.mem_freshLines D i L).mpr ⟨⟨x,hxF⟩, S.pair_unique hxp hs.1 hS hs.2.1 hs.2.2 hxL hpL⟩


public theorem extend_row_from_lists {α : Type*} [DecidableEq α] (P : Finset α)
    (D : Finset Line) (hLong : tr.exteriorCoreLong ⊆ D)
    (pre : Line → α) (hProper : ProperOn D pre) (hPre : ∀ L ∈ D, pre L ∈ P)
    (i : Fin 3) (hLists : ∃ a : tr.rowFresh D (tr.exteriorPoint i) → α, Function.Injective a ∧
      ∀ x, a x ∈ tr.rowLists P D pre (tr.exteriorPoint i) x) :
    ∃ f : Line → α, ProperOn (D ∪ tr.freshLines D i) f ∧
      (∀ L ∈ D ∪ tr.freshLines D i, f L ∈ P) ∧ ∀ L ∈ D, f L = pre L := by
  classical
  let p := tr.exteriorPoint i
  obtain ⟨a,ha,hList⟩ := hLists
  have hExists (L : tr.freshLines D i) : ∃ x : tr.rowFresh D p, tr.rowLine x.val i = L.val :=
    (tr.mem_freshLines D i L.val).mp L.property
  choose leaf hLeaf using hExists
  let f : Line → α := fun L => if h : L ∈ tr.freshLines D i then a (leaf ⟨L,h⟩) else pre L
  have hOld (L) (hL : L ∈ D) : f L = pre L := by
    apply dite_eq_right
    intro hm
    obtain ⟨x,rfl⟩ := (tr.mem_freshLines D i L).mp hm
    exact (tr.freshLine_spec D hLong i x).2.1 hL
  have hNew (L) (hL : L ∈ tr.freshLines D i) : f L = a (leaf ⟨L,hL⟩) := dite_eq_left hL
  have hNewP (x : tr.rowFresh D p) : a x ∈ P :=
    Finset.sdiff_subset (Finset.sdiff_subset (hList x))
  have hAvoid (L M) (hL : L ∈ D) (hM : M ∈ tr.freshLines D i) (hI : (L ∩ M).Nonempty) : f L ≠ f M := by
    rw [hOld L hL, hNew M hM]
    intro he
    let x := leaf ⟨M,hM⟩
    change pre L = a x at he
    have hPairM : M = {x.val,p} := (hLeaf ⟨M,hM⟩).symm.trans (tr.freshLine_spec D hLong i x).2.2
    obtain ⟨q,hq⟩ := hI
    obtain ⟨hqL,hqM⟩ := Finset.mem_inter.mp hq
    rw [hPairM] at hqM
    obtain hqx | hqp := Finset.mem_insert.mp hqM
    · have hBad : a x ∈ (D.filter fun K => x.val ∈ K).image pre :=
        Finset.mem_image.mpr ⟨L,Finset.mem_filter.mpr ⟨hL,hqx ▸ hqL⟩,he⟩
      exact (Finset.mem_sdiff.mp (hList x)).2 hBad
    · have hBad : a x ∈ (rowCentres D p).image pre :=
        Finset.mem_image.mpr ⟨L,Finset.mem_filter.mpr ⟨hL,Finset.mem_singleton.mp hqp ▸ hqL⟩,he⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hList x)).1).2 hBad
  refine ⟨f, ?_, ?_, hOld⟩
  · intro L hL M hM hNE hI
    rcases Finset.mem_union.mp hL with hLO | hLN <;> rcases Finset.mem_union.mp hM with hMO | hMN
    · rw [hOld L hLO, hOld M hMO]
      exact hProper L hLO M hMO hNE hI
    · exact hAvoid L M hLO hMN hI
    · exact Ne.symm (hAvoid M L hMO hLN (Finset.inter_comm L M ▸ hI))
    · rw [hNew L hLN, hNew M hMN]
      intro he
      exact hNE ((hLeaf ⟨L,hLN⟩).symm.trans (ha he ▸ hLeaf ⟨M,hMN⟩))
  · intro L hL
    rcases Finset.mem_union.mp hL with hO | hN
    · rw [hOld L hO]; exact hPre L hO
    · rw [hNew L hN]; exact hNewP _


public theorem extend_dense_row {α : Type*} [DecidableEq α] (P : Finset α) (hP : P.card = 12)
    (D : Finset Line) (hD : D ⊆ tr.exteriorCoreFamily) (hLong : tr.exteriorCoreLong ⊆ D)
    (pre : Line → α) (hProper : ProperOn D pre) (hPre : ∀ L ∈ D, pre L ∈ P)
    (i : Fin 3) (hPair : ((rowCentres D (tr.exteriorPoint i)).filter fun L => L.card = 2).card ≤ 3)
    (hBig : tr.threeInteriorLines.card ≤ 1) :
    ∃ f : Line → α, ProperOn (D ∪ tr.freshLines D i) f ∧
      (∀ L ∈ D ∪ tr.freshLines D i, f L ∈ P) ∧ ∀ L ∈ D, f L = pre L :=
  tr.extend_row_from_lists P D hLong pre hProper hPre i
    (tr.dense_geometric_row_hall P D pre (tr.exteriorPoint i) (tr.exteriorPoint_mem i)
      hD hProper hPre hP hPair hBig)

private theorem other_row_unchanged (D : Finset Line) (hLong : tr.exteriorCoreLong ⊆ D)
    (i j : Fin 3) (hij : i ≠ j) :
    rowCentres (D ∪ tr.freshLines D i) (tr.exteriorPoint j) = rowCentres D (tr.exteriorPoint j) := by
  ext L
  simp only [rowCentres, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hOld | hNew,hL⟩
    · exact ⟨hOld,hL⟩
    · exact (tr.freshLines_not_at_other_rows D hLong i j hij L hNew hL).elim
  · rintro ⟨hOld,hL⟩
    exact ⟨Or.inl hOld,hL⟩

/-- The three geometric Hall steps extend the initial partial exterior
colouring while leaving all previously fixed colours unchanged. -/
public theorem complete_exterior_with_row_choice {α : Type*} [DecidableEq α]
    (P : Finset α) (k : ℕ) (D : Finset Line)
    (hD : D ⊆ tr.exteriorCoreFamily) (hLong : tr.exteriorCoreLong ⊆ D)
    (pre : Line → α) (hProper : ProperOn D pre) (hPre : ∀ L ∈ D, pre L ∈ P)
    (hPair : ∀ i : Fin 3, ((rowCentres D (tr.exteriorPoint i)).filter fun L => L.card = 2).card ≤ k)
    (hChoice : ∀ (F : Finset Line), F ⊆ tr.exteriorCoreFamily → ∀ (f : Line → α), ProperOn F f →
      (∀ L ∈ F, f L ∈ P) → ∀ i : Fin 3,
      ((rowCentres F (tr.exteriorPoint i)).filter fun L => L.card = 2).card ≤ k →
      ∃ a : tr.rowFresh F (tr.exteriorPoint i) → α, Function.Injective a ∧
        ∀ x, a x ∈ tr.rowLists P F f (tr.exteriorPoint i) x) :
    ∃ f : Line → α, ProperOn tr.exteriorCoreFamily f ∧
      (∀ L ∈ tr.exteriorCoreFamily, f L ∈ P) ∧ ∀ L ∈ D, f L = pre L := by
  classical
  let D₁ := D ∪ tr.freshLines D 0
  let D₂ := D₁ ∪ tr.freshLines D₁ 1
  let D₃ := D₂ ∪ tr.freshLines D₂ 2
  have h01 : D ⊆ D₁ := Finset.subset_union_left
  have h12 : D₁ ⊆ D₂ := Finset.subset_union_left
  have h23 : D₂ ⊆ D₃ := Finset.subset_union_left
  have hLong₁ := hLong.trans h01
  have hLong₂ := hLong₁.trans h12
  have hD₁ : D₁ ⊆ tr.exteriorCoreFamily := Finset.union_subset hD (tr.freshLines_sub_exteriorCore D hLong 0)
  have hD₂ : D₂ ⊆ tr.exteriorCoreFamily := Finset.union_subset hD₁ (tr.freshLines_sub_exteriorCore D₁ hLong₁ 1)
  have hD₃ : D₃ ⊆ tr.exteriorCoreFamily := Finset.union_subset hD₂ (tr.freshLines_sub_exteriorCore D₂ hLong₂ 2)
  obtain ⟨f₁,hf₁,hf₁P,hFix₁⟩ := tr.extend_row_from_lists P D hLong pre hProper hPre 0 (hChoice D hD pre hProper hPre 0 (hPair 0))
  have hPair₁ i (hi : (0 : Fin 3) ≠ i) :
      ((rowCentres D₁ (tr.exteriorPoint i)).filter fun L => L.card = 2).card ≤ k := by
    rw [tr.other_row_unchanged D hLong 0 i hi]
    exact hPair i
  obtain ⟨f₂,hf₂,hf₂P,hFix₂⟩ := tr.extend_row_from_lists P D₁ hLong₁ f₁ hf₁ hf₁P 1 (hChoice D₁ hD₁ f₁ hf₁ hf₁P 1 (hPair₁ 1 (by decide)))
  have hPair₂ : ((rowCentres D₂ (tr.exteriorPoint 2)).filter fun L => L.card = 2).card ≤ k := by
    rw [tr.other_row_unchanged D₁ hLong₁ 1 2 (by decide)]
    exact hPair₁ 2 (by decide)
  obtain ⟨f₃,hf₃,hf₃P,hFix₃⟩ := tr.extend_row_from_lists P D₂ hLong₂ f₂ hf₂ hf₂P 2 (hChoice D₂ hD₂ f₂ hf₂ hf₂P 2 hPair₂)
  have he : D₃ = tr.exteriorCoreFamily := by
    apply Finset.Subset.antisymm hD₃
    intro L hL
    obtain ⟨x,hx⟩ := (tr.mem_exteriorCoreFamily.mp hL).2.1
    obtain ⟨hxL,hxE⟩ := Finset.mem_inter.mp hx
    obtain ⟨i,hi⟩ := tr.exteriorLabel.surjective ⟨x,hxE⟩
    have hpEq : tr.exteriorPoint i = x := congrArg Subtype.val hi
    have hpL : tr.exteriorPoint i ∈ L := hpEq.symm ▸ hxL
    fin_cases i
    · exact h23 (h12 (tr.fill_row_coverage D hD 0 L hL hpL))
    · exact h23 (tr.fill_row_coverage D₁ hD₁ 1 L hL hpL)
    · exact tr.fill_row_coverage D₂ hD₂ 2 L hL hpL
  refine ⟨f₃, he ▸ hf₃, he ▸ hf₃P, ?_⟩
  intro L hL
  exact (hFix₃ L (h12 (h01 hL))).trans ((hFix₂ L (h01 hL)).trans (hFix₁ L hL))

public theorem complete_dense_exterior {α : Type*} [DecidableEq α]
    (P : Finset α) (hP : P.card = 12) (D : Finset Line)
    (hD : D ⊆ tr.exteriorCoreFamily) (hLong : tr.exteriorCoreLong ⊆ D)
    (pre : Line → α) (hProper : ProperOn D pre) (hPre : ∀ L ∈ D, pre L ∈ P)
    (hPair : ∀ i : Fin 3, ((rowCentres D (tr.exteriorPoint i)).filter fun L => L.card = 2).card ≤ 3)
    (hBig : tr.threeInteriorLines.card ≤ 1) :
    ∃ f : Line → α, ProperOn tr.exteriorCoreFamily f ∧
      (∀ L ∈ tr.exteriorCoreFamily, f L ∈ P) ∧ ∀ L ∈ D, f L = pre L :=
  tr.complete_exterior_with_row_choice P 3 D hD hLong pre hProper hPre hPair
    (fun F hF f hf hfP i hi => tr.dense_geometric_row_hall P F f (tr.exteriorPoint i)
      (tr.exteriorPoint_mem i) hF hf hfP hP hi hBig)

end EFLF3.Triangle
