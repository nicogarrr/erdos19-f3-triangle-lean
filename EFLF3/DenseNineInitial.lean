module

public import EFLF3.DenseNineLists
import Mathlib.Tactic

namespace EFLF3.Triangle

variable {S : LinearSpace} (tr : Triangle S)

/-- Long lines that meet both the exterior and the interior. Purely exterior
lines are coloured separately in the anchor palette. -/
@[expose] public def exteriorCoreLong : Finset Line :=
  tr.exteriorLongLines.filter fun L => (L \ tr.outside).Nonempty

/-- The eligible prescriptions for a reserve, with one row per private part. -/
@[expose] public noncomputable def nineReserveTags (p : CoreAction) : Finset (Fin 3 × Fin 3) := by
  classical
  exact Finset.univ.filter fun t => tr.allRowsSeparate (tr.privatePoint t.2 (reserveLabel p t.1 t.2))

public theorem mem_nineReserveTags (p : CoreAction) (t : Fin 3 × Fin 3) :
    t ∈ tr.nineReserveTags p ↔ tr.allRowsSeparate (tr.privatePoint t.2 (reserveLabel p t.1 t.2)) := by
  simp [nineReserveTags]

@[expose] public noncomputable def nineReserveFamily (p : CoreAction) : Finset Line :=
  (tr.nineReserveTags p).image fun t => tr.nineReserveLine p t.1 t.2

public theorem nineReserve_spec (p : CoreAction) (r i : Fin 3) :
    tr.nineReserveLine p r i ∈ S.lines ∧
    tr.privatePoint i (reserveLabel p r i) ∈ tr.nineReserveLine p r i ∧
    tr.exteriorPoint i ∈ tr.nineReserveLine p r i := by
  have hn : tr.privatePoint i (reserveLabel p r i) ∉ tr.outside :=
    Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i)
      (tr.privatePart_subset_anchorAt i (tr.privatePoint_mem i _))
  exact tr.rowLine_spec hn i

/-- Each exterior row receives at most three fixed lines, hence at most
three fixed genuine pairs. -/
public theorem nineReserve_row_bound (p : CoreAction) (i : Fin 3) :
    ((tr.nineReserveFamily p).filter fun L => tr.exteriorPoint i ∈ L).card ≤ 3 := by
  classical
  have hs : ((tr.nineReserveFamily p).filter fun L => tr.exteriorPoint i ∈ L) ⊆
      Finset.univ.image (fun r : Fin 3 => tr.nineReserveLine p r i) := by
    intro L hL
    obtain ⟨hR,hLp⟩ := Finset.mem_filter.mp hL
    obtain ⟨⟨r,j⟩,hTag,rfl⟩ := Finset.mem_image.mp hR
    have hElig := (tr.mem_nineReserveTags p (r,j)).mp hTag
    have hn : tr.privatePoint j (reserveLabel p r j) ∉ tr.outside :=
      Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside j)
        (tr.privatePart_subset_anchorAt j (tr.privatePoint_mem j _))
    have hij := tr.exteriorPoint_injective
      (tr.rowLine_exterior_unique hn hElig j hLp (tr.exteriorPoint_mem i))
    subst j
    exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))

set_option maxHeartbeats 1200000 in
/-- Complete the first exterior stage for `T=9`: simultaneous valid reserves
and a proper colouring on every remaining long line touching the interior.
Only the unfixed genuine pairs remain before the exterior phase is complete. -/
public theorem nine_initial_exterior_colour {α : Type*} [DecidableEq α]
    (hT : tr.T = 9) (p : CoreAction) (P : Finset α) (hP : P.card = 12)
    (reserveColour : Fin 3 ↪ α) (hResP : ∀ r, reserveColour r ∈ P) :
    ∃ f : Line → α, ProperOn (tr.nineReserveFamily p ∪ tr.exteriorCoreLong) f ∧
      (∀ L ∈ tr.nineReserveFamily p ∪ tr.exteriorCoreLong, f L ∈ P) ∧
      ∀ r i, tr.allRowsSeparate (tr.privatePoint i (reserveLabel p r i)) →
        f (tr.nineReserveLine p r i) = reserveColour r := by
  classical
  let R := tr.nineReserveFamily p
  let F := tr.exteriorCoreLong \ R
  let used := Finset.univ.map reserveColour
  have hUsed : used ⊆ P := by
    intro c hc
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hc
    exact hResP r
  have hUsed3 : used.card = 3 := by simp [used]
  have hPal9 : (P \ used).card = 9 := by rw [Finset.card_sdiff_of_subset hUsed, hUsed3, hP]
  have hF : F ⊆ tr.exteriorLongLines :=
    Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  obtain ⟨base,hbase,hbaseP⟩ := tr.nine_precolour_longs hT F hF (P \ used) (by omega)
  have hex (L : R) : ∃ t ∈ tr.nineReserveTags p, tr.nineReserveLine p t.1 t.2 = L.val :=
    Finset.mem_image.mp L.property
  choose tag hTag hLine using hex
  let f : Line → α := fun L => if h : L ∈ R then reserveColour (tag ⟨L,h⟩).1 else base L
  have hF' (L) (hL : L ∈ F) : f L = base L := by
    unfold f
    split
    · rename_i h
      exact ((Finset.mem_sdiff.mp hL).2 h).elim
    · rfl
  have hR' (L) (hL : L ∈ R) : f L = reserveColour (tag ⟨L,hL⟩).1 := by
    unfold f
    split
    · rfl
    · contradiction
  have hRcol (r i : Fin 3) (h : tr.allRowsSeparate (tr.privatePoint i (reserveLabel p r i))) :
      f (tr.nineReserveLine p r i) = reserveColour r := by
    have hm : tr.nineReserveLine p r i ∈ R := by
      change tr.nineReserveLine p r i ∈ (tr.nineReserveTags p).image
        (fun t : Fin 3 × Fin 3 => tr.nineReserveLine p t.1 t.2)
      exact Finset.mem_image.mpr ⟨(r,i), (tr.mem_nineReserveTags p (r,i)).mpr h, rfl⟩
    rw [hR' _ hm]
    have he : tr.nineReserveLine p (tag ⟨_,hm⟩).1 (tag ⟨_,hm⟩).2 = tr.nineReserveLine p r i :=
      hLine ⟨tr.nineReserveLine p r i,hm⟩
    have ht : tag ⟨tr.nineReserveLine p r i,hm⟩ = (r,i) := tr.nineReserve_injective hT p he
    rw [ht]
  have hCover : R ∪ tr.exteriorCoreLong = R ∪ F := by
    ext L
    simp only [Finset.mem_union, Finset.mem_sdiff, F]
    tauto
  change ∃ f : Line → α, ProperOn (R ∪ tr.exteriorCoreLong) f ∧
    (∀ L ∈ R ∪ tr.exteriorCoreLong, f L ∈ P) ∧ _
  rw [hCover]
  refine ⟨f, ?_, ?_, hRcol⟩
  · intro L hL M hM hne hI
    rcases Finset.mem_union.mp hL with hLR | hLF <;> rcases Finset.mem_union.mp hM with hMR | hMF
    · rw [hR' _ hLR, hR' _ hMR]
      intro he
      let t := tag ⟨L,hLR⟩
      let u := tag ⟨M,hMR⟩
      have hsame := reserveColour.injective he
      change t.1 = u.1 at hsame
      have htL : tr.nineReserveLine p t.1 t.2 = L := hLine ⟨L,hLR⟩
      have huM : tr.nineReserveLine p u.1 u.2 = M := hLine ⟨M,hMR⟩
      have hdif : t.2 ≠ u.2 := by
        intro he2
        have he : t = u := Prod.ext hsame he2
        exact hne (htL.symm.trans ((congrArg (fun w : Fin 3 × Fin 3 => tr.nineReserveLine p w.1 w.2) he).trans huM))
      have htl := (tr.mem_nineReserveTags p t).mp (hTag ⟨L,hLR⟩)
      have hur := (tr.mem_nineReserveTags p u).mp (hTag ⟨M,hMR⟩)
      have hdis := tr.nineReserve_disjoint_same_colour hT p t.1 t.2 u.2 hdif htl (hsame.symm ▸ hur)
      obtain ⟨x,hx⟩ := hI
      obtain ⟨hxL,hxM⟩ := Finset.mem_inter.mp hx
      have hu : x ∈ tr.nineReserveLine p t.1 u.2 := by
        rw [hsame, huM]
        exact hxM
      exact Finset.disjoint_left.mp hdis (htL.symm ▸ hxL) hu
    · rw [hR' _ hLR, hF' _ hMF]
      intro he
      exact (Finset.mem_sdiff.mp (hbaseP M hMF)).2
        (he ▸ Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    · rw [hF' _ hLF, hR' _ hMR]
      intro he
      exact (Finset.mem_sdiff.mp (hbaseP L hLF)).2
        (he.symm ▸ Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    · rw [hF' _ hLF, hF' _ hMF]
      exact hbase L hLF M hMF hne hI
  · intro L hL
    rcases Finset.mem_union.mp hL with hR | hF
    · rw [hR' _ hR]; exact hResP _
    · rw [hF' _ hF]; exact (Finset.mem_sdiff.mp (hbaseP L hF)).1

end EFLF3.Triangle
