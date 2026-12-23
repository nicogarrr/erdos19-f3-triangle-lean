module

public import EFLF3.DenseRowIteration
import Mathlib.Tactic

namespace EFLF3

/-- Add prescribed monochromatic fibres to a proper colouring of the remaining
lines, whose palette is disjoint from all reserved colours. -/
public theorem colour_with_fixed_fibres {ι α : Type*} [Fintype ι] [DecidableEq α]
    (R : ι → Finset Line) (F : Finset Line) (P : Finset α) (reserved : ι ↪ α)
    (hRP : ∀ i, reserved i ∈ P)
    (hMono : ∀ i L M, L ∈ R i → M ∈ R i → L ≠ M → Disjoint L M)
    (hTag : ∀ i j L, L ∈ R i → L ∈ R j → i = j)
    (base : Line → α) (hBase : ProperOn (F \ Finset.univ.biUnion R) base)
    (hBaseP : ∀ L ∈ F \ Finset.univ.biUnion R, base L ∈ P \ Finset.univ.map reserved) :
    ∃ f : Line → α, ProperOn (Finset.univ.biUnion R ∪ F) f ∧
      (∀ L ∈ Finset.univ.biUnion R ∪ F, f L ∈ P) ∧ ∀ i L, L ∈ R i → f L = reserved i := by
  classical
  let U := Finset.univ.biUnion R
  have hTagExists (L : U) : ∃ i, L.val ∈ R i := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp L.property
    exact ⟨i,hi⟩
  choose tag hInTag using hTagExists
  let f (L : Line) := if h : L ∈ U then reserved (tag ⟨L,h⟩) else base L
  have hFR (i L) (hL : L ∈ R i) : f L = reserved i := by
    have hU : L ∈ U := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hL⟩
    unfold f
    rw [dite_eq_left hU,hTag _ _ L (hInTag ⟨L,hU⟩) hL]
  have hFB (L) (hL : L ∈ F \ U) : f L = base L := dite_eq_right (Finset.mem_sdiff.mp hL).2
  have he : U ∪ F = U ∪ (F \ U) := by
    ext L
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  change ∃ f : Line → α, ProperOn (U ∪ F) f ∧ (∀ L ∈ U ∪ F, f L ∈ P) ∧ _
  rw [he]
  refine ⟨f, ?_, ?_,hFR⟩
  · intro L hL M hM hne hI
    rcases Finset.mem_union.mp hL with hLR | hLB <;> rcases Finset.mem_union.mp hM with hMR | hMB
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hLR
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hMR
      rw [hFR i L hi,hFR j M hj]
      intro hEq
      have hij := reserved.injective hEq
      obtain ⟨x,hx⟩ := hI
      exact Finset.disjoint_left.mp (hMono i L M hi (hij.symm ▸ hj) hne)
        (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hLR
      rw [hFR i L hi,hFB M hMB]
      intro hEq
      exact (Finset.mem_sdiff.mp (hBaseP M hMB)).2 (hEq ▸ Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hMR
      rw [hFB L hLB,hFR i M hi]
      intro hEq
      exact (Finset.mem_sdiff.mp (hBaseP L hLB)).2 (hEq.symm ▸ Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    · rw [hFB L hLB,hFB M hMB]
      exact hBase L hLB M hMB hne hI
  · intro L hL
    rcases Finset.mem_union.mp hL with hLR | hLB
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hLR
      rw [hFR i L hi]; exact hRP i
    · rw [hFB L hLB]; exact (Finset.mem_sdiff.mp (hBaseP L hLB)).1

end EFLF3
