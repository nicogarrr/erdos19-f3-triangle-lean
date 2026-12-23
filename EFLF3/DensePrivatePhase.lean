module

public import EFLF3.PrivateCoreGeometry
public import EFLF3.DenseReservations
public import EFLF3.DenseExteriorHall
import Mathlib.Tactic

namespace EFLF3

/-- Properness for a finite set of already coloured lines. -/
@[expose] public def ProperOn {α : Type*} (D : Finset Line) (colour : Line → α) : Prop :=
  ∀ L ∈ D, ∀ M ∈ D, L ≠ M → (L ∩ M).Nonempty → colour L ≠ colour M

/-- A line may use a colour from the palette if it is not already used on an
intersecting line of the current partial colouring. -/
@[expose] public def remainingColours {α : Type*} [DecidableEq α]
    (P : Finset α) (D : Finset Line) (colour : Line → α) (L : Line) : Finset α :=
  P \ ((D.filter fun M => (L ∩ M).Nonempty).image colour)

namespace Triangle

variable {S : LinearSpace} (tr : Triangle S)

/-- A canonical dense representative is equivalent to the actual geometric
private triples, once the core classification supplies its relabelling. -/
@[expose] public noncomputable def denseGeometricEquiv (r : Fin 6) (p : CoreAction)
    (h : tr.privateCore = (denseRepresentative r).image (actCore p)) :
    denseRepresentative r ≃ tr.privateTriples :=
  Equiv.ofBijective (fun a : denseRepresentative r => tr.privateCoreEquiv
    ⟨actCore p a.val, h.symm ▸ Finset.mem_image_of_mem _ a.property⟩) (by
      constructor
      · intro a b he
        have he' := tr.privateCoreEquiv.injective he
        exact Subtype.ext (actCore_injective p (congrArg (fun v : tr.privateCore => v.val) he'))
      · intro L
        let a := tr.privateCoreEquiv.symm L
        have ha : a.val ∈ (denseRepresentative r).image (actCore p) := h ▸ a.property
        obtain ⟨b, hb, he⟩ := Finset.mem_image.mp ha
        refine ⟨⟨b, hb⟩, ?_⟩
        have he' : (⟨actCore p b, h.symm ▸ Finset.mem_image_of_mem _ hb⟩ : tr.privateCore) = a :=
          Subtype.ext he
        change tr.privateCoreEquiv ⟨actCore p b, _⟩ = L
        rw [he']
        exact tr.privateCoreEquiv.apply_symm_apply L)

@[simp] public theorem denseGeometricEquiv_apply_val (r : Fin 6) (p : CoreAction)
    (h : tr.privateCore = (denseRepresentative r).image (actCore p)) (a : denseRepresentative r) :
    (tr.denseGeometricEquiv r p h a).val = tr.coreLine (actCore p a.val) := rfl

public theorem denseGeometricEquiv_inter_iff (r : Fin 6) (p : CoreAction)
    (h : tr.privateCore = (denseRepresentative r).image (actCore p)) (a b : denseRepresentative r) :
    ((tr.denseGeometricEquiv r p h a).val ∩ (tr.denseGeometricEquiv r p h b).val).Nonempty ↔
      coreMeet a.val b.val := by
  rw [tr.denseGeometricEquiv_apply_val, tr.denseGeometricEquiv_apply_val,
    tr.coreLine_inter_nonempty_iff, actCore_preserves_meet]

/-- Geometric realisation of the private list-colouring phase for every dense
core. The list sizes refer to the explicitly labelled canonical form. -/
public theorem denseGeometricLists {α : Type*} [DecidableEq α] (enc : α ↪ ℤ)
    (r : Fin 6) (p : CoreAction) (h : tr.privateCore = (denseRepresentative r).image (actCore p))
    (L : tr.privateTriples → Finset α)
    (hL : ∀ a : denseRepresentative r, denseListSize r a.val ≤ (L (tr.denseGeometricEquiv r p h a)).card) :
    HasListColouring (fun a b : tr.privateTriples => a ≠ b ∧ (a.val ∩ b.val).Nonempty) L := by
  let e := tr.denseGeometricEquiv r p h
  obtain ⟨c, hc, hp⟩ := chooseDenseLists enc r (fun a => L (e a)) hL
  refine ⟨fun a => c (e.symm a), ?_, ?_⟩
  · intro a
    simpa only [e.apply_symm_apply] using hc (e.symm a)
  · intro a b hab
    apply hp
    constructor
    · exact fun he => hab.1 (e.symm.injective he)
    · apply (tr.denseGeometricEquiv_inter_iff r p h (e.symm a) (e.symm b)).mp
      change ((e (e.symm a)).val ∩ (e (e.symm b)).val).Nonempty
      simpa only [e.apply_symm_apply] using hab.2

/-- Finish the dense private colouring while keeping the existing colours on
`D`. To apply it, the exterior phase needs to prove the numerical list bounds
for the colours still available by that point. -/
public theorem extend_dense_private_colour {α : Type*} [DecidableEq α] (enc : α ↪ ℤ)
    (r : Fin 6) (p : CoreAction) (h : tr.privateCore = (denseRepresentative r).image (actCore p))
    (P : Finset α) (D : Finset Line) (pre : Line → α) (hpre : ProperOn D pre)
    (hDis : Disjoint D tr.privateTriples)
    (hL : ∀ a : denseRepresentative r, denseListSize r a.val ≤
      (remainingColours P D pre (tr.denseGeometricEquiv r p h a).val).card) :
    ∃ f : Line → α, ProperOn (D ∪ tr.privateTriples) f ∧
      (∀ L ∈ D, f L = pre L) ∧ (∀ L ∈ tr.privateTriples, f L ∈ P) := by
  classical
  let A : tr.privateTriples → Finset α := fun L => remainingColours P D pre L.val
  obtain ⟨c, hc, hp⟩ := tr.denseGeometricLists enc r p h A hL
  let f : Line → α := fun L => if hl : L ∈ tr.privateTriples then c ⟨L, hl⟩ else pre L
  have hD (L : Line) (hL : L ∈ D) : L ∉ tr.privateTriples := Finset.disjoint_left.mp hDis hL
  have hpc (L M : Line) (hL : L ∈ tr.privateTriples) (hM : M ∈ D) (hint : (L ∩ M).Nonempty) :
      c ⟨L,hL⟩ ≠ pre M := by
    intro he
    have hm : pre M ∈ (D.filter fun N => (L ∩ N).Nonempty).image pre :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hM, hint⟩)
    exact (Finset.mem_sdiff.mp (hc ⟨L,hL⟩)).2 (he.symm ▸ hm)
  have hFD (L : Line) (hL : L ∈ D) : f L = pre L := by
    unfold f
    split
    · rename_i hpL
      exact (hD L hL hpL).elim
    · rfl
  have hFP (L : Line) (hL : L ∈ tr.privateTriples) : f L = c ⟨L,hL⟩ := by
    unfold f
    split
    · rfl
    · rename_i hpL
      exact (hpL hL).elim
  refine ⟨f, ?_, hFD, ?_⟩
  · intro L hL M hM hne hint
    rcases Finset.mem_union.mp hL with hL | hL <;> rcases Finset.mem_union.mp hM with hM | hM
    · rw [hFD L hL, hFD M hM]
      exact hpre L hL M hM hne hint
    · rw [hFD L hL, hFP M hM]
      exact (hpc M L hM hL (by simpa [Finset.inter_comm] using hint)).symm
    · rw [hFP L hL, hFD M hM]
      exact hpc L M hL hM hint
    · rw [hFP L hL, hFP M hM]
      exact hp ⟨L,hL⟩ ⟨M,hM⟩ ⟨fun he => hne (congrArg Subtype.val he), hint⟩
  · intro L hL
    rw [hFP L hL]
    exact (Finset.mem_sdiff.mp (hc ⟨L,hL⟩)).1

end Triangle
end EFLF3
