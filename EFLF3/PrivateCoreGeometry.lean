module

public import EFLF3.Geometry
public import EFLF3.DenseCore
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace EFLF3.Triangle

variable {S : LinearSpace} (tr : Triangle S)

@[expose] public def privatePart (i : Fin 3) : Finset Point :=
  if i = 0 then tr.privateA else if i = 1 then tr.privateB else tr.privateC

public theorem card_privatePart (i : Fin 3) : (tr.privatePart i).card = 3 := by
  fin_cases i
  exacts [tr.card_privateA, tr.card_privateB, tr.card_privateC]

public theorem privatePart_disjoint (i j : Fin 3) (h : i ≠ j) :
    Disjoint (tr.privatePart i) (tr.privatePart j) := by
  have hAB : Disjoint tr.privateA tr.privateB := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hy).1)
  have hBC : Disjoint tr.privateB tr.privateC := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hy).1)
  have hCA : Disjoint tr.privateC tr.privateA := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hy).1)
  fin_cases i <;> fin_cases j
  exacts [False.elim (h rfl), hAB, hCA.symm, hAB.symm, False.elim (h rfl), hBC,
    hCA, hBC.symm, False.elim (h rfl)]

/-- Fix arbitrary labels on the three private parts of the triangle. -/
@[expose] public noncomputable def privateLabel (i : Fin 3) : Fin 3 ≃ tr.privatePart i :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, tr.card_privatePart])).symm

@[expose] public noncomputable def privatePoint (i x : Fin 3) : Point :=
  (tr.privateLabel i x).val

public theorem privatePoint_mem (i x : Fin 3) : tr.privatePoint i x ∈ tr.privatePart i :=
  (tr.privateLabel i x).property

public theorem privatePoint_eq_iff (i j x y : Fin 3) :
    tr.privatePoint i x = tr.privatePoint j y ↔ i = j ∧ x = y := by
  constructor
  · intro h
    have he : i = j := by
      by_contra hin
      exact Finset.disjoint_left.mp (tr.privatePart_disjoint i j hin) (tr.privatePoint_mem i x)
        (h.symm ▸ tr.privatePoint_mem j y)
    subst j
    exact ⟨rfl, (tr.privateLabel i).injective (Subtype.ext h)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Geometric line represented by a private transversal of labels. -/
@[expose] public noncomputable def coreLine (a : CoreTriple) : Line :=
  Finset.univ.image (fun i : Fin 3 => tr.privatePoint i (coord a i))

public theorem mem_coreLine {x : Point} {a : CoreTriple} :
    x ∈ tr.coreLine a ↔ ∃ i, tr.privatePoint i (coord a i) = x := by
  simp [coreLine]

public theorem point_mem_coreLine (a : CoreTriple) (i : Fin 3) :
    tr.privatePoint i (coord a i) ∈ tr.coreLine a := tr.mem_coreLine.mpr ⟨i, rfl⟩

public theorem card_coreLine (a : CoreTriple) : (tr.coreLine a).card = 3 := by
  unfold coreLine
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact ((tr.privatePoint_eq_iff i j ..).mp h).1

public theorem coreLine_injective : Function.Injective tr.coreLine := by
  intro a b heq
  have h (i : Fin 3) : coord a i = coord b i := by
    have hm : tr.privatePoint i (coord a i) ∈ tr.coreLine b := heq ▸ tr.point_mem_coreLine a i
    obtain ⟨j, hj⟩ := tr.mem_coreLine.mp hm
    obtain ⟨rfl, hj'⟩ := (tr.privatePoint_eq_iff j i ..).mp hj
    exact hj'.symm
  exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

/-- Geometric intersection is exactly agreement in one of the three coordinates. -/
public theorem coreLine_inter_nonempty_iff (a b : CoreTriple) :
    (tr.coreLine a ∩ tr.coreLine b).Nonempty ↔ coreMeet a b := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := tr.mem_coreLine.mp (Finset.mem_inter.mp hx).1
    obtain ⟨j, hj⟩ := tr.mem_coreLine.mp (Finset.mem_inter.mp hx).2
    obtain ⟨rfl, h⟩ := (tr.privatePoint_eq_iff i j ..).mp (hi.trans hj.symm)
    fin_cases i
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  · have h (i : Fin 3) (he : coord a i = coord b i) : (tr.coreLine a ∩ tr.coreLine b).Nonempty :=
      ⟨tr.privatePoint i (coord a i), Finset.mem_inter.mpr ⟨tr.point_mem_coreLine a i,
        tr.mem_coreLine.mpr ⟨i, congrArg (tr.privatePoint i) he.symm⟩⟩⟩
    rintro (ha | hb | hc)
    exacts [h 0 ha, h 1 hb, h 2 hc]

public theorem exists_coreLine (L : Line) (hL : L ∈ tr.privateTriples) : ∃ a, tr.coreLine a = L := by
  classical
  obtain ⟨_, hcard, ha, hb, hc⟩ := tr.mem_privateTriples.mp hL
  have h (i : Fin 3) : (L ∩ tr.privatePart i).Nonempty := by
    fin_cases i
    exacts [ha, hb, hc]
  have hval (i : Fin 3) : ∃ y, tr.privatePoint i y ∈ L := by
    obtain ⟨x, hx⟩ := h i
    obtain ⟨hxL, hxi⟩ := Finset.mem_inter.mp hx
    let y := (tr.privateLabel i).symm ⟨x, hxi⟩
    refine ⟨y, ?_⟩
    have he : tr.privateLabel i y = ⟨x, hxi⟩ := Equiv.apply_symm_apply ..
    change (tr.privateLabel i y).val ∈ L
    rw [he]
    exact hxL
  choose f hf using hval
  let a : CoreTriple := (f 0, f 1, f 2)
  have he (i : Fin 3) : coord a i = f i := by
    fin_cases i <;> rfl
  refine ⟨a, Finset.eq_of_subset_of_card_le ?_ (by simp [hcard, tr.card_coreLine])⟩
  intro x hx
  obtain ⟨i, rfl⟩ := tr.mem_coreLine.mp hx
  rw [he]
  exact hf i

/-- The partial Latin square of private triples, in the chosen labels. -/
@[expose] public noncomputable def privateCore : Finset CoreTriple :=
  Finset.univ.filter fun a => tr.coreLine a ∈ tr.privateTriples

@[simp] public theorem mem_privateCore {a : CoreTriple} :
    a ∈ tr.privateCore ↔ tr.coreLine a ∈ tr.privateTriples := by simp [privateCore]

/-- The geometric line and its three labels give equivalent finite types. -/
@[expose] public noncomputable def privateCoreEquiv : tr.privateCore ≃ tr.privateTriples :=
  Equiv.ofBijective (fun a : tr.privateCore => ⟨tr.coreLine a.val, tr.mem_privateCore.mp a.property⟩)
    ⟨fun a b h => Subtype.ext (tr.coreLine_injective (congrArg Subtype.val h)), by
      intro L
      obtain ⟨a, h⟩ := tr.exists_coreLine L.val L.property
      exact ⟨⟨a, tr.mem_privateCore.mpr (h.symm ▸ L.property)⟩, Subtype.ext h⟩⟩

@[simp] public theorem privateCoreEquiv_apply (a : tr.privateCore) :
    (tr.privateCoreEquiv a).val = tr.coreLine a.val := rfl

@[simp] public theorem card_privateCore : tr.privateCore.card = tr.T := by
  simpa only [Fintype.card_coe, T] using Fintype.card_congr tr.privateCoreEquiv

public theorem privateCore_valid : ValidPrivateCore tr.privateCore := by
  intro a ha b hb hab
  have hLineA : tr.coreLine a ∈ S.lines := (tr.mem_privateTriples.mp (tr.mem_privateCore.mp ha)).1
  have hLineB : tr.coreLine b ∈ S.lines := (tr.mem_privateTriples.mp (tr.mem_privateCore.mp hb)).1
  have contra (i j : Fin 3) (hij : i ≠ j) (hi : coord a i = coord b i) (hj : coord a j = coord b j) : False := by
    have hp : tr.privatePoint i (coord a i) ≠ tr.privatePoint j (coord a j) :=
      fun h => hij ((tr.privatePoint_eq_iff i j ..).mp h).1
    have hm (i : Fin 3) (he : coord a i = coord b i) :
        tr.privatePoint i (coord a i) ∈ tr.coreLine b := he.symm ▸ tr.point_mem_coreLine b i
    have hLine := S.pair_unique hp hLineA hLineB (tr.point_mem_coreLine a i) (tr.point_mem_coreLine a j)
      (hm i hi) (hm j hj)
    exact hab (tr.coreLine_injective hLine)
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : a.1 = b.1
    · exact Or.inr (fun h' => contra 0 1 (by decide) h h')
    · exact Or.inl h
  · by_cases h : a.1 = b.1
    · exact Or.inr (fun h' => contra 0 2 (by decide) h h')
    · exact Or.inl h
  · by_cases h : a.2.1 = b.2.1
    · exact Or.inr (fun h' => contra 1 2 (by decide) h h')
    · exact Or.inl h

public theorem classify_privateCore (h : 7 ≤ tr.T) :
    ∃ r : Fin 6, ∃ p : CoreAction, tr.privateCore = (denseRepresentative r).image (actCore p) :=
  classify_dense_core _ tr.privateCore_valid (tr.card_privateCore.symm ▸ h)

end EFLF3.Triangle
