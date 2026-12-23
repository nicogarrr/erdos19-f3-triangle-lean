module

public import EFLF3.DenseCoreLists
public import EFLF3.AlonTarsi
import Mathlib.Tactic

namespace EFLF3

private theorem coreColouring_of_indexed {ι α : Type*} [DecidableEq α]
    (F : Finset CoreTriple) (L : F → Finset α) (idx : ι → CoreTriple)
    (hmem : ∀ i, idx i ∈ F) (hcover : ∀ a ∈ F, ∃ i, idx i = a)
    (hcolour : HasListColouring (fun i j => idx i ≠ idx j ∧ coreMeet (idx i) (idx j))
      (fun i => L ⟨idx i, hmem i⟩)) : CoreListColouring F L := by
  classical
  obtain ⟨f, hf, hp⟩ := hcolour
  have hs (a : F) : ∃ i, idx i = a.val := hcover a.val a.property
  choose g hg using hs
  refine ⟨fun a => f (g a), ?_, ?_⟩
  · intro a
    have he : (⟨idx (g a), hmem (g a)⟩ : F) = a := Subtype.ext (hg a)
    simpa only [congrArg L he] using hf (g a)
  · intro a b hab
    apply hp
    rw [hg, hg]
    exact ⟨fun h => hab.1 (Subtype.ext h), hab.2⟩

private def index3 (i : Fin 7) : CoreTriple :=
  if i = 0 then (0,0,0) else if i = 1 then (0,2,2) else if i = 2 then (1,0,2)
  else if i = 3 then (1,1,1) else if i = 4 then (1,2,0) else if i = 5 then (2,0,1) else (2,1,0)

private theorem mem_index3 : ∀ i, index3 i ∈ denseRepresentative 3 := by decide +kernel
private theorem cover_index3 : ∀ a : CoreTriple, a ∈ denseRepresentative 3 →
    ∃ i, index3 i = a := by decide +kernel

private def edges3 : List (Fin 7 × Fin 7) :=
  [(0,1), (0,2), (0,4), (0,5), (0,6), (1,2), (1,4), (2,3), (2,4), (2,5),
    (3,4), (3,5), (3,6), (4,6), (5,6)]

private theorem edges3_covers : ∀ i j, index3 i ≠ index3 j ∧ coreMeet (index3 i) (index3 j) →
    (i,j) ∈ edges3 ∨ (j,i) ∈ edges3 := by
  have h : ∀ i j, index3 i ≠ index3 j ∧ coreMeet (index3 i) (index3 j) →
      edges3.contains (i,j) = true ∨ edges3.contains (j,i) = true := by decide +kernel
  simpa only [List.contains_iff_mem] using h

private def exp3 (i : Fin 7) : ℕ := if i = 0 then 3 else 2

private noncomputable def fexp3 : Fin 7 →₀ ℕ := Finsupp.equivFunOnFinite.symm exp3

private theorem exp3_p (i : Fin 7) : fexp3 i = exp3 i := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply exp3) i

private theorem exp3_degree : fexp3.degree = edges3.length := by
  rw [Finsupp.degree_eq_sum]
  simp only [exp3_p]
  decide +kernel

private theorem coef3 : (conflictPolynomial edges3).coeff fexp3 = 2 := by
  rw [← conflictCoefficient_eq_coeff]
  have he : (fexp3 : Fin 7 → ℕ) = exp3 := funext exp3_p
  rw [he]
  decide +kernel

/-- The `2664705` core is list-colourable if its first triple has four
available colours and all other triples have three. The signed coefficient
of the exponent vector `(3,2,2,2,2,2,2)` is `+2`. -/
public theorem dense3_chooseBoosted {α : Type*} [DecidableEq α] (enc : α ↪ ℤ)
    (L : (denseRepresentative 3) → Finset α)
    (hL : ∀ x, 3 ≤ (L x).card)
    (hboost : ∀ x : denseRepresentative 3, x.val = (0,0,0) → 4 ≤ (L x).card) :
    CoreListColouring (denseRepresentative 3) L := by
  apply coreColouring_of_indexed _ L index3 mem_index3 cover_index3
  apply listColouring_of_coeff _ edges3 edges3_covers fexp3 exp3_degree (by rw [coef3]; decide) enc
  intro i
  rw [exp3_p]
  by_cases h : i = 0
  · subst i
    exact hboost _ rfl
  · have he : exp3 i = 2 := by simp [exp3, h]
    rw [he]
    exact Nat.lt_of_lt_of_le (by decide) (hL ⟨index3 i, mem_index3 i⟩)

private def index2 (i : Fin 7) : CoreTriple :=
  if i = 0 then (0,0,0) else if i = 1 then (0,1,1) else if i = 2 then (0,2,2)
  else if i = 3 then (1,0,2) else if i = 4 then (1,2,0) else if i = 5 then (2,0,1) else (2,1,0)

private theorem mem_index2 : ∀ i, index2 i ∈ denseRepresentative 2 := by decide +kernel
private theorem cover_index2 : ∀ a : CoreTriple, a ∈ denseRepresentative 2 →
    ∃ i, index2 i = a := by decide +kernel

private def prismEdges : List (Fin 7 × Fin 7) :=
  [(1,2),(1,5),(1,6),(2,3),(2,4),(3,4),(3,5),(4,6),(5,6)]

private theorem prismEdges_covers : ∀ i j, i ≠ 0 → j ≠ 0 →
    index2 i ≠ index2 j ∧ coreMeet (index2 i) (index2 j) →
    (i,j) ∈ prismEdges ∨ (j,i) ∈ prismEdges := by
  have h : ∀ i j, i ≠ 0 → j ≠ 0 → index2 i ≠ index2 j ∧ coreMeet (index2 i) (index2 j) →
      prismEdges.contains (i,j) = true ∨ prismEdges.contains (j,i) = true := by decide +kernel
  simpa only [List.contains_iff_mem] using h

private theorem dense2_of_indexed_lists {α : Type*} [DecidableEq α] (M : Fin 7 → Finset α)
    (hM : ∀ i, 3 ≤ (M i).card) (h0 : 7 ≤ (M 0).card) :
    HasListColouring (fun i j => index2 i ≠ index2 j ∧ coreMeet (index2 i) (index2 j)) M := by
  classical
  have erase_ge2 (i : Fin 7) (a : α) : 2 ≤ ((M i).erase a).card := by
    by_cases h : a ∈ M i
    · rw [Finset.card_erase_of_mem h]
      have h' := hM i
      omega
    · exact (by rw [Finset.erase_eq_of_notMem h]; exact le_trans (by decide) (hM i))
  obtain ⟨l, hl⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (hM 6))
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (erase_ge2 4 l))
  let D : Fin 2 → Finset α := fun i => if i = 0 then (M 5).erase l else (M 2).erase r
  have hD (i) : 2 ≤ (D i).card := by
    by_cases h : i = 0 <;> simp [D, h, erase_ge2]
  obtain ⟨x, hx, y, hy, hz⟩ := choose_pair_bipartite_two_lists ((M 1).erase l) ((M 3).erase r)
    D (by simp) (erase_ge2 1 l) (erase_ge2 3 r) hD
  choose z hz hzx hzy using hz
  have hz0 : z 0 ∈ (M 5).erase l := by simpa [D] using hz 0
  have hz1 : z 1 ∈ (M 2).erase r := by simpa [D] using hz 1
  let pre (i : Fin 7) : α :=
    if i = 1 then x else if i = 2 then z 1 else if i = 3 then y
    else if i = 4 then r else if i = 5 then z 0 else l
  have hpre (i) (hi : i ≠ 0) : pre i ∈ M i := by
    fin_cases i
    · exact (hi rfl).elim
    · exact Finset.mem_of_mem_erase hx
    · exact Finset.mem_of_mem_erase hz1
    · exact Finset.mem_of_mem_erase hy
    · exact Finset.mem_of_mem_erase hr
    · exact Finset.mem_of_mem_erase hz0
    · exact hl
  have he (i j) (he : (i,j) ∈ prismEdges) : pre i ≠ pre j := by
    simp only [prismEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (hzx 1).symm
    · exact (hzx 0).symm
    · exact Finset.ne_of_mem_erase hx
    · exact hzy 1
    · exact Finset.ne_of_mem_erase hz1
    · exact Finset.ne_of_mem_erase hy
    · exact (hzy 0).symm
    · exact Finset.ne_of_mem_erase hr
    · exact Finset.ne_of_mem_erase hz0
  let used : Finset α := ((Finset.univ : Finset (Fin 7)).erase 0).image pre
  have hused : used.card ≤ 6 := by
    apply Finset.card_image_le.trans
    simp [Finset.card_erase_of_mem]
  obtain ⟨a, ha, haU⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := used) (t := M 0)
    (lt_of_le_of_lt hused (lt_of_lt_of_le (by decide) h0))
  have hused' (i : Fin 7) (hi : i ≠ 0) : pre i ∈ used :=
    Finset.mem_image_of_mem pre (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  let f (i : Fin 7) : α := if i = 0 then a else pre i
  refine ⟨f, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · subst i; simpa [f] using ha
    · simpa [f,hi] using hpre i hi
  · intro i j h
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact False.elim (h.1 (by simp [hi,hj]))
    · simpa [f,hi,hj] using (show a ≠ pre j from fun heq => haU (heq.symm ▸ hused' j hj))
    · simpa [f,hi,hj] using (show pre i ≠ a from fun heq => haU (heq ▸ hused' i hi))
    · rcases prismEdges_covers i j hi hj h with h1 | h2
      · simpa [f,hi,hj] using he i j h1
      · simpa [f,hi,hj] using (he j i h2).symm

/-- The `2656529` core is a triangular prism plus a universal vertex.
The prism accepts three colours per list and the central triple needs seven. -/
public theorem dense2_chooseBoosted {α : Type*} [DecidableEq α]
    (L : (denseRepresentative 2) → Finset α)
    (hL : ∀ x, 3 ≤ (L x).card)
    (hboost : ∀ x : denseRepresentative 2, x.val = (0,0,0) → 7 ≤ (L x).card) :
    CoreListColouring (denseRepresentative 2) L := by
  apply coreColouring_of_indexed _ L index2 mem_index2 cover_index2
  exact dense2_of_indexed_lists _ (fun _ => hL _) (hboost _ rfl)

end EFLF3
