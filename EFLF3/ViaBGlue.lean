module

public import EFLF3.ViaBResidualCover
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace F3ViaB

open EFLF3

def PartialProper (D : Finset Line) (f : Line → Fin 15) : Prop :=
  ∀ ⦃L M : Line⦄, L ∈ D → M ∈ D → L ≠ M → (L ∩ M).Nonempty → f L ≠ f M

noncomputable def available (P : Finset (Fin 15)) (D : Finset Line) (f : Line → Fin 15) (L : Line) : Finset (Fin 15) :=
  P \ ((D.filter fun M => (L ∩ M).Nonempty).image f)

theorem available_mono {P : Finset (Fin 15)} {D E : Finset Line} {f : Line → Fin 15} {L : Line}
    (h : D ⊆ E) : available P E f L ⊆ available P D f L := by
  intro c hc
  refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hc).1,?_⟩
  intro hm
  apply (Finset.mem_sdiff.mp hc).2
  obtain ⟨M,hM,rfl⟩ := Finset.mem_image.mp hm
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hM).1,(Finset.mem_filter.mp hM).2⟩)

/-- Gluing a list colouring into a proper partial colouring preserves the old
values, even when the old assignment also gives arbitrary values elsewhere. -/
theorem extend_of_lists (P : Finset (Fin 15)) (D E : Finset Line) (f : Line → Fin 15)
    (hD : PartialProper D f) (hd : Disjoint D E)
    (hc : HasListColouring (fun L M : E => L ≠ M ∧ (L.val ∩ M.val).Nonempty)
      (fun L => available P D f L.val)) :
    ∃ g : Line → Fin 15, PartialProper (D ∪ E) g ∧ (∀ L ∈ D, g L = f L) ∧ (∀ L ∈ E, g L ∈ P) := by
  classical
  obtain ⟨c,hc,hp⟩ := hc
  let g (L : Line) := if h : L ∈ E then c ⟨L,h⟩ else f L
  have hkeep (L : Line) (hL : L ∈ D) : g L = f L := by
    simp [g,Finset.disjoint_left.mp hd hL]
  have hnew (L : Line) (hL : L ∈ E) : g L = c ⟨L,hL⟩ := by simp [g,hL]
  have hmix (L M : Line) (hL : L ∈ E) (hM : M ∈ D) (hi : (L ∩ M).Nonempty) : g L ≠ g M := by
    rw [hnew L hL,hkeep M hM]
    intro he
    exact (Finset.mem_sdiff.mp (hc ⟨L,hL⟩)).2 (he.symm ▸
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hM,hi⟩))
  refine ⟨g, ?_,hkeep, fun L hL => (hnew L hL).symm ▸ (Finset.mem_sdiff.mp (hc ⟨L,hL⟩)).1⟩
  intro L M hL hM hne hi
  rcases Finset.mem_union.mp hL with hL | hL <;> rcases Finset.mem_union.mp hM with hM | hM
  · rw [hkeep L hL,hkeep M hM]
    exact hD hL hM hne hi
  · exact (hmix M L hM hL (by simpa [Finset.inter_comm] using hi)).symm
  · exact hmix L M hL hM hi
  · rw [hnew L hL,hnew M hM]
    exact hp ⟨L,hL⟩ ⟨M,hM⟩ ⟨fun h => hne (congrArg Subtype.val h),hi⟩

/-- Relabel a twelve-colour palette to the fixed twelve colours used by the
finite private list theorem. -/
theorem listColouring_from_palette {ι : Type*} (P : Finset (Fin 15)) (hP : P.card = 12)
    (G : ι → ι → Prop) (size : ι → Nat)
    (h : ∀ A : ι → Finset (Fin 12), (∀ i, size i ≤ (A i).card) → HasListColouring G A)
    (L : ι → Finset (Fin 15)) (hL : ∀ i, L i ⊆ P) (hsize : ∀ i, size i ≤ (L i).card) :
    HasListColouring G L := by
  classical
  let e : Fin 12 ≃ P := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hP])).symm
  let j : Fin 12 ↪ Fin 15 := ⟨fun k => (e k).val,fun a b he => e.injective (Subtype.ext he)⟩
  let A (i : ι) : Finset (Fin 12) := Finset.univ.filter (fun k => j k ∈ L i)
  have hmap (i : ι) : (A i).map j = L i := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hk).2
    · intro hx
      let k := e.symm ⟨x,hL i hx⟩
      have hk : j k = x := congrArg Subtype.val (e.apply_symm_apply ⟨x,hL i hx⟩)
      exact Finset.mem_map.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk.symm ▸ hx⟩,hk⟩
  have hs (i : ι) : size i ≤ (A i).card := by simpa [← hmap i] using hsize i
  obtain ⟨c,hc,hc'⟩ := h A hs
  exact ⟨fun i => j (c i), fun i => hmap i ▸ Finset.mem_map.mpr ⟨c i,hc i,rfl⟩,
    fun i k hik he => hc' i k hik (j.injective he)⟩

end F3ViaB

namespace EFLF3.Triangle

open F3ViaB
variable {S : LinearSpace} (tr : Triangle S)

/-- Select the optional boost before exterior colouring; once enough colours
remain on each real triple, extend the actual partial line colouring. -/
theorem viaB_extend_private (hT : tr.T ≤ 6) :
    ∃ boost : Option Line, (∀ L, boost = some L → L ∈ tr.privateTriples) ∧
      ∀ (P : Finset (Fin 15)) (D : Finset Line) (f : Line → Fin 15), P.card = 12 →
        PartialProper D f → Disjoint D tr.privateTriples →
        (∀ L ∈ tr.privateTriples, 3 + (if boost = some L then 1 else 0) ≤ (available P D f L).card) →
        ∃ g, PartialProper (D ∪ tr.privateTriples) g ∧ (∀ L ∈ D, g L = f L) ∧
          (∀ L ∈ tr.privateTriples, g L ∈ P) := by
  obtain ⟨boost,hb,hcolour⟩ := tr.viaB_private_geometric_lists hT
  refine ⟨boost,hb,?_⟩
  intro P D f hP hf hd hsize
  apply extend_of_lists P D tr.privateTriples f hf hd
  exact listColouring_from_palette P hP _ _ hcolour _ (fun _ => Finset.sdiff_subset)
    (fun L => hsize L.val L.property)

private def NatColourEmbedding : Fin 15 ↪ Nat := ⟨Fin.val,Fin.val_injective⟩

/-- Transfer colouring from the universal finite residual to genuine pairs,
using arbitrary full lists on its fictitious edges. This does not require
surjectivity of the geometric encoding. -/
theorem viaB_extend_residual (m : List Edge) (P : Finset (Fin 15)) (D : Finset Line)
    (pre : Line → Fin 15) (hP : 6 ≤ P.card) (hf : PartialProper D pre)
    (hd : Disjoint D (tr.viaBRemaining m))
    (hcolour : ∀ F : Edge → List Nat,
      (∀ e ∈ residual tr.viaBPrivateFamily m, (F e.1).Nodup) →
      (∀ e ∈ residual tr.viaBPrivateFamily m, e.2 ≤ (F e.1).length) →
      ∃ c, ListColouring (residual tr.viaBPrivateFamily m) F c)
    (hsize : ∀ (e : Edge) (k : Nat), (e,k) ∈ residual tr.viaBPrivateFamily m →
      tr.viaBPairLine e ∈ tr.viaBRemaining m → k ≤ (available P D pre (tr.viaBPairLine e)).card) :
    ∃ g, PartialProper (D ∪ tr.viaBRemaining m) g ∧ (∀ L ∈ D, g L = pre L) ∧
      (∀ L ∈ tr.viaBRemaining m, g L ∈ P) := by
  classical
  let L (e : Edge) := if tr.viaBPairLine e ∈ tr.viaBRemaining m then available P D pre (tr.viaBPairLine e) else P
  let F (e : Edge) := ((L e).map NatColourEmbedding).toList
  have hF (e : Edge × Nat) (he : e ∈ residual tr.viaBPrivateFamily m) : e.2 ≤ (F e.1).length := by
    have hcard : (F e.1).length = (L e.1).card := by simp [F]
    rw [hcard]
    by_cases hreal : tr.viaBPairLine e.1 ∈ tr.viaBRemaining m
    · simpa [L,hreal] using hsize e.1 e.2 (by simpa using he) hreal
    · simp only [L,ite_eq_right hreal]
      rw [tr.viaB_residual_weight (e := e.1) (k := e.2) he]
      exact (tr.viaBRequirement_le_six _).trans hP
  obtain ⟨c,hc,hc'⟩ := hcolour F (fun e _ => Finset.nodup_toList _) hF
  let U := tr.viaBRemaining m
  have he (Z : U) := tr.viaB_remaining_coverage m Z.property
  let code (Z : U) : Edge := (he Z).choose
  have hmem (Z : U) : (code Z,tr.viaBRequirement (code Z)) ∈ residual tr.viaBPrivateFamily m := (he Z).choose_spec.1
  have hline (Z : U) : tr.viaBPairLine (code Z) = Z.val := (he Z).choose_spec.2
  have hchoice (Z : U) : ∃ i ∈ available P D pre Z.val, i.val = c (code Z) := by
    have hc := hc _ (hmem Z)
    apply Finset.mem_toList.mp at hc
    obtain ⟨i,hi,hval⟩ := Finset.mem_map.mp hc
    have hi' : i ∈ available P D pre Z.val := by simpa [L,hline Z,Z.property] using hi
    exact ⟨i,hi',hval⟩
  choose a ha hav using hchoice
  apply extend_of_lists P D U pre hf hd
  refine ⟨a,ha,?_⟩
  rintro X Y ⟨hne,hinter⟩ hh
  have hne' : code X ≠ code Y := by
    intro heq
    apply hne
    exact Subtype.ext ((hline X).symm.trans ((congrArg tr.viaBPairLine heq).trans (hline Y)))
  have hadj : adjacent (code X) (code Y) = true := tr.viaB_adjacent_of_inter
    (tr.viaB_residual_shape (hmem X)) (tr.viaB_residual_shape (hmem Y))
    (by simpa only [hline X,hline Y] using hinter)
  exact hc' _ (hmem X) _ (hmem Y) hne' hadj ((hav X).symm.trans ((congrArg Fin.val hh).trans (hav Y)))

end EFLF3.Triangle
