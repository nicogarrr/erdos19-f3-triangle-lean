module

public import EFLF3.ViaBFinite
import EFLF3.ViaBInteriorCensus

@[expose] public section

namespace F3ViaB

/-- A list colouring uses a permissible colour on every listed edge, with distinct
colours on different edges sharing an endpoint. -/
def ListColouring (es : List (Edge × Nat)) (L : Edge → List Nat) (c : Edge → Nat) : Prop :=
  (∀ e ∈ es, c e.1 ∈ L e.1) ∧
  ∀ e ∈ es, ∀ f ∈ es, e.1 ≠ f.1 → adjacent e.1 f.1 = true → c e.1 ≠ c f.1

theorem listColouring_mono {small big : List (Edge × Nat)} {L c} (h : small ⊆ big)
    (hc : ListColouring big L c) : ListColouring small L c := by
  constructor
  · intro e he; exact hc.1 e (h he)
  · intro e he f hf; exact hc.2 e (h he) f (h hf)

private theorem exists_mem_not_mem {L blocked : List Nat} (hn : L.Nodup)
    (hlt : blocked.length < L.length) : ∃ z ∈ L, z ∉ blocked := by
  apply Classical.byContradiction
  intro hnex
  apply (Nat.not_le_of_gt hlt) (List.Nodup.length_le_of_subset hn ?_)
  intro z hz
  exact Classical.byContradiction fun hb => hnex ⟨z,hz,hb⟩

private theorem adjacent_symm (a b : Edge) : adjacent a b = adjacent b a := by
  rcases a with ⟨a₁,a₂⟩
  rcases b with ⟨b₁,b₂⟩
  simp only [adjacent]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq]
  grind

/-- Reverse the deletion order. Each removed edge has more colours than remaining
neighbours; at most one colour is blocked per such neighbour. -/
theorem peel_sound (fuel : Nat) (es : List (Edge × Nat)) (L : Edge → List Nat)
    (h : peel es fuel = true) (hn : ∀ e ∈ es, (L e.1).Nodup)
    (hk : ∀ e ∈ es, e.2 ≤ (L e.1).length) : ∃ c, ListColouring es L c := by
  induction fuel generalizing es with
  | zero =>
    cases es with
    | nil => exact ⟨fun _ => 0, by simp [ListColouring]⟩
    | cons x xs => simp [peel] at h
  | succ fuel ih =>
    cases es with
    | nil => exact ⟨fun _ => 0, by simp [ListColouring]⟩
    | cons x xs =>
      unfold peel at h
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false] at h
      split at h
      next => contradiction
      next pick hf =>
        have hmem : pick ∈ x :: xs := List.mem_of_find?_eq_some hf
        let rest := (x :: xs).filter fun f => f.1 != pick.1
        have hsub : rest ⊆ x :: xs := fun _ hp => (List.mem_filter.mp hp).1
        obtain ⟨c,hc⟩ := ih rest h (fun e he => hn e (hsub he)) (fun e he => hk e (hsub he))
        let neigh := (x :: xs).filter fun f => f.1 != pick.1 && adjacent pick.1 f.1
        let blocked := neigh.map fun e => c e.1
        have hcount : neigh.length < pick.2 := by
          simpa [neigh] using List.find?_some hf
        have hcsize : blocked.length < (L pick.1).length := by
          simpa [blocked] using Nat.lt_of_lt_of_le hcount (hk _ hmem)
        obtain ⟨z,hz,hzb⟩ := exists_mem_not_mem (hn _ hmem) hcsize
        refine ⟨fun e => if e = pick.1 then z else c e, ?_, ?_⟩
        · intro e he
          by_cases hp : e.1 = pick.1
          · simp [hp, hz]
          · simpa [hp] using hc.1 e (List.mem_filter.mpr ⟨he, by simp [hp]⟩)
        · intro e he f hf' hne hadj
          have hbad : ∀ g ∈ x :: xs, g.1 ≠ pick.1 → adjacent pick.1 g.1 = true → z ≠ c g.1 := by
            intro g hg hg' hga heq
            apply hzb
            apply List.mem_map.mpr
            exact ⟨g, List.mem_filter.mpr ⟨hg, by simp [hg',hga]⟩, heq.symm⟩
          by_cases hp : e.1 = pick.1 <;> by_cases hq : f.1 = pick.1
          · exact False.elim (hne (hp.trans hq.symm))
          · simp only [hp, hq, ite_true, ite_false]
            exact hbad _ hf' hq (hp ▸ hadj)
          · simp only [hp, hq, ite_true, ite_false]
            exact (hbad _ he hp (by rw [adjacent_symm, ← hq]; exact hadj)).symm
          · simp only [hp, hq, ite_false]
            exact hc.2 _ (List.mem_filter.mpr ⟨he,by simp [hp]⟩) _
              (List.mem_filter.mpr ⟨hf',by simp [hq]⟩) hne hadj

theorem nonempty_residual_list_colourable {ts : List Triple} (h : ts.Sublist triples)
    (hp : ts.Pairwise (fun a b => compatible a b = true)) (hk : ts.length ≤ 6)
    (hn : ts ≠ []) : ∃ m ∈ matchings, ∀ L : Edge → List Nat,
      (∀ e ∈ residual ts m, (L e.1).Nodup) →
      (∀ e ∈ residual ts m, e.2 ≤ (L e.1).length) →
      ∃ c, ListColouring (residual ts m) L c := by
  have hi := interior_certificate_of_small_family h hp hk hn
  simp [interiorCheck, hn, List.any_eq_true] at hi
  obtain ⟨m, hm, hpeel⟩ := hi
  refine ⟨m, hm, ?_⟩
  intro L hnod hsize
  exact peel_sound _ _ L hpeel hnod hsize

end F3ViaB
