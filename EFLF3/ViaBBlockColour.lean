module

public import EFLF3.ViaBRow

@[expose] public section

namespace EFLF3

/-- A complete multipartite graph with blocks of size at most two and at most
one exceptional singleton is list-colourable from `k` colours at each normal
vertex and `k+1` at the exceptional vertex, provided it has at most `2*k`
vertices and at most `k` ordinary blocks. -/
theorem viaB_colour_two_blocks {β δ α : Type*} [DecidableEq β] [DecidableEq δ]
    [DecidableEq α] [Nonempty α] (k : Nat) (V : Finset β) (S : Finset δ)
    (label : β → δ) (special : δ) (hs : special ∉ S)
    (hV : V.card ≤ 2*k) (hS : S.card ≤ k)
    (hlabel : ∀ x ∈ V, label x ∈ S ∨ label x = special)
    (hunique : ∀ x ∈ V, ∀ y ∈ V, label x = special → label y = special → x = y)
    (htwo : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → label a = label b →
      ∀ c ∈ V, label c = label a → c = a ∨ c = b)
    (L : β → Finset α) (hL : ∀ x ∈ V, k + (if label x = special then 1 else 0) ≤ (L x).card) :
    ∃ colour : β → α, (∀ x ∈ V, colour x ∈ L x) ∧
      ∀ x ∈ V, ∀ y ∈ V, label x ≠ label y → colour x ≠ colour y := by
  classical
  induction k generalizing V S L with
  | zero =>
    have h0 : V = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨fun _ => Classical.choice ‹Nonempty α›, by simp [h0], by simp [h0]⟩
  | succ k ih =>
    by_cases hpair : ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ label a = label b ∧ (L a ∩ L b).Nonempty
    · obtain ⟨a,ha,b,hb,hab,hla,z,hz⟩ := hpair
      obtain ⟨hza,hzb⟩ := Finset.mem_inter.mp hz
      have hreg : label a ∈ S := by
        rcases hlabel a ha with h | h
        · exact h
        · exact False.elim (hab (hunique a ha b hb h (hla.symm.trans h)))
      have hba : b ∈ V.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
      let V' := (V.erase a).erase b
      let S' := S.erase (label a)
      have hvsub : V' ⊆ V := fun _ hx => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
      have hn : ∀ x ∈ V', label x ≠ label a := by
        intro x hx hxa
        rcases htwo a ha b hb hab hla x (hvsub hx) hxa with rfl | rfl
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 rfl
        · exact (Finset.mem_erase.mp hx).1 rfl
      have hv' : V'.card ≤ 2*k := by
        have h₁ := Finset.card_erase_add_one ha
        have h₂ := Finset.card_erase_add_one hba
        dsimp [V']; omega
      have hs' : S'.card ≤ k := by
        have := Finset.card_erase_add_one hreg
        dsimp [S']; omega
      have hss : special ∉ S' := fun h => hs (Finset.mem_erase.mp h).2
      have hlabel' : ∀ x ∈ V', label x ∈ S' ∨ label x = special := by
        intro x hx
        rcases hlabel x (hvsub hx) with h | h
        · exact Or.inl (Finset.mem_erase.mpr ⟨hn x hx,h⟩)
        · exact Or.inr h
      have hsize : ∀ x ∈ V', k + (if label x = special then 1 else 0) ≤ ((L x).erase z).card := by
        intro x hx
        have hlow := hL x (hvsub hx)
        have he := Finset.pred_card_le_card_erase (s := L x) (a := z)
        omega
      obtain ⟨c,hc,hp⟩ := ih V' S' hss hv' hs' hlabel'
        (fun x hx y hy => hunique x (hvsub hx) y (hvsub hy))
        (fun a ha b hb hne hl c hc => htwo a (hvsub ha) b (hvsub hb) hne hl c (hvsub hc))
        (fun x => (L x).erase z) hsize
      have hinter : ∀ x ∈ V, label x = label a → z ∈ L x := by
        intro x hx hl
        rcases htwo a ha b hb hab hla x hx hl with rfl | rfl
        · exact hza
        · exact hzb
      have hrest : ∀ x ∈ V, label x ≠ label a → x ∈ V' := by
        intro x hx hn
        refine Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨?_,hx⟩⟩
        · intro h
          apply hn
          exact h ▸ hla.symm
        · intro h
          exact hn (h ▸ rfl)
      refine ⟨fun x => if label x = label a then z else c x, ?_, ?_⟩
      · intro x hx
        by_cases h : label x = label a
        · simpa [h] using hinter x hx h
        · simpa [h] using (Finset.mem_erase.mp (hc x (hrest x hx h))).2
      · intro x hx y hy hxy
        by_cases h₁ : label x = label a <;> by_cases h₂ : label y = label a
        · exact False.elim (hxy (h₁.trans h₂.symm))
        · simpa [h₁,h₂] using ((Finset.mem_erase.mp (hc y (hrest y hy h₂))).1).symm
        · simpa [h₁,h₂] using (Finset.mem_erase.mp (hc x (hrest x hx h₁))).1
        · simpa [h₁,h₂] using hp x (hrest x hx h₁) y (hrest y hy h₂) hxy
    · let F : V → Finset α := fun x => L x
      have hhall : ∀ W : Finset V, W.card ≤ (W.biUnion F).card := by
        intro W
        have H : W.card ≤ V.card := (Finset.card_le_univ W).trans (by simp)
        have hmajor : ∀ x ∈ W, (F x).card ≤ (W.biUnion F).card :=
          fun x hx => Finset.card_le_card (Finset.subset_biUnion_of_mem F hx)
        by_cases hW : W.Nonempty
        · obtain ⟨x,hx⟩ := hW
          by_cases hsmall : W.card ≤ k+1
          · have hh := hL x x.property
            exact hsmall.trans ((by dsimp [F]; omega : k+1 ≤ (F x).card).trans (hmajor x hx))
          · by_cases hd : ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ label a = label b
            · obtain ⟨a,ha,b,hb,hab,hl⟩ := hd
              have hdis : Disjoint (F a) (F b) := by
                apply Finset.disjoint_left.mpr
                intro z hza hzb
                exact hpair ⟨a,a.property,b,b.property,fun h => hab (Subtype.ext h),hl,z,
                  Finset.mem_inter.mpr ⟨hza,hzb⟩⟩
              have huni : F a ∪ F b ⊆ W.biUnion F := Finset.union_subset
                (Finset.subset_biUnion_of_mem F ha) (Finset.subset_biUnion_of_mem F hb)
              have hc := Finset.card_le_card huni
              rw [Finset.card_union_of_disjoint hdis] at hc
              have ha' := hL a a.property
              have hb' := hL b b.property
              change (L a).card + (L b).card ≤ (W.biUnion F).card at hc
              omega
            · have hle : W.card ≤ (insert special S).card := by
                refine Finset.card_le_card_of_injOn (fun x : V => label x) ?_ ?_
                · intro x _
                  rcases hlabel x x.property with hh | hh
                  · exact Finset.mem_insert_of_mem hh
                  · exact Finset.mem_insert.mpr (Or.inl hh)
                · intro a ha b hb hl
                  exact Classical.byContradiction fun hab => hd ⟨a,ha,b,hb,hab,hl⟩
              have hins : (insert special S).card = S.card+1 := Finset.card_insert_of_notMem hs
              have hex : ∃ b ∈ W, label b = special := by
                apply Classical.byContradiction
                intro hn
                have hlt : W.card ≤ S.card := by
                  refine Finset.card_le_card_of_injOn (fun x : V => label x) ?_ ?_
                  · intro y hy
                    exact (hlabel y y.property).resolve_right (fun h => hn ⟨y,hy,h⟩)
                  · intro a ha b hb hl
                    exact Classical.byContradiction fun hab => hd ⟨a,ha,b,hb,hab,hl⟩
                omega
              obtain ⟨b,hb,hbl⟩ := hex
              have hh := hL b b.property
              simp only [hbl, ite_true] at hh
              exact (by omega : W.card ≤ k+1+1).trans (hh.trans (hmajor b hb))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hW]; simp
      obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' F).1 hhall
      refine ⟨fun x => if h : x ∈ V then f ⟨x,h⟩ else Classical.choice ‹Nonempty α›, ?_, ?_⟩
      · intro x hx; simpa [hx] using hm ⟨x,hx⟩
      · intro x hx y hy hxy
        simp only [dite_eq_left hx, dite_eq_left hy]
        exact fun he => hxy (congrArg (fun z : V => label z) (hf he))

end EFLF3
