module

public import EFLF3.ViaBBlockColour
public import EFLF3.ViaBBlocks

@[expose] public section

namespace F3ViaB

private theorem block_properties {bs : List Triple} (h : blockOK bs = true) :
    (∀ a ∈ bs, ∀ b ∈ bs, a ≠ b → equalCoords a b = 0) ∧
    (∀ a ∈ bs, ∀ b ∈ bs, a ≠ b → ∀ c ∈ bs, c = a ∨ c = b) := by
  rcases bs with _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩
  · simp
  · simp
  · have hxy : equalCoords x y = 0 := by simpa [blockOK] using h
    have hyx : equalCoords y x = 0 := by
      simpa only [equalCoords, @BEq.comm _ _ _ y.1 x.1,
        @BEq.comm _ _ _ y.2.1 x.2.1, @BEq.comm _ _ _ y.2.2 x.2.2] using hxy
    constructor
    · intro a ha b hb hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hab rfl)
      · exact hxy
      · exact hyx
      · exact False.elim (hab rfl)
    · intro a ha b hb hab c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
      grind
  · simp [blockOK] at h

private theorem partition_colour (ts : List Triple) (boost : Option Triple) (p : List (List Triple))
    (hl : ts.length ≤ 6) (hp : p.length ≤ 3) (hok : p.all blockOK = true)
    (hcover : ∀ x ∈ ts, boost ≠ some x → x ∈ p.flatten)
    (L : Triple → Finset (Fin 12))
    (hL : ∀ x ∈ ts, 3 + (if boost = some x then 1 else 0) ≤ (L x).card) :
    ∃ c : Triple → Fin 12, (∀ x ∈ ts, c x ∈ L x) ∧
      ∀ x ∈ ts, ∀ y ∈ ts, x ≠ y → equalCoords x y ≠ 0 → c x ≠ c y := by
  classical
  let label (x : Triple) : Option (List Triple) := if boost = some x then none else
    p.find? (fun b => b.contains x)
  let S := p.toFinset.image some
  let V := ts.toFinset
  have hV : V.card ≤ 2*3 := (List.toFinset_card_le ts).trans hl
  have hS : S.card ≤ 3 := Finset.card_image_le.trans ((List.toFinset_card_le p).trans hp)
  have hn : (none : Option (List Triple)) ∉ S := by simp [S]
  have hlab : ∀ x ∈ V, label x ∈ S ∨ label x = none := by
    intro x hx
    cases h : label x with
    | none => exact Or.inr rfl
    | some b =>
      left
      refine Finset.mem_image.mpr ⟨b,List.mem_toFinset.mpr ?_, rfl⟩
      by_cases hh : boost = some x
      · simp [label,hh] at h
      · apply List.mem_of_find?_eq_some
        simpa [label,hh] using h
  have hnone : ∀ x ∈ V, label x = none ↔ boost = some x := by
    intro x hx
    by_cases h : boost = some x
    · simp [label,h]
    · have hflat := hcover x (List.mem_toFinset.mp hx) h
      rw [List.mem_flatten] at hflat
      obtain ⟨b,hb,hbx⟩ := hflat
      have hex : (p.find? fun b => b.contains x) ≠ none := by
        intro hh
        have hbad := List.find?_eq_none.mp hh b hb
        simp [hbx] at hbad
      exact ⟨fun hh => False.elim (hex (by simpa only [label,ite_eq_right h] using hh)), fun hh => False.elim (h hh)⟩
  have hone : ∀ x ∈ V, ∀ y ∈ V, label x = none → label y = none → x = y := by
    intro x hx y hy h₁ h₂
    have h₁ := (hnone x hx).mp h₁
    have h₂ := (hnone y hy).mp h₂
    exact Option.some.inj (h₁.symm.trans h₂)
  have hmem : ∀ {x b}, label x = some b → b ∈ p ∧ x ∈ b := by
    intro x b h
    have hh : boost ≠ some x := by
      intro hh
      simp [label, hh] at h
    have hfind : p.find? (fun b => b.contains x) = some b := by simpa [label,hh] using h
    exact ⟨List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind⟩
  have htwo : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → label a = label b →
      ∀ c ∈ V, label c = label a → c = a ∨ c = b := by
    intro a ha b hb hne h_ab c hc h_ca
    cases h : label a with
    | none => exact False.elim (hne (hone a ha b hb h (h_ab.symm.trans h)))
    | some d =>
      obtain ⟨hd,h_a⟩ := hmem h
      exact (block_properties (List.all_eq_true.mp hok d hd)).2 a h_a b
        (hmem (h_ab.symm.trans h)).2 hne c (hmem (h_ca.trans h)).2
  have hbound : ∀ x ∈ V, 3 + (if label x = none then 1 else 0) ≤ (L x).card := by
    intro x hx
    by_cases h : boost = some x
    · have hl := (hnone x hx).mpr h
      simpa [h,hl] using hL x (List.mem_toFinset.mp hx)
    · have hl : label x ≠ none := fun hz => h ((hnone x hx).mp hz)
      simpa [h,hl] using hL x (List.mem_toFinset.mp hx)
  obtain ⟨c,hc,hp'⟩ := EFLF3.viaB_colour_two_blocks 3 V S label none hn hV hS hlab hone htwo L hbound
  refine ⟨c,fun x hx => hc x (List.mem_toFinset.mpr hx), ?_⟩
  intro x hx y hy hxy hE
  have hx' : x ∈ V := List.mem_toFinset.mpr hx
  have hy' : y ∈ V := List.mem_toFinset.mpr hy
  apply hp' x hx' y hy'
  intro h_eq
  cases h : label x with
  | none => exact hxy (hone x hx' y hy' h (h_eq.symm.trans h))
  | some d =>
    obtain ⟨hd,h_x⟩ := hmem h
    exact hE ((block_properties (List.all_eq_true.mp hok d hd)).1 x h_x y
      (hmem (h_eq.symm.trans h)).2 hxy)

/-- The boost is chosen from geometry alone, before seeing the lists. -/
theorem small_private_list_colourable {ts : List Triple} (h : ts.Sublist triples)
    (hp : ts.Pairwise (fun a b => compatible a b = true)) (hk : ts.length ≤ 6) :
    ∃ boost : Option Triple, (∀ b, boost = some b → b ∈ ts) ∧
      ∀ L : Triple → Finset (Fin 12),
        (∀ x ∈ ts, 3 + (if boost = some x then 1 else 0) ≤ (L x).card) →
        ∃ c : Triple → Fin 12, (∀ x ∈ ts, c x ∈ L x) ∧
          ∀ x ∈ ts, ∀ y ∈ ts, x ≠ y → equalCoords x y ≠ 0 → c x ≠ c y := by
  rcases small_family_blocks h hp hk with ⟨p,hp,hm,heq⟩ | ⟨b,hb,p,hp,hm,heq⟩
  · refine ⟨none, by simp, fun L hL => partition_colour ts none p hk hp hm ?_ L hL⟩
    exact fun x hx _ => heq.mem_iff.mpr hx
  · refine ⟨some b, by rintro _ ⟨rfl⟩; exact hb,
        fun L hL => partition_colour ts (some b) p hk hp hm ?_ L hL⟩
    intro x hx hne
    have hxb : x ≠ b := fun h => hne (congrArg some h.symm)
    exact heq.mem_iff.mpr ((List.mem_erase_of_ne hxb).mpr hx)

end F3ViaB
