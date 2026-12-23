module

public import EFLF3.ThreePart
public import EFLF3.ChoosePairs
import Mathlib.Tactic

namespace EFLF3

/-- Choosing colours on three independent parts, distinct across parts. -/
@[expose] public def ThreePartLists {ι κ μ α : Type*} [DecidableEq α]
    (A : ι → Finset α) (B : κ → Finset α) (C : μ → Finset α) : Prop :=
  ∃ a : ι → α, ∃ b : κ → α, ∃ c : μ → α,
    (∀ i, a i ∈ A i) ∧ (∀ j, b j ∈ B j) ∧ (∀ k, c k ∈ C k) ∧
    (∀ i j, a i ≠ b j) ∧ (∀ i k, a i ≠ c k) ∧ (∀ j k, b j ≠ c k)

public theorem ThreePartLists.swap {ι κ μ α : Type*} [DecidableEq α]
    {A : ι → Finset α} {B : κ → Finset α} {C : μ → Finset α} :
    ThreePartLists A B C → ThreePartLists B A C := by
  rintro ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
  exact ⟨b, a, c, hb, ha, hc, fun j i => Ne.symm (hab i j), hbc, hac⟩

private theorem erase_card_ge {α : Type*} [DecidableEq α] (L : Finset α) (d : α)
    (k : ℕ) (h : k + 1 ≤ L.card) : k ≤ (L.erase d).card := by
  by_cases hd : d ∈ L
  · rw [Finset.card_erase_of_mem hd]; omega
  · rw [Finset.erase_eq_of_notMem hd]
    omega

private theorem choose_distinct2 {α : Type*} [DecidableEq α] (L : Finset α)
    (hL : 2 ≤ L.card) (x : α) : ∃ y ∈ L, y ≠ x := by
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (L.erase x).card from erase_card_ge L x 1 hL)
  exact ⟨y, Finset.mem_of_mem_erase hy, Finset.ne_of_mem_erase hy⟩

private theorem colourWholePart {ι κ α : Type*} [DecidableEq α]
    (A : ι → Finset α) (B : κ → Finset α) (S : Finset α)
    (hB : ∀ j, 3 ≤ (B j).card) (hS : 2 ≤ S.card) (d : α) (hd : ∀ i, d ∈ A i) :
    ThreePartLists A B (fun _ : Unit => S) := by
  classical
  obtain ⟨c, hc, hcd⟩ := choose_distinct2 S hS d
  have hb : ∀ j, ∃ b ∈ B j, b ≠ d ∧ b ≠ c := by
    intro j
    have he : 2 ≤ ((B j).erase d).card := erase_card_ge _ _ 2 (hB j)
    obtain ⟨b, hb, hbc⟩ := choose_distinct2 _ he c
    exact ⟨b, Finset.mem_of_mem_erase hb, Finset.ne_of_mem_erase hb, hbc⟩
  choose b hb hbd hbc using hb
  exact ⟨fun _ => d, b, fun _ => c, hd, hb, fun _ => hc,
    fun _ j => Ne.symm (hbd j), fun _ _ => Ne.symm hcd, fun j _ => hbc j⟩

private theorem colourPairLeft331 {α : Type*} [DecidableEq α]
    (A B : Fin 3 → Finset α) (S : Finset α)
    (hA : ∀ i, 3 ≤ (A i).card) (hB : ∀ j, 3 ≤ (B j).card) (hS : 3 ≤ S.card)
    (d : α) (i j : Fin 3) (hij : i ≠ j) (hi : d ∈ A i) (hj : d ∈ A j) :
    ThreePartLists A B (fun _ : Unit => S) := by
  classical
  by_cases hBfull : ∀ l, d ∈ B l
  · exact (colourWholePart B A S hA (by omega) d hBfull).swap
  by_cases hAfull : ∀ l, d ∈ A l
  · exact colourWholePart A B S hB (by omega) d hAfull
  push Not at hAfull hBfull
  obtain ⟨r, hr⟩ := hAfull
  obtain ⟨s, hs⟩ := hBfull
  have hri : r ≠ i := fun h => hr (h ▸ hi)
  have hrj : r ≠ j := fun h => hr (h ▸ hj)
  let D : Fin 3 → Finset α := fun l => (B l).erase d
  have hD (l : Fin 3) : 2 ≤ (D l).card := erase_card_ge _ _ 2 (hB l)
  have hcount : ((Finset.univ : Finset (Fin 3)).filter fun l => (D l).card = 2).card ≤ 2 := by
    have hsub : ((Finset.univ : Finset (Fin 3)).filter fun l => (D l).card = 2) ⊆
        Finset.univ.erase s := by
      intro l hl
      apply Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      have htwo := (Finset.mem_filter.mp hl).2
      simp only [D, Finset.erase_eq_of_notMem hs] at htwo
      have := hB l
      omega
    exact (Finset.card_le_card hsub).trans (by simp [Finset.card_erase_of_mem])
  obtain ⟨x, hx, y, hy, hxy, hb⟩ := choose_pair_avoiding_two_blockers
    (A r) (S.erase d) D (hA r) (erase_card_ge _ _ 2 hS) hD hcount
  choose b hb hbx hby using hb
  let a : Fin 3 → α := fun l => if l = r then x else d
  have leftok (l : Fin 3) : a l ∈ A l := by
    by_cases hl : l = r
    · subst l; simpa [a] using hx
    · have aux : ∀ i j r l : Fin 3, i ≠ j → r ≠ i → r ≠ j → l ≠ r → l = i ∨ l = j := by decide
      have hil := aux i j r l hij hri hrj hl
      rcases hil with rfl | rfl
      · simpa [a, hl] using hi
      · simpa [a, hl] using hj
  refine ⟨a, b, fun _ => y, leftok, fun l => Finset.mem_of_mem_erase (hb l),
    fun _ => Finset.mem_of_mem_erase hy, ?_, ?_, fun l _ => hby l⟩
  · intro l m
    by_cases hl : l = r
    · simpa [a, hl] using Ne.symm (hbx m)
    · simpa [a, hl] using Ne.symm (Finset.ne_of_mem_erase (hb m))
  · intro l _
    by_cases hl : l = r
    · simpa [a, hl] using hxy
    · simpa [a, hl] using Ne.symm (Finset.ne_of_mem_erase hy)

private theorem threePartLists_of_disjoint {ι κ μ α : Type*} [Fintype ι] [Fintype κ]
    [Fintype μ] [DecidableEq α] (A : ι → Finset α) (B : κ → Finset α) (C : μ → Finset α)
    (hA : ∀ i, 3 ≤ (A i).card) (hB : ∀ j, 3 ≤ (B j).card) (hC : ∀ k, 3 ≤ (C k).card)
    (hAd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hBd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hCd : ∀ i j, i ≠ j → Disjoint (C i) (C j)) : ThreePartLists A B C := by
  classical
  let parts : ι ⊕ κ ⊕ μ → Fin 3
    | .inl _ => 0
    | .inr (.inl _) => 1
    | .inr (.inr _) => 2
  let L : ι ⊕ κ ⊕ μ → Finset α
    | .inl i => A i
    | .inr (.inl j) => B j
    | .inr (.inr k) => C k
  have hL (v : ι ⊕ κ ⊕ μ) : 3 ≤ (L v).card := by
    rcases v with i | (j | k)
    exacts [hA i, hB j, hC k]
  have hdis (v w : ι ⊕ κ ⊕ μ) (hvw : v ≠ w) (he : parts v = parts w) : Disjoint (L v) (L w) := by
    rcases v with i | (j | k) <;> rcases w with i' | (j' | k') <;>
      simp [parts] at he
    · exact hAd _ _ (fun e => hvw (congrArg Sum.inl e))
    · exact hBd _ _ (fun e => hvw (congrArg (fun t : κ => Sum.inr (Sum.inl t)) e))
    · exact hCd _ _ (fun e => hvw (congrArg (fun t : μ => Sum.inr (Sum.inr t)) e))
  obtain ⟨f, hf, hproper⟩ := threePartColouring_of_disjoint_lists parts L hL hdis
  exact ⟨fun i => f (.inl i), fun j => f (.inr (.inl j)), fun k => f (.inr (.inr k)),
    fun i => hf _, fun j => hf _, fun k => hf _,
    fun i j => hproper (Sum.inl i) (Sum.inr (Sum.inl j)) (by change (0 : Fin 3) ≠ 1; decide),
    fun i k => hproper (Sum.inl i) (Sum.inr (Sum.inr k)) (by change (0 : Fin 3) ≠ 2; decide),
    fun j k => hproper (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr k)) (by change (1 : Fin 3) ≠ 2; decide)⟩

/-- The complete multipartite graph `K_{3,3,1}` is 3-list-colourable. -/
public theorem chooseLists331 {α : Type*} [DecidableEq α] (A B : Fin 3 → Finset α)
    (S : Finset α) (hA : ∀ i, 3 ≤ (A i).card) (hB : ∀ j, 3 ≤ (B j).card)
    (hS : 3 ≤ S.card) : ThreePartLists A B (fun _ : Unit => S) := by
  classical
  by_cases hAd : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  · by_cases hBd : ∀ i j, i ≠ j → Disjoint (B i) (B j)
    · exact threePartLists_of_disjoint A B _ hA hB (fun _ => hS) hAd hBd
        (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
    · push Not at hBd
      obtain ⟨i, j, hij, h⟩ := hBd
      obtain ⟨d, hi, hj⟩ := Finset.not_disjoint_iff.mp h
      exact (colourPairLeft331 B A S hB hA hS d i j hij hi hj).swap
  · push Not at hAd
    obtain ⟨i, j, hij, h⟩ := hAd
    obtain ⟨d, hi, hj⟩ := Finset.not_disjoint_iff.mp h
    exact colourPairLeft331 A B S hA hB hS d i j hij hi hj

public theorem ThreePartLists.rotate {ι κ μ α : Type*} [DecidableEq α]
    {A : ι → Finset α} {B : κ → Finset α} {C : μ → Finset α} :
    ThreePartLists A B C → ThreePartLists B C A := by
  rintro ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
  exact ⟨b, c, a, hb, hc, ha, hbc, fun j i => Ne.symm (hab i j), fun k i => Ne.symm (hac i k)⟩

private theorem colourAfterPair {κ μ α : Type*} [DecidableEq α]
    (A : Fin 3 → Finset α) (B : κ → Finset α) (C : μ → Finset α)
    (d : α) (i j : Fin 3) (hij : i ≠ j) (hi : d ∈ A i) (hj : d ∈ A j)
    (hRest : ∀ r, ThreePartLists (fun _ : Unit => A r)
      (fun t => (B t).erase d) (fun t => (C t).erase d)) :
    ThreePartLists A B C := by
  classical
  have aux : ∀ i j : Fin 3, i ≠ j → ∃ r : Fin 3, r ≠ i ∧ r ≠ j := by decide
  obtain ⟨r, hri, hrj⟩ := aux i j hij
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := hRest r
  let f : Fin 3 → α := fun l => if l = r then a () else d
  have hrest : ∀ l : Fin 3, l ≠ r → l = i ∨ l = j := by
    have hf : ∀ i j r l : Fin 3, i ≠ j → r ≠ i → r ≠ j → l ≠ r → l = i ∨ l = j := by decide
    exact fun l => hf i j r l hij hri hrj
  refine ⟨f, b, c, ?_, fun t => Finset.mem_of_mem_erase (hb t),
    fun t => Finset.mem_of_mem_erase (hc t), ?_, ?_, hbc⟩
  · intro l
    by_cases hl : l = r
    · subst l; simpa [f] using ha ()
    rcases hrest l hl with rfl | rfl
    · simpa [f, hl] using hi
    · simpa [f, hl] using hj
  · intro l m
    by_cases hl : l = r
    · simpa [f, hl] using hab () m
    · simpa [f, hl] using Ne.symm (Finset.ne_of_mem_erase (hb m))
  · intro l m
    by_cases hl : l = r
    · simpa [f, hl] using hac () m
    · simpa [f, hl] using Ne.symm (Finset.ne_of_mem_erase (hc m))

private theorem colour333_overlap_left {α : Type*} [DecidableEq α] (A B C : Fin 3 → Finset α)
    (hA : ∀ i, 4 ≤ (A i).card) (hB : ∀ j, 4 ≤ (B j).card) (hC : ∀ k, 4 ≤ (C k).card)
    (h : ¬ (∀ i j, i ≠ j → Disjoint (A i) (A j))) : ThreePartLists A B C := by
  push Not at h
  obtain ⟨i, j, hij, h⟩ := h
  obtain ⟨d, hi, hj⟩ := Finset.not_disjoint_iff.mp h
  apply colourAfterPair A B C d i j hij hi hj
  intro r
  exact (chooseLists331 _ _ (A r) (fun j => erase_card_ge _ _ 3 (hB j))
    (fun k => erase_card_ge _ _ 3 (hC k)) (le_trans (by decide) (hA r))).rotate.rotate

/-- The complete multipartite graph `K_{3,3,3}` is 4-list-colourable. -/
public theorem chooseLists333 {α : Type*} [DecidableEq α] (A B C : Fin 3 → Finset α)
    (hA : ∀ i, 4 ≤ (A i).card) (hB : ∀ j, 4 ≤ (B j).card) (hC : ∀ k, 4 ≤ (C k).card) :
    ThreePartLists A B C := by
  classical
  by_cases hAd : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  · by_cases hBd : ∀ i j, i ≠ j → Disjoint (B i) (B j)
    · by_cases hCd : ∀ i j, i ≠ j → Disjoint (C i) (C j)
      · exact threePartLists_of_disjoint A B C (fun i => le_trans (by decide) (hA i))
          (fun j => le_trans (by decide) (hB j)) (fun k => le_trans (by decide) (hC k)) hAd hBd hCd
      · exact (colour333_overlap_left C A B hC hA hB hCd).rotate
    · exact (colour333_overlap_left B C A hB hC hA hBd).rotate.rotate
  · exact colour333_overlap_left A B C hA hB hC hAd

private theorem colour322_whole_middle {α : Type*} [DecidableEq α]
    (A : Fin 3 → Finset α) (B C : Fin 2 → Finset α)
    (hA : ∀ i, 3 ≤ (A i).card) (hC : ∀ k, 3 ≤ (C k).card)
    (d : α) (hd : ∀ j, d ∈ B j) : ThreePartLists A B C := by
  classical
  let D : Fin 3 → Finset α := fun i => (A i).erase d
  obtain ⟨x, hx, y, hy, ha⟩ := choose_pair_bipartite_two_lists
    ((C 0).erase d) ((C 1).erase d) D (by simp)
    (erase_card_ge _ _ 2 (hC 0)) (erase_card_ge _ _ 2 (hC 1))
    (fun i => erase_card_ge _ _ 2 (hA i))
  choose a ha hax hay using ha
  let c : Fin 2 → α := fun k => if k = 0 then x else y
  have hc (k) : c k ∈ (C k).erase d := by
    fin_cases k <;> simp [c, hx, hy]
  refine ⟨a, fun _ => d, c, fun i => Finset.mem_of_mem_erase (ha i), hd,
    fun k => Finset.mem_of_mem_erase (hc k), fun i _ => Finset.ne_of_mem_erase (ha i),
    ?_, fun _ k => Ne.symm (Finset.ne_of_mem_erase (hc k))⟩
  intro i k
  fin_cases k <;> simp [c, hax, hay]

private theorem colour322_whole_pair {α : Type*} [DecidableEq α]
    (A : Fin 3 → Finset α) (B C : Fin 2 → Finset α)
    (hA : ∀ i, 3 ≤ (A i).card) (hC : ∀ k, 3 ≤ (C k).card)
    (h : ¬ (∀ i j, i ≠ j → Disjoint (B i) (B j))) : ThreePartLists A B C := by
  push Not at h
  obtain ⟨i, j, hij, h⟩ := h
  obtain ⟨d, hi, hj⟩ := Finset.not_disjoint_iff.mp h
  apply colour322_whole_middle A B C hA hC d
  have aux : ∀ i j l : Fin 2, i ≠ j → l = i ∨ l = j := by decide
  intro k
  rcases aux i j k hij with rfl | rfl <;> assumption

private abbrev V122 := Unit ⊕ Fin 2 ⊕ Fin 2

private theorem cut122 (s : Finset V122) :
    s.card ≤ 2 ∨ (s.card = 3 ∧ Sum.inl () ∈ s) ∨
    (Sum.inr (Sum.inl 0) ∈ s ∧ Sum.inr (Sum.inl 1) ∈ s) ∨
    (Sum.inr (Sum.inr 0) ∈ s ∧ Sum.inr (Sum.inr 1) ∈ s) := by
  have h : ∀ t : Finset V122,
      t.card ≤ 2 ∨ (t.card = 3 ∧ Sum.inl () ∈ t) ∨
      (Sum.inr (Sum.inl 0) ∈ t ∧ Sum.inr (Sum.inl 1) ∈ t) ∨
      (Sum.inr (Sum.inr 0) ∈ t ∧ Sum.inr (Sum.inr 1) ∈ t) := by decide +kernel
  exact h s

private theorem colourRest122 {α : Type*} [DecidableEq α]
    (A : Finset α) (B C : Fin 2 → Finset α)
    (hA : 3 ≤ A.card) (hB : ∀ i, 2 ≤ (B i).card) (hC : ∀ i, 2 ≤ (C i).card)
    (hb : 5 ≤ (B 0 ∪ B 1).card) (hc : 5 ≤ (C 0 ∪ C 1).card) :
    ThreePartLists (fun _ : Unit => A) B C := by
  classical
  let L : V122 → Finset α
    | .inl _ => A
    | .inr (.inl i) => B i
    | .inr (.inr i) => C i
  have hL (i) : 2 ≤ (L i).card := by
    rcases i with i | (i | i)
    exacts [le_trans (by decide) hA, hB i, hC i]
  have hHall (s : Finset V122) : s.card ≤ (s.biUnion L).card := by
    have hs (v : V122) (hv : v ∈ s) : (L v).card ≤ (s.biUnion L).card :=
      Finset.card_le_card (fun _ h => Finset.mem_biUnion.mpr ⟨v, hv, h⟩)
    have hs' (v w : V122) (hv : v ∈ s) (hw : w ∈ s) :
        (L v ∪ L w).card ≤ (s.biUnion L).card := by
      apply Finset.card_le_card
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact Finset.mem_biUnion.mpr ⟨v, hv, ha⟩
      · exact Finset.mem_biUnion.mpr ⟨w, hw, ha⟩
    have hle5 : s.card ≤ 5 := (Finset.card_le_univ s).trans (by decide)
    rcases cut122 s with h2 | ⟨h3, hmem⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · by_cases ha : s.Nonempty
      · obtain ⟨v, hv⟩ := ha
        exact (h2.trans (hL v)).trans (hs v hv)
      · simp [Finset.not_nonempty_iff_eq_empty.mp ha]
    · rw [h3]
      exact hA.trans (hs _ hmem)
    · exact hle5.trans (hb.trans (hs' _ _ h0 h1))
    · exact hle5.trans (hc.trans (hs' _ _ h0 h1))
  obtain ⟨f, hfi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp hHall
  refine ⟨fun i => f (.inl i), fun j => f (.inr (.inl j)), fun k => f (.inr (.inr k)),
    fun _ => hf _, fun _ => hf _, fun _ => hf _, ?_, ?_, ?_⟩
  · intro i j e
    have h : (Sum.inl i : V122) = Sum.inr (Sum.inl j) := hfi e
    cases h
  · intro i k e
    have h : (Sum.inl i : V122) = Sum.inr (Sum.inr k) := hfi e
    cases h
  · intro j k e
    have h : (Sum.inr (Sum.inl j) : V122) = Sum.inr (Sum.inr k) := hfi e
    have he : (Sum.inl j : Fin 2 ⊕ Fin 2) = Sum.inr k := Sum.inr.inj h
    cases he

private theorem erased_union_bound {α : Type*} [DecidableEq α] (X Y : Finset α)
    (d : α) (hX : 3 ≤ X.card) (hY : 3 ≤ Y.card) (hdis : Disjoint X Y) :
    5 ≤ (X.erase d ∪ Y.erase d).card := by
  have h6 : 6 ≤ (X ∪ Y).card := by rw [Finset.card_union_of_disjoint hdis]; omega
  have heq : X.erase d ∪ Y.erase d = (X ∪ Y).erase d := by
    ext a
    simp only [Finset.mem_union, Finset.mem_erase]
    tauto
  rw [heq]
  exact erase_card_ge _ _ 5 h6

/-- The complete multipartite graph `K_{3,2,2}` is 3-list-colourable. -/
public theorem chooseLists322 {α : Type*} [DecidableEq α]
    (A : Fin 3 → Finset α) (B C : Fin 2 → Finset α)
    (hA : ∀ i, 3 ≤ (A i).card) (hB : ∀ j, 3 ≤ (B j).card) (hC : ∀ k, 3 ≤ (C k).card) :
    ThreePartLists A B C := by
  classical
  by_cases hBd : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  · by_cases hCd : ∀ i j, i ≠ j → Disjoint (C i) (C j)
    · by_cases hAd : ∀ i j, i ≠ j → Disjoint (A i) (A j)
      · exact threePartLists_of_disjoint A B C hA hB hC hAd hBd hCd
      · push Not at hAd
        obtain ⟨i, j, hij, h⟩ := hAd
        obtain ⟨d, hi, hj⟩ := Finset.not_disjoint_iff.mp h
        apply colourAfterPair A B C d i j hij hi hj
        intro r
        exact colourRest122 (A r) _ _ (hA r)
          (fun k => erase_card_ge _ _ 2 (hB k)) (fun k => erase_card_ge _ _ 2 (hC k))
          (erased_union_bound _ _ d (hB 0) (hB 1) (hBd 0 1 (by decide)))
          (erased_union_bound _ _ d (hC 0) (hC 1) (hCd 0 1 (by decide)))
    · exact (colour322_whole_pair A C B hA hB hCd).swap.rotate
  · exact colour322_whole_pair A B C hA hC hBd

end EFLF3
