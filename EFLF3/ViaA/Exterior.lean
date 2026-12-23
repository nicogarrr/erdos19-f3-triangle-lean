module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic

@[expose] public section

set_option linter.unusedSectionVars false

namespace EFLF3.ViaA

open Finset

section Exterior

variable {P C L : Type*} [DecidableEq P] [DecidableEq C] [DecidableEq L]

/-- The pair property, restricted to any stage of the construction. -/
def PairLinear (f : L → Finset P) (family : Finset L) : Prop :=
  ∀ ⦃i⦄, i ∈ family → ∀ ⦃j⦄, j ∈ family → ∀ ⦃x y⦄, x ≠ y →
    x ∈ f i → y ∈ f i → x ∈ f j → y ∈ f j → i = j

/-- Through a fixed point, the other-point contact sets are disjoint. -/
theorem contact_disjoint {f : L → Finset P} {s : Finset L} {p : P}
    (hlin : PairLinear f s) (hp : ∀ i ∈ s, p ∈ f i) :
    (s : Set L).PairwiseDisjoint (fun i => (f i).erase p) := by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro x hxi hxj
  obtain ⟨hx, hxi⟩ := Finset.mem_erase.mp hxi
  exact hij (hlin hi hj hx hxi (hp i hi) (Finset.mem_erase.mp hxj).2 (hp j hj))

/-- Count contact sets with a weaker charge on one distinguished subfamily. -/
theorem charged_contact_bound (f : L → Finset P) (s m : Finset L) (p : P)
    (domain : Finset P) (small large : ℕ)
    (hlin : PairLinear f s) (hp : ∀ i ∈ s, p ∈ f i) (hms : m ⊆ s)
    (hdom : ∀ i ∈ s, (f i).erase p ⊆ domain)
    (hlow : ∀ i ∈ m, small ≤ ((f i).erase p).card)
    (hhigh : ∀ i ∈ s \ m, large ≤ ((f i).erase p).card) :
    m.card * small + (s \ m).card * large ≤ domain.card := by
  calc
    _ = (∑ _i ∈ m, small) + ∑ _i ∈ s \ m, large := by simp [Nat.mul_comm]
    _ ≤ (∑ i ∈ m, ((f i).erase p).card) + ∑ i ∈ s \ m, ((f i).erase p).card :=
      Nat.add_le_add (Finset.sum_le_sum hlow) (Finset.sum_le_sum hhigh)
    _ = ∑ i ∈ s, ((f i).erase p).card := by
      rw [Nat.add_comm, Finset.sum_sdiff hms]
    _ = (s.biUnion (fun i => (f i).erase p)).card :=
      (Finset.card_biUnion (contact_disjoint hlin hp)).symm
    _ ≤ domain.card := Finset.card_le_card (Finset.biUnion_subset.mpr hdom)

/-- At a core leaf, an earlier line cannot use the current exterior point.
Its nonempty exterior trace is disjoint from the traces of the other such lines. -/
theorem previous_lines_at_leaf (f : L → Finset P) (s : Finset L) (p x : P)
    (E : Finset P) (hlin : PairLinear f s)
    (hx : ∀ i ∈ s, x ∈ f i) (hne : ∀ i ∈ s, p ∉ f i)
    (hxE : x ∉ E) (h_ext : ∀ i ∈ s, ((f i) ∩ E).Nonempty) :
    s.card ≤ (E.erase p).card := by
  classical
  let g : L → P := fun i => if h : ((f i) ∩ E).Nonempty then h.choose else x
  have hg : ∀ i ∈ s, g i ∈ f i ∩ E := by
    intro i hi
    simpa only [g, dite_eq_left (h_ext i hi)] using (h_ext i hi).choose_spec
  have hinj : (s : Set L).InjOn g := by
    intro i hi j hj hij
    have hgi := Finset.mem_inter.mp (hg i hi)
    have hgj := Finset.mem_inter.mp (hg j hj)
    exact hlin hi hj (fun (h : g i = x) => hxE (h ▸ hgi.2)) hgi.1 (hx i hi)
      (hij ▸ hgj.1) (hx j hj)
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro e he
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_erase.mpr ⟨fun h => hne i hi (h ▸ (Finset.mem_inter.mp (hg i hi)).1),
    (Finset.mem_inter.mp (hg i hi)).2⟩

/-- A fixed nonanchor colour covers at most six leaves of a row: only the other
exterior points are available to its disjoint lines, and each line has at most
three core points. -/
theorem one_colour_leaf_bound (f : L → Finset P) (s : Finset L) (p : P)
    (E : Finset P) (hE : E.card = 3) (hp : p ∈ E)
    (hd : (s : Set L).PairwiseDisjoint f)
    (h_ext : ∀ i ∈ s, (f i ∩ E).Nonempty)
    (hne : ∀ i ∈ s, p ∉ f i) (hcore : ∀ i ∈ s, (f i \ E).card ≤ 3) :
    (s.biUnion (fun i => f i \ E)).card ≤ 6 := by
  have ht : (s : Set L).PairwiseDisjoint (fun i => f i ∩ E) := by
    intro i hi j hj hij
    exact (hd hi hj hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsub : s.biUnion (fun i => f i ∩ E) ⊆ E.erase p := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxi, hxE⟩ := Finset.mem_inter.mp hxi
    exact Finset.mem_erase.mpr ⟨fun h => hne i hi (h ▸ hxi), hxE⟩
  have he : (E.erase p).card = 2 := by rw [Finset.card_erase_of_mem hp, hE]
  have hse : s.card ≤ 2 := by
    have hsum : s.card ≤ ∑ i ∈ s, (f i ∩ E).card := by
      simpa using (Finset.sum_le_sum (fun i hi => Finset.card_pos.mpr (h_ext i hi)) :
        (∑ _i ∈ s, 1) ≤ ∑ i ∈ s, (f i ∩ E).card)
    exact hsum.trans (by simpa only [Finset.card_biUnion ht, he] using Finset.card_le_card hsub)
  have h := Finset.card_biUnion_le_card_mul s (fun i => f i \ E) 3 hcore
  omega

/-- Row counts. Each previous long line spends at least two contacts, while the
multiexterior family may spend one contact outside the core before being charged. -/
theorem exterior_row_count (pairs l m : ℕ) (hm : m ≤ l)
    (hcore : pairs + m + 2 * (l - m) ≤ 12) :
    pairs + 2 * l ≤ 12 + m ∧ pairs ≤ 12 - 2 * l + m := by omega

/-- At most two previous multiexterior lines can contain a fixed exterior point. -/
theorem exterior_multi_count (f : L → Finset P) (s : Finset L) (p : P)
    (E : Finset P) (hE : E.card = 3) (hpE : p ∈ E) (hlin : PairLinear f s)
    (hp : ∀ i ∈ s, p ∈ f i) (hmulti : ∀ i ∈ s, ((f i).erase p ∩ E).Nonempty) :
    s.card ≤ 2 := by
  classical
  let g : L → P := fun i => if h : ((f i).erase p ∩ E).Nonempty then h.choose else p
  have hg : ∀ i ∈ s, g i ∈ (f i).erase p ∩ E := by
    intro i hi
    simpa only [g, dite_eq_left (hmulti i hi)] using (hmulti i hi).choose_spec
  have hinj : (s : Set L).InjOn g := by
    intro i hi j hj hij
    have hgi := Finset.mem_erase.mp (Finset.mem_inter.mp (hg i hi)).1
    have hgj := Finset.mem_erase.mp (Finset.mem_inter.mp (hg j hj)).1
    exact hlin hi hj hgi.1 hgi.2 (hp i hi) (hij ▸ hgj.2) (hp j hj)
  rw [← Finset.card_image_of_injOn hinj, ← show (E.erase p).card = 2 by
    rw [Finset.card_erase_of_mem hpE, hE]]
  apply Finset.card_le_card
  intro e he
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_inter.mp (hg i hi)).1).1,
    (Finset.mem_inter.mp (hg i hi)).2⟩

/-- A current single-exterior quadruple leaves at most four previously coloured
lines at its exterior point and two at each of its other points. -/
theorem quad_forbidden_bound (m q corePrior : ℕ)
    (hm : m ≤ 2) (hcontacts : 2 * m + 3 * q ≤ 11)
    (hcore : corePrior ≤ 3 * 2) : m + q + corePrior ≤ 10 := by omega

/-- The corresponding bound for a current single-exterior triple. -/
theorem triple_forbidden_bound (prior corePrior : ℕ)
    (hcontacts : 2 * prior ≤ 12) (hcore : corePrior ≤ 2 * 2) :
    prior + corePrior ≤ 10 := by omega

/-- Hall's theorem for the row palette. The large-set hypothesis will be supplied
by `one_colour_leaf_bound`: a single colour is absent at at most six leaves. -/
theorem exterior_row_hall [Fintype P] (palette : Finset C) (forbidden : P → Finset C)
    (l m : ℕ) (hm : m ≤ l) (hm2 : m ≤ 2) (hl : l ≤ 12)
    (hpal : palette.card = 12 - l)
    (hrow : Fintype.card P + 2 * l ≤ 12 + m)
    (hf : ∀ x, (forbidden x).card ≤ 2)
    (hlarge : ∀ c ∈ palette, ∀ s : Finset P, 7 ≤ s.card → ∃ x ∈ s, c ∉ forbidden x) :
    ∃ g : P → C, Function.Injective g ∧ ∀ x, g x ∈ palette ∧ g x ∉ forbidden x := by
  classical
  let list : P → Finset C := fun x => palette \ forbidden x
  have hlist (x : P) : 10 - l ≤ (list x).card := by
    have h := Finset.card_sdiff_add_card_eq_card (show palette ∩ forbidden x ⊆ palette from Finset.inter_subset_left)
    have he : palette \ (palette ∩ forbidden x) = list x := by
      ext c
      simp only [list, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have htwo := (Finset.card_le_card (show palette ∩ forbidden x ⊆ forbidden x from Finset.inter_subset_right)).trans (hf x)
    rw [he, hpal] at h
    omega
  obtain ⟨g, hgi, hgl⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective list).mp (by
    intro s
    by_cases hempty : s.Nonempty
    · obtain ⟨x, hx⟩ := hempty
      have hsmall := (hlist x).trans (Finset.card_le_card (Finset.subset_biUnion_of_mem list hx))
      by_cases hL : 5 ≤ l
      · have htot := Finset.card_le_univ s
        omega
      · by_cases hS : 7 ≤ s.card
        · have hs : palette ⊆ s.biUnion list := by
            intro c hc
            obtain ⟨y, hy, hcy⟩ := hlarge c hc s hS
            exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_sdiff.mpr ⟨hc, hcy⟩⟩
          have htot := Finset.card_le_univ s
          have hcards := Finset.card_le_card hs
          omega
        · omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hempty])
  exact ⟨g, hgi, fun x => Finset.mem_sdiff.mp (hgl x)⟩

end Exterior
end EFLF3.ViaA
