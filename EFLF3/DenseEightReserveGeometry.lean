module

public import EFLF3.DenseEightGreedy
import Mathlib.Tactic

namespace EFLF3.Triangle

variable {S : LinearSpace} (tr : Triangle S)

/-- A contact is safe for a reserve when no second private point lies on it. -/
@[expose] public def reserveGood (x : Point) (a : Fin 3) : Prop :=
  ∀ j : Fin 3, ∀ y ∈ tr.privatePart j, y ∈ tr.rowLine x a → y = x

private theorem priv_not_out (i : Fin 3) {x : Point} (hx : x ∈ tr.privatePart i) : x ∉ tr.outside :=
  Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i) (tr.privatePart_subset_anchorAt i hx)

private theorem row_pair_symmetric {x y : Point} (hx : x ∉ tr.outside) (hy : y ∉ tr.outside)
    (a : Fin 3) : y ∈ tr.rowLine x a ↔ x ∈ tr.rowLine y a := by
  have hs (z : Point) (hz : z ∉ tr.outside) := tr.rowLine_spec hz a
  constructor
  · intro hxy
    have he := S.pair_unique (show y ≠ tr.exteriorPoint a from fun h => hy (h.symm ▸ tr.exteriorPoint_mem a)) (hs x hx).1 (hs y hy).1
      hxy (hs x hx).2.2 (hs y hy).2.1 (hs y hy).2.2
    exact he ▸ (hs x hx).2.1
  · intro hyx
    have he := S.pair_unique (show x ≠ tr.exteriorPoint a from fun h => hx (h.symm ▸ tr.exteriorPoint_mem a)) (hs y hy).1 (hs x hx).1
      hyx (hs y hy).2.2 (hs x hx).2.1 (hs x hx).2.2
    exact he ▸ (hs y hy).2.1

private theorem same_pair_unique_row {x y : Point} (hx : x ∉ tr.outside)
    (hxy : x ≠ y) (hs : tr.allRowsSeparate x)
    {a b : Fin 3} (ha : y ∈ tr.rowLine x a) (hb : y ∈ tr.rowLine x b) : a = b :=
  hs (S.pair_unique hxy (tr.rowLine_spec hx a).1 (tr.rowLine_spec hx b).1
    (tr.rowLine_spec hx a).2.1 ha (tr.rowLine_spec hx b).2.1 hb)

private theorem eight_high_good (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 4).image (actCore p))
    {i : Fin 3} {x : Point} (hx : x ∈ tr.privatePart i) (hHigh : x ≠ tr.eightLowPoint p i) (a : Fin 3) :
    tr.reserveGood x a := by
  intro j y hy hyL
  by_contra hn
  obtain ⟨hS,hxL,heL⟩ := tr.rowLine_spec (tr.priv_not_out i hx) a
  exact hHigh (tr.eight_cross_on_exterior_low p hNorm hS heL (tr.exteriorPoint_mem a)
    hxL hyL (fun hh => hn hh.symm) hx hy).1

private theorem eight_low_good_of_avoid (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 4).image (actCore p))
    (i j k : Fin 3) (hCover : ∀ t : Fin 3, t = i ∨ t = j ∨ t = k) (a : Fin 3)
    (hj : tr.eightLowPoint p j ∉ tr.rowLine (tr.eightLowPoint p i) a)
    (hk : tr.eightLowPoint p k ∉ tr.rowLine (tr.eightLowPoint p i) a) :
    tr.reserveGood (tr.eightLowPoint p i) a := by
  intro t y hy hyL
  by_contra hn
  have hx : tr.eightLowPoint p i ∈ tr.privatePart i := tr.privatePoint_mem i _
  obtain ⟨hS,hxL,heL⟩ := tr.rowLine_spec (tr.priv_not_out i hx) a
  have he := (tr.eight_cross_on_exterior_low p hNorm hS heL (tr.exteriorPoint_mem a)
    hxL hyL (fun hh => hn hh.symm) hx hy).2
  rcases hCover t with rfl | rfl | rfl
  · exact hn he
  · exact hj (he ▸ hyL)
  · exact hk (he ▸ hyL)

private theorem three_labels (i j : Fin 3) (hij : i ≠ j) :
    ∃ k : Fin 3, i ≠ k ∧ j ≠ k ∧ (∀ t : Fin 3, t = i ∨ t = j ∨ t = k) := by
  exact (by decide +kernel : ∀ i j : Fin 3, i ≠ j →
    ∃ k : Fin 3, i ≠ k ∧ j ≠ k ∧ (∀ t : Fin 3, t = i ∨ t = j ∨ t = k)) i j hij

private theorem avoid_two_rows {x y z : Point} (hx : x ∉ tr.outside)
    (hxy : x ≠ y) (hxz : x ≠ z) (hs : tr.allRowsSeparate x) :
    ∃ a : Fin 3, y ∉ tr.rowLine x a ∧ z ∉ tr.rowLine x a := by
  classical
  let U := Finset.univ.filter fun a : Fin 3 => y ∈ tr.rowLine x a
  let V := Finset.univ.filter fun a : Fin 3 => z ∈ tr.rowLine x a
  have hU : U.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    exact fun a ha b hb => tr.same_pair_unique_row hx hxy hs (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hV : V.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    exact fun a ha b hb => tr.same_pair_unique_row hx hxz hs (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hUV := Finset.card_union_le U V
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (U ∪ V).card < (Finset.univ : Finset (Fin 3)).card by simp; omega)
  exact ⟨a,fun h => ha (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)),
    fun h => ha (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))⟩

private theorem avoid_two_rows_for_both {x y z : Point} (hx : x ∉ tr.outside) (hy : y ∉ tr.outside)
    (hz : z ∉ tr.outside) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hsx : tr.allRowsSeparate x) (hsy : tr.allRowsSeparate y) :
    ∃ a b : Fin 3, a ≠ b ∧ (y ∉ tr.rowLine x a ∧ z ∉ tr.rowLine x a) ∧
      (x ∉ tr.rowLine y b ∧ z ∉ tr.rowLine y b) := by
  classical
  obtain ⟨a,ha⟩ := tr.avoid_two_rows hx hxy hxz hsx
  obtain ⟨b,hb⟩ := tr.avoid_two_rows hy hxy.symm hyz hsy
  by_contra h
  have hab : a = b := Classical.byContradiction (fun hn => h ⟨a,b,hn,ha,hb⟩)
  subst b
  have hBadX (i : Fin 3) (hi : i ≠ a) : y ∈ tr.rowLine x i ∨ z ∈ tr.rowLine x i := by
    by_contra! hn
    exact h ⟨i,a,hi,hn,hb⟩
  have hBadY (i : Fin 3) (hi : i ≠ a) : x ∈ tr.rowLine y i ∨ z ∈ tr.rowLine y i := by
    by_contra! hn
    exact h ⟨a,i,hi.symm,ha,hn⟩
  obtain ⟨i,j,hi,hj,hij⟩ := (by decide +kernel : ∀ a : Fin 3,
    ∃ i j : Fin 3, i ≠ a ∧ j ≠ a ∧ i ≠ j) a
  have hKey (i j : Fin 3) (hj : j ≠ a) (hij : i ≠ j) (hYi : y ∈ tr.rowLine x i) : False := by
    have hXi := (tr.row_pair_symmetric hx hy i).mp hYi
    have hZj : z ∈ tr.rowLine x j := (hBadX j hj).resolve_left
      (fun hYj => hij (tr.same_pair_unique_row hx hxy hsx hYi hYj))
    have hZj' : z ∈ tr.rowLine y j := (hBadY j hj).resolve_left
      (fun hXj => hij (tr.same_pair_unique_row hy hxy.symm hsy hXi hXj))
    have hE := S.pair_unique (show z ≠ tr.exteriorPoint j from fun h => hz (h.symm ▸ tr.exteriorPoint_mem j))
      (tr.rowLine_spec hx j).1 (tr.rowLine_spec hy j).1 hZj (tr.rowLine_spec hx j).2.2
      hZj' (tr.rowLine_spec hy j).2.2
    exact hij (tr.same_pair_unique_row hx hxy hsx hYi (hE.symm ▸ (tr.rowLine_spec hy j).2.1))
  rcases hBadX i hi with hY | hZ
  · exact hKey i j hj hij hY
  · rcases hBadX j hj with hY | hZ'
    · exact hKey j i hi hij.symm hY
    · exact hij (tr.same_pair_unique_row hx hxz hsx hZ hZ')

public theorem eight_one_low_good (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 4).image (actCore p))
    (i : Fin 3) (hs : tr.allRowsSeparate (tr.eightLowPoint p i)) :
    ∃ a, tr.reserveGood (tr.eightLowPoint p i) a := by
  obtain ⟨j,hij⟩ := (by decide +kernel : ∀ i : Fin 3, ∃ j : Fin 3, i ≠ j) i
  obtain ⟨k,hik,_,hc⟩ := three_labels i j hij
  have hinj := tr.eightLowPoint_injective p
  obtain ⟨a,ha,hb⟩ := tr.avoid_two_rows (tr.priv_not_out i (tr.privatePoint_mem i _))
    (fun h => hij (hinj h)) (fun h => hik (hinj h)) hs
  exact ⟨a,tr.eight_low_good_of_avoid p hNorm i j k hc a ha hb⟩

public theorem eight_two_low_good (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 4).image (actCore p))
    (i j : Fin 3) (hij : i ≠ j) (hs : tr.allRowsSeparate (tr.eightLowPoint p i))
    (ht : tr.allRowsSeparate (tr.eightLowPoint p j)) :
    ∃ a b, a ≠ b ∧ tr.reserveGood (tr.eightLowPoint p i) a ∧ tr.reserveGood (tr.eightLowPoint p j) b := by
  obtain ⟨k,hik,hjk,hc⟩ := three_labels i j hij
  have hout (i : Fin 3) : tr.eightLowPoint p i ∉ tr.outside := tr.priv_not_out i (tr.privatePoint_mem i _)
  have hinj := tr.eightLowPoint_injective p
  obtain ⟨a,b,hab,⟨ha,ha'⟩,⟨hb,hb'⟩⟩ := tr.avoid_two_rows_for_both (hout i) (hout j) (hout k)
    (fun h => hij (hinj h)) (fun h => hik (hinj h)) (fun h => hjk (hinj h)) hs ht
  exact ⟨a,b,hab,tr.eight_low_good_of_avoid p hNorm i j k hc a ha ha',
    tr.eight_low_good_of_avoid p hNorm j i k (fun t => (hc t).elim (fun h => Or.inr (Or.inl h))
      (fun h => h.elim (fun hh => Or.inl hh) (fun hh => Or.inr (Or.inr hh)))) b hb hb'⟩


/-- The normalized fictitious transversals each contain a high point. -/
public theorem reserve_has_high (p : CoreAction) (r : Fin 3) :
    ∃ i, tr.privatePoint i (reserveLabel p r i) ≠ tr.eightLowPoint p i := by
  obtain ⟨j,hj⟩ := reserveTransversal_not_all_zero r
  have hs := Finite.injective_iff_surjective.mp (perm3_injective p.1)
  obtain ⟨i,hi⟩ := hs j
  refine ⟨i,?_⟩
  intro h
  have he := ((tr.privatePoint_eq_iff i i ..).mp h).2
  change coord (actCore p (reserveTransversal r)) i = coord (actCore p (0,0,0)) i at he
  rw [coord_sym,coord_sym,hi] at he
  have hzero : ∀ k : Fin 3, coord ((0,0,0) : CoreTriple) k = 0 := by decide +kernel
  exact hj ((perm3_injective _ he).trans (hzero j))

/-- For each reserve colour the eligible fictitious-transversal points can
be put in distinct rows, and every selected contact has only one private point. -/
public theorem eight_reserve_choice (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 4).image (actCore p)) (r : Fin 3) :
    ∃ row : Fin 3 → Fin 3, Function.Injective row ∧
      ∀ i, tr.allRowsSeparate (tr.privatePoint i (reserveLabel p r i)) →
        tr.reserveGood (tr.privatePoint i (reserveLabel p r i)) (row i) := by
  classical
  let x (i : Fin 3) := tr.privatePoint i (reserveLabel p r i)
  let U := Finset.univ.filter fun i : Fin 3 => x i = tr.eightLowPoint p i ∧ tr.allRowsSeparate (x i)
  have memU (i : Fin 3) : i ∈ U ↔ x i = tr.eightLowPoint p i ∧ tr.allRowsSeparate (x i) := by simp [U]
  have hOut (i : Fin 3) (hi : i ∉ U) (hs : tr.allRowsSeparate (x i)) (row : Fin 3) :
      tr.reserveGood (x i) row :=
    tr.eight_high_good p hNorm (tr.privatePoint_mem i _) (fun he => hi ((memU i).mpr ⟨he,hs⟩)) row
  obtain ⟨z,hz⟩ := tr.reserve_has_high p r
  have hCard : U.card ≤ 2 := by
    have hsub : U ⊆ (Finset.univ : Finset (Fin 3)).erase z := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨fun h => hz (h ▸ ((memU i).mp hi).1),Finset.mem_univ _⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have inject_one (i a : Fin 3) : ∃ u : Fin 3 → Fin 3, Function.Injective u ∧ u i = a := by
    exact ⟨Equiv.swap i a, (Equiv.swap i a).injective, Equiv.swap_apply_left i a⟩
  have inject_two (i j a b : Fin 3) (hij : i ≠ j) (hab : a ≠ b) :
      ∃ u : Fin 3 → Fin 3, Function.Injective u ∧ u i = a ∧ u j = b := by
    obtain ⟨k,hik,hjk,hk⟩ := three_labels i j hij
    obtain ⟨c,hac,hbc,_⟩ := three_labels a b hab
    let u (t : Fin 3) := if t = i then a else if t = j then b else c
    have hui : u i = a := by simp [u]
    have huj : u j = b := by simp [u,hij.symm]
    have huk : u k = c := by simp [u,hik.symm,hjk.symm]
    refine ⟨u,?_,hui,huj⟩
    intro t w h
    rcases hk t with rfl | rfl | rfl <;> rcases hk w with rfl | rfl | rfl <;>
      simp_all
  by_cases h2 : 1 < U.card
  · obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp h2
    have eqU : U = {i,j} := (Finset.eq_of_subset_of_card_le
      (show ({i,j} : Finset (Fin 3)) ⊆ U from by simp [Finset.insert_subset_iff,hi,hj])
      (by rw [Finset.card_pair hij]; exact hCard)).symm
    obtain ⟨a,b,hab,ha,hb⟩ := tr.eight_two_low_good p hNorm i j hij
      (((memU i).mp hi).1 ▸ ((memU i).mp hi).2) (((memU j).mp hj).1 ▸ ((memU j).mp hj).2)
    obtain ⟨u,hu,hui,huj⟩ := inject_two i j a b hij hab
    refine ⟨u,hu,?_⟩
    intro k hs
    change tr.reserveGood (x k) (u k)
    by_cases hk : k ∈ U
    · rw [eqU, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with h | h
      · subst k
        rw [hui,((memU i).mp hi).1]; exact ha
      · subst k
        rw [huj,((memU j).mp hj).1]; exact hb
    · exact hOut k hk hs (u k)
  · by_cases h1 : U.Nonempty
    · obtain ⟨i,hi⟩ := h1
      obtain ⟨a,ha⟩ := tr.eight_one_low_good p hNorm i (((memU i).mp hi).1 ▸ ((memU i).mp hi).2)
      obtain ⟨u,hu,hui⟩ := inject_one i a
      refine ⟨u,hu,?_⟩
      intro k hs
      change tr.reserveGood (x k) (u k)
      by_cases hk : k ∈ U
      · have : k = i := Finset.card_le_one.mp (by omega : U.card ≤ 1) k hk i hi
        subst k
        rw [hui,((memU i).mp hi).1]; exact ha
      · exact hOut k hk hs (u k)
    · exact ⟨id,fun _ _ h => h,fun i hs => hOut i (fun hi => h1 ⟨i,hi⟩) hs i⟩

private theorem secant_in_one_of_two_anchors {s : Point} (hs : s ∈ tr.secants)
    {i j : Fin 3} (hij : i ≠ j) : s ∈ tr.anchorAt i ∨ s ∈ tr.anchorAt j := by
  have hab : s = tr.ab → s ∈ tr.A ∧ s ∈ tr.B := by
    rintro rfl
    apply Finset.mem_inter.mp
    rw [tr.AB_inter]; simp
  have hbc : s = tr.bc → s ∈ tr.B ∧ s ∈ tr.C := by
    rintro rfl
    apply Finset.mem_inter.mp
    rw [tr.BC_inter]; simp
  have hca : s = tr.ca → s ∈ tr.C ∧ s ∈ tr.A := by
    rintro rfl
    apply Finset.mem_inter.mp
    rw [tr.CA_inter]; simp
  simp only [secants, Finset.mem_insert, Finset.mem_singleton] at hs
  fin_cases i <;> fin_cases j <;> simp only [anchorAt] at * <;>
    first | exact (hij rfl).elim | (rcases hs with h|h|h <;> first
      | exact Or.inl (hab h).1 | exact Or.inl (hab h).2 | exact Or.inl (hbc h).1
      | exact Or.inl (hbc h).2 | exact Or.inl (hca h).1 | exact Or.inl (hca h).2
      | exact Or.inr (hab h).1 | exact Or.inr (hab h).2 | exact Or.inr (hbc h).1
      | exact Or.inr (hbc h).2 | exact Or.inr (hca h).1 | exact Or.inr (hca h).2)

private theorem anchor_overlap_impossible {L : Line} (hL : L ∈ S.lines) {p : Point}
    (hpL : p ∈ L) (hp : p ∈ tr.outside) (i : Fin 3) {x y : Point}
    (hx : x ∈ tr.anchorAt i) (hy : y ∈ tr.anchorAt i) (hxL : x ∈ L) (hyL : y ∈ L)
    (hxy : x ≠ y) : False := by
  have he := S.pair_unique hxy hL (tr.anchorAt_mem i) hxL hyL hx hy
  exact Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i) (he ▸ hpL) hp

private theorem privatePoint_not_secant (i : Fin 3) (x : Fin 3) : tr.privatePoint i x ∉ tr.secants := by
  intro hs
  let p := tr.privatePoint i x
  have hp : p ∈ tr.privatePart i := tr.privatePoint_mem i x
  change p ∈ tr.secants at hs
  have hab : p = tr.ab → p ∈ tr.A ∧ p ∈ tr.B := by
    intro h
    rw [h]
    apply Finset.mem_inter.mp
    rw [tr.AB_inter]; simp
  have hbc : p = tr.bc → p ∈ tr.B ∧ p ∈ tr.C := by
    intro h
    rw [h]
    apply Finset.mem_inter.mp
    rw [tr.BC_inter]; simp
  have hca : p = tr.ca → p ∈ tr.C ∧ p ∈ tr.A := by
    intro h
    rw [h]
    apply Finset.mem_inter.mp
    rw [tr.CA_inter]; simp
  simp only [secants, Finset.mem_insert, Finset.mem_singleton] at hs
  fin_cases i
  · have hn := (Finset.mem_sdiff.mp hp).2
    exact hn (Finset.mem_union.mpr (hs.elim (fun h => Or.inl (hab h).2)
      (fun h => h.elim (fun h => Or.inl (hbc h).1) (fun h => Or.inr (hca h).1))))
  · have hn := (Finset.mem_sdiff.mp hp).2
    exact hn (Finset.mem_union.mpr (hs.elim (fun h => Or.inr (hab h).1)
      (fun h => h.elim (fun h => Or.inl (hbc h).2) (fun h => Or.inl (hca h).1))))
  · have hn := (Finset.mem_sdiff.mp hp).2
    exact hn (Finset.mem_union.mpr (hs.elim (fun h => Or.inl (hab h).1)
      (fun h => h.elim (fun h => Or.inr (hbc h).1) (fun h => Or.inl (hca h).2))))

/-- Good contacts in different rows and different private parts are disjoint. -/
public theorem distinct_rows_single_good_disjoint (i j u v a b : Fin 3) (hij : i ≠ j) (hab : a ≠ b)
    (hu : ∀ e ∈ tr.rowLine (tr.privatePoint i u) a, e ∈ tr.outside → e = tr.exteriorPoint a)
    (hv : ∀ e ∈ tr.rowLine (tr.privatePoint j v) b, e ∈ tr.outside → e = tr.exteriorPoint b)
    (hgu : tr.reserveGood (tr.privatePoint i u) a) (hgv : tr.reserveGood (tr.privatePoint j v) b) :
    Disjoint (tr.rowLine (tr.privatePoint i u) a) (tr.rowLine (tr.privatePoint j v) b) := by
  rw [Finset.disjoint_left]
  intro s hs1 hs2
  let x := tr.privatePoint i u
  let y := tr.privatePoint j v
  have hx := tr.priv_not_out i (tr.privatePoint_mem i u)
  have hy := tr.priv_not_out j (tr.privatePoint_mem j v)
  by_cases hs : s ∈ tr.outside
  · exact hab (tr.exteriorPoint_injective ((hu s hs1 hs).symm.trans (hv s hs2 hs)))
  have hX := tr.rowLine_spec hx a
  have hY := tr.rowLine_spec hy b
  by_cases hsc : s ∈ tr.secants
  · rcases tr.secant_in_one_of_two_anchors hsc hij with hsA | hsB
    · exact tr.anchor_overlap_impossible hX.1 hX.2.2 (tr.exteriorPoint_mem a) i
        (tr.privatePart_subset_anchorAt i (tr.privatePoint_mem i u)) hsA hX.2.1 hs1
        (fun h => tr.privatePoint_not_secant i u (h.symm ▸ hsc))
    · exact tr.anchor_overlap_impossible hY.1 hY.2.2 (tr.exteriorPoint_mem b) j
        (tr.privatePart_subset_anchorAt j (tr.privatePoint_mem j v)) hsB hY.2.1 hs2
        (fun h => tr.privatePoint_not_secant j v (h.symm ▸ hsc))
  · obtain ⟨k,hk⟩ := tr.exists_privatePart_of_not_outside_of_not_secant hs hsc
    exact hij ((tr.privatePoint_eq_iff i j u v).mp ((hgu k s hk hs1).symm.trans (hgv k s hk hs2))).1

public theorem distinct_rows_good_disjoint (i j u v a b : Fin 3) (hij : i ≠ j) (hab : a ≠ b)
    (hu : tr.allRowsSeparate (tr.privatePoint i u)) (hv : tr.allRowsSeparate (tr.privatePoint j v))
    (hgu : tr.reserveGood (tr.privatePoint i u) a) (hgv : tr.reserveGood (tr.privatePoint j v) b) :
    Disjoint (tr.rowLine (tr.privatePoint i u) a) (tr.rowLine (tr.privatePoint j v) b) :=
  tr.distinct_rows_single_good_disjoint i j u v a b hij hab
    (fun _ hL hE => tr.rowLine_exterior_unique (tr.priv_not_out i (tr.privatePoint_mem i u)) hu a hL hE)
    (fun _ hL hE => tr.rowLine_exterior_unique (tr.priv_not_out j (tr.privatePoint_mem j v)) hv b hL hE) hgu hgv

@[expose] public noncomputable def eightReserveLine (p : CoreAction) (row : Fin 3 → Fin 3 → Fin 3)
    (r i : Fin 3) : Line := tr.rowLine (tr.privatePoint i (reserveLabel p r i)) (row r i)

public theorem eightReserveLine_inj_on (p : CoreAction) (row : Fin 3 → Fin 3 → Fin 3)
    (hGood : ∀ r i, tr.allRowsSeparate (tr.privatePoint i (reserveLabel p r i)) →
      tr.reserveGood (tr.privatePoint i (reserveLabel p r i)) (row r i))
    {r i s j : Fin 3} (hi : tr.allRowsSeparate (tr.privatePoint i (reserveLabel p r i)))
    (h : tr.eightReserveLine p row r i = tr.eightReserveLine p row s j) : r = s ∧ i = j := by
  have hj := tr.rowLine_spec (tr.priv_not_out j (tr.privatePoint_mem j (reserveLabel p s j))) (row s j)
  have hJ : tr.privatePoint j (reserveLabel p s j) ∈ tr.eightReserveLine p row r i := h.symm ▸ hj.2.1
  have he := hGood r i hi j _ (tr.privatePoint_mem j _) hJ
  obtain ⟨rfl,he⟩ := (tr.privatePoint_eq_iff j i ..).mp he
  exact ⟨(reserveLabel_injective p j he).symm,rfl⟩

end EFLF3.Triangle
