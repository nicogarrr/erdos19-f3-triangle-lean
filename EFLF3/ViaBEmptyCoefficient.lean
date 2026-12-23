module

public import EFLF3.ViaBIndexedNumeral
public import EFLF3.ViaBCompact
import EFLF3.ViaBLocalCert0
import EFLF3.ViaBLocalCert1
import EFLF3.ViaBLocalCert2
import Mathlib.Tactic

@[expose] public section

namespace F3ViaB

open MvPolynomial

abbrev PackedGroup (n : Nat) := List (Fin n) × List (Nat × Int)

def packGroups {n : Nat} (gs : List (ConflictBlock n)) : List (PackedGroup n) :=
  gs.map fun (vs,es) => (vs,packedExpand es)

def cacheBounds {n : Nat} (gs : List (PackedGroup n)) (i : Nat) : Nat :=
  (gs.map fun g => packedTermBound g.2 i).sum

def cacheEncode {n : Nat} : List (PackedGroup n) → List ActivePackedBlock
  | [] => []
  | (vs,xs) :: gs =>
    (vs.map fun i => (32^i.val,cacheBounds gs i.val),
     xs.map fun (r,s) => (r,vs.map fun i => packedDigit r i.val,s)) :: cacheEncode gs

lemma cacheBounds_packGroups {n : Nat} (gs : List (ConflictBlock n)) (i : Nat) :
    cacheBounds (packGroups gs) i = packedBounds gs i := by
  simp only [cacheBounds, packGroups, packedBounds, List.map_map]
  rfl

lemma cacheEncode_packGroups {n : Nat} (gs : List (ConflictBlock n)) :
    cacheEncode (packGroups gs) = compactEncode gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨vs,es⟩ := g
    change (vs.map fun i => (32^i.val,cacheBounds (packGroups gs) i.val),
      (packedExpand es).map fun (r,s) => (r,vs.map fun i => packedDigit r i.val,s)) ::
        cacheEncode (packGroups gs) = _
    simp only [cacheBounds_packGroups, ih]
    rfl

private def emptyCache : List (PackedGroup 27) :=
  [([24, 25, 26],cachedLocal0),
   ([8, 10, 14, 16, 24],cachedLocal1),
   ([1, 3, 16, 17, 23],cachedLocal2),
   ([21, 22, 23],cachedLocal3),
   ([2, 3, 8, 9, 19],cachedLocal4),
   ([2, 4, 12, 13, 21],cachedLocal5),
   ([6, 11, 12, 17, 25],cachedLocal6),
   ([4, 5, 10, 11, 20],cachedLocal7),
   ([18, 19, 20],cachedLocal8),
   ([0, 1, 6, 7, 18],cachedLocal9),
   ([0, 5, 14, 15, 22],cachedLocal10),
   ([7, 9, 13, 15, 26],cachedLocal11)]

private theorem packGroups_empty : packGroups emptyGroupData = emptyCache := by
  change packGroups [([24, 25, 26], indexPairs [24, 25, 26]),
    ([8, 10, 14, 16, 24], indexPairs [8, 10, 14, 16, 24]),
    ([1, 3, 16, 17, 23], indexPairs [1, 3, 16, 17, 23]),
    ([21, 22, 23], indexPairs [21, 22, 23]),
    ([2, 3, 8, 9, 19], indexPairs [2, 3, 8, 9, 19]),
    ([2, 4, 12, 13, 21], indexPairs [2, 4, 12, 13, 21]),
    ([6, 11, 12, 17, 25], indexPairs [6, 11, 12, 17, 25]),
    ([4, 5, 10, 11, 20], indexPairs [4, 5, 10, 11, 20]),
    ([18, 19, 20], indexPairs [18, 19, 20]),
    ([0, 1, 6, 7, 18], indexPairs [0, 1, 6, 7, 18]),
    ([0, 5, 14, 15, 22], indexPairs [0, 5, 14, 15, 22]),
    ([7, 9, 13, 15, 26], indexPairs [7, 9, 13, 15, 26])] = _
  simp only [packGroups, List.map_cons, List.map_nil, localCert0, localCert1, localCert2, localCert3, localCert4, localCert5, localCert6, localCert7, localCert8, localCert9, localCert10, localCert11]
  rfl

section
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem partition0 : indexedEmpty0.index.check (fun t => activeKey indexedEmpty0.closed t.1) = true := by
  decide +kernel

private theorem context0 : indexedEmpty0.context = ((cacheEncode emptyCache)[0]!).1 := by
  decide +kernel

private theorem terms0 : indexedEmpty0.index.items.Perm ((cacheEncode emptyCache)[0]!).2 := by
  decide +kernel

private theorem partition1 : indexedEmpty1.index.check (fun t => activeKey indexedEmpty1.closed t.1) = true := by
  decide +kernel

private theorem context1 : indexedEmpty1.context = ((cacheEncode emptyCache)[1]!).1 := by
  decide +kernel

private theorem terms1 : indexedEmpty1.index.items.Perm ((cacheEncode emptyCache)[1]!).2 := by
  decide +kernel

private theorem partition2 : indexedEmpty2.index.check (fun t => activeKey indexedEmpty2.closed t.1) = true := by
  decide +kernel

private theorem context2 : indexedEmpty2.context = ((cacheEncode emptyCache)[2]!).1 := by
  decide +kernel

private theorem terms2 : indexedEmpty2.index.items.Perm ((cacheEncode emptyCache)[2]!).2 := by
  decide +kernel

private theorem partition3 : indexedEmpty3.index.check (fun t => activeKey indexedEmpty3.closed t.1) = true := by
  decide +kernel

private theorem context3 : indexedEmpty3.context = ((cacheEncode emptyCache)[3]!).1 := by
  decide +kernel

private theorem terms3 : indexedEmpty3.index.items.Perm ((cacheEncode emptyCache)[3]!).2 := by
  decide +kernel

private theorem partition4 : indexedEmpty4.index.check (fun t => activeKey indexedEmpty4.closed t.1) = true := by
  decide +kernel

private theorem context4 : indexedEmpty4.context = ((cacheEncode emptyCache)[4]!).1 := by
  decide +kernel

private theorem terms4 : indexedEmpty4.index.items.Perm ((cacheEncode emptyCache)[4]!).2 := by
  decide +kernel

private theorem partition5 : indexedEmpty5.index.check (fun t => activeKey indexedEmpty5.closed t.1) = true := by
  decide +kernel

private theorem context5 : indexedEmpty5.context = ((cacheEncode emptyCache)[5]!).1 := by
  decide +kernel

private theorem terms5 : indexedEmpty5.index.items.Perm ((cacheEncode emptyCache)[5]!).2 := by
  decide +kernel

private theorem partition6 : indexedEmpty6.index.check (fun t => activeKey indexedEmpty6.closed t.1) = true := by
  decide +kernel

private theorem context6 : indexedEmpty6.context = ((cacheEncode emptyCache)[6]!).1 := by
  decide +kernel

private theorem terms6 : indexedEmpty6.index.items.Perm ((cacheEncode emptyCache)[6]!).2 := by
  decide +kernel

private theorem partition7 : indexedEmpty7.index.check (fun t => activeKey indexedEmpty7.closed t.1) = true := by
  decide +kernel

private theorem context7 : indexedEmpty7.context = ((cacheEncode emptyCache)[7]!).1 := by
  decide +kernel

private theorem terms7 : indexedEmpty7.index.items.Perm ((cacheEncode emptyCache)[7]!).2 := by
  decide +kernel

private theorem partition8 : indexedEmpty8.index.check (fun t => activeKey indexedEmpty8.closed t.1) = true := by
  decide +kernel

private theorem context8 : indexedEmpty8.context = ((cacheEncode emptyCache)[8]!).1 := by
  decide +kernel

private theorem terms8 : indexedEmpty8.index.items.Perm ((cacheEncode emptyCache)[8]!).2 := by
  decide +kernel

private theorem partition9 : indexedEmpty9.index.check (fun t => activeKey indexedEmpty9.closed t.1) = true := by
  decide +kernel

private theorem context9 : indexedEmpty9.context = ((cacheEncode emptyCache)[9]!).1 := by
  decide +kernel

private theorem terms9 : indexedEmpty9.index.items.Perm ((cacheEncode emptyCache)[9]!).2 := by
  decide +kernel

private theorem partition10 : indexedEmpty10.index.check (fun t => activeKey indexedEmpty10.closed t.1) = true := by
  decide +kernel

private theorem context10 : indexedEmpty10.context = ((cacheEncode emptyCache)[10]!).1 := by
  decide +kernel

private theorem terms10 : indexedEmpty10.index.items.Perm ((cacheEncode emptyCache)[10]!).2 := by
  decide +kernel

private theorem partition11 : indexedEmpty11.index.check (fun t => activeKey indexedEmpty11.closed t.1) = true := by
  decide +kernel

private theorem context11 : indexedEmpty11.context = ((cacheEncode emptyCache)[11]!).1 := by
  decide +kernel

private theorem terms11 : indexedEmpty11.index.items.Perm ((cacheEncode emptyCache)[11]!).2 := by
  decide +kernel

private theorem agreement : List.Forall₂
    (fun b a => b.index.check (fun t => activeKey b.closed t.1) = true ∧
      b.context = a.1 ∧ b.index.items.Perm a.2) indexedTail0 (cacheEncode emptyCache) :=
  (.cons ⟨partition0, context0, terms0⟩ (.cons ⟨partition1, context1, terms1⟩ (.cons ⟨partition2, context2, terms2⟩ (.cons ⟨partition3, context3, terms3⟩ (.cons ⟨partition4, context4, terms4⟩ (.cons ⟨partition5, context5, terms5⟩ (.cons ⟨partition6, context6, terms6⟩ (.cons ⟨partition7, context7, terms7⟩ (.cons ⟨partition8, context8, terms8⟩ (.cons ⟨partition9, context9, terms9⟩ (.cons ⟨partition10, context10, terms10⟩ (.cons ⟨partition11, context11, terms11⟩ List.Forall₂.nil))))))))))))

private theorem index_valid_cache {n : Nat} (cs : List (PackedGroup n)) (bs : List IndexedBlock)
    (h : List.Forall₂ (fun b a => b.index.check (fun t => activeKey b.closed t.1) = true ∧
      b.context = a.1 ∧ b.index.items.Perm a.2) bs (cacheEncode cs)) : ∀ b ∈ bs, b.valid := by
  induction cs generalizing bs with
  | nil =>
    have hb : bs = [] := List.forall₂_nil_right_iff.mp h
    simp [hb]
  | cons g cs ih =>
    obtain ⟨vs,xs⟩ := g
    cases bs with
    | nil => simp
    | cons b bs =>
      obtain ⟨⟨hcheck,hctx,hitems⟩,htail⟩ := List.forall₂_cons.mp h
      intro a ha
      obtain rfl | hm := List.mem_cons.mp ha
      · refine ⟨hcheck, ?_⟩
        intro t ht
        obtain ⟨⟨r,s⟩,_ ,rfl⟩ := List.mem_map.mp (hitems.mem_iff.mp ht)
        rw [hctx, List.map_map]
        rfl
      · exact ih bs htail a hm

private theorem fold_agreement {n : Nat} (as : List IndexedBlock) (bs : List (FastBlock n))
    (h : List.Forall₂ (fun b a => b.index.check (fun t => activeKey b.closed t.1) = true ∧
      b.context = a.1 ∧ b.index.items.Perm a.2) as (bs.map encodeBlock)) :
    List.Forall₂ ActivePackedBlock.encodes (as.map fun b => (b.context,b.index.items)) bs := by
  induction bs generalizing as with
  | nil =>
    have ha : as = [] := List.forall₂_nil_right_iff.mp h
    subst as
    exact .nil
  | cons b bs ih =>
    cases as with
    | nil => simp at h
    | cons a as =>
      obtain ⟨⟨_,hc,hp⟩,ht⟩ := List.forall₂_cons.mp h
      exact .cons ⟨hc,hp⟩ (ih as ht)

private theorem agreement_encodes : List.Forall₂ ActivePackedBlock.encodes
    (indexedTail0.map fun b => (b.context,b.index.items)) (buildFast emptyFastData) := by
  have h := agreement
  rw [← packGroups_empty, cacheEncode_packGroups, emptyCompact_sound] at h
  exact fold_agreement _ _ h

private theorem good_activeComplete {n : Nat} (bs : List (FastBlock n)) (h : FastBlock.good bs) :
    ∀ b ∈ bs, b.activeComplete := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨_,hb,_,hs⟩ := h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hb
    · exact ih hs a ha

private theorem withinCachedBounds (i : Fin 27) : emptyFastDegree.get i ≤ cacheBounds emptyCache i.val := by
  fin_cases i <;> decide +kernel

private theorem initial_bound (i : Fin 27) :
    emptyFastDegree.get i ≤ allBounds ((buildFast emptyFastData).map FastBlock.polynomialTerms) i := by
  have h := withinCachedBounds i
  rw [← packGroups_empty, cacheBounds_packGroups, packedBounds_sound _ _ emptyGroupData_short, expand_emptyGroupData] at h
  simpa only [buildFast_terms] using h

/-- The integer replay uses precomputed local expansions and suffix bounds,
verified against their mathematical definitions. -/
def emptyVandermondeCoefficient : Int := indexedCoeff indexedTail0 indexedEmptyDegree

theorem empty_vandermonde_check : emptyVandermondeCoefficient = 3 := indexedNumeral

/-- The replayed value is the coefficient in the oriented conflict polynomial,
not merely the return value of a separate Vandermonde search. -/
theorem empty_vandermonde_sound : emptyVandermondeCoefficient =
    (EFLF3.conflictPolynomial emptyBlocks.flatten).coeff emptyDegree := by
  have hd : packVector emptyFastDegree = indexedEmptyDegree := by decide +kernel
  have hs : ∀ i, emptyFastDegree.get i < 32 := by decide +kernel
  have hdegree : vectorDegree emptyFastDegree = emptyDegree := by
    ext i
    exact get_vector_ofFn _ _
  unfold emptyVandermondeCoefficient
  rw [← hd, indexedCoeff_sound _ _ (index_valid_cache emptyCache indexedTail0 agreement),
    activePackedCoeff_sound _ (buildFast emptyFastData) agreement_encodes
      (good_activeComplete _ emptyFast_good) _ hs,
    fastCoeff_sound _ _ emptyFast_good initial_bound, hdegree, buildFast_terms,
    emptyFast_terms, groupedPoly_localExpand]

/-- The coefficient used to colour the finite line graph. -/
theorem empty_conflict_coeff_eq_three :
    (EFLF3.conflictPolynomial emptyBlocks.flatten).coeff emptyDegree = 3 :=
  empty_vandermonde_sound.symm.trans empty_vandermonde_check

end

end F3ViaB
