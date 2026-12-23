module

public import EFLF3.ViaBLocalPacked
import Mathlib.Tactic

@[expose] public section

namespace F3ViaB

abbrev ConflictBlock (n : Nat) := List (Fin n) × List (Fin n × Fin n)

def expandGroups {n : Nat} (gs : List (ConflictBlock n)) :
    List (List (Fin n) × List (Term (Fin n))) :=
  gs.map fun (vs,es) => (vs,localExpand es)

def packedTermBound (ts : List (Nat × Int)) (i : Nat) : Nat :=
  (ts.map fun t => packedDigit t.1 i).foldl max 0

def packedBounds {n : Nat} (gs : List (ConflictBlock n)) (i : Nat) : Nat :=
  (gs.map fun g => packedTermBound (packedExpand g.2) i).sum

lemma packedBounds_sound {n : Nat} (gs : List (ConflictBlock n)) (i : Fin n)
    (hs : ∀ g ∈ gs, g.2.length < 32) :
    packedBounds gs i.val = allBounds ((expandGroups gs).map Prod.snd) i := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg := hs g List.mem_cons_self
    have ht := ih (fun g hm => hs g (List.mem_cons_of_mem _ hm))
    unfold packedBounds at ht ⊢
    simp only [List.map_cons, List.sum_cons, expandGroups, allBounds, ht]
    unfold packedTermBound termBound
    rw [← localExpand_packed _ hg, List.map_map]
    congr 1
    apply congrArg (List.foldl max 0)
    apply List.map_congr_left
    intro t ht
    exact packFn_digit t.1 i (fun j => lt_of_le_of_lt (localExpand_exp_le g.2 t ht j) hg)

def compactEncode {n : Nat} : List (ConflictBlock n) → List ActivePackedBlock
  | [] => []
  | (vs,es) :: gs =>
    (vs.map fun i => (32^i.val,packedBounds gs i.val),
     (packedExpand es).map fun (r,s) => (r,vs.map fun i => packedDigit r i.val,s)) :: compactEncode gs

lemma compactEncode_sound {n : Nat} (gs : List (ConflictBlock n))
    (hs : ∀ g ∈ gs, g.2.length < 32) :
    compactEncode gs = (buildFast (expandGroups gs)).map encodeBlock := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨vs,es⟩
    have hg := hs (vs,es) List.mem_cons_self
    have ht := ih (fun g hm => hs g (List.mem_cons_of_mem _ hm))
    simp only [expandGroups, compactEncode, List.map_cons, buildFast, ht, List.cons.injEq, and_true]
    apply Prod.ext
    · change (vs.map fun i => (32^i.val,packedBounds gs i.val)) =
        vs.map fun i => (32^i.val,(Vector.ofFn (allBounds ((expandGroups gs).map Prod.snd))).get i)
      apply List.map_congr_left
      intro i _
      rw [get_vector_ofFn, packedBounds_sound gs i (fun g hm => hs g (List.mem_cons_of_mem _ hm))]
    · change ((packedExpand es).map fun (r,s) => (r,vs.map fun i => packedDigit r i.val,s)) =
        ((localExpand es).map fun (r,s) => (Vector.ofFn r,s)).map fun (r,s) => (packVector r,vs.map r.get,s)
      rw [← localExpand_packed es hg, List.map_map, List.map_map]
      apply List.map_congr_left
      intro t ht'
      obtain ⟨r,s⟩ := t
      have hfun : (Vector.ofFn r).get = r := funext fun i => get_vector_ofFn _ _
      have hkey : packVector (Vector.ofFn r) = packFn r := by simp only [packVector,packFn,hfun]
      change (packFn r,vs.map (fun i => packedDigit (packFn r) i.val),s) =
        (packVector (Vector.ofFn r),vs.map (Vector.ofFn r).get,s)
      rw [hkey]
      congr 1
      apply Prod.ext
      · apply List.map_congr_left
        intro i _
        rw [get_vector_ofFn, packFn_digit _ _ (fun j => lt_of_le_of_lt (localExpand_exp_le es (r,s) ht' j) hg)]
      · rfl

def emptyGroupData : List (ConflictBlock 27) :=
  emptyOrder.map fun v =>
    let idx := emptyIndices v
    (idx.map (Fin.ofNat 27), indexPairs idx)

lemma expand_emptyGroupData : expandGroups emptyGroupData = emptyFastData := by
  simp only [expandGroups,emptyGroupData,emptyFastData,List.map_map]
  rfl

lemma indexPairs_endpoints (xs : List Nat) (e : Fin 27 × Fin 27) (he : e ∈ indexPairs xs) :
    e.1 ∈ xs.map (Fin.ofNat 27) ∧ e.2 ∈ xs.map (Fin.ofNat 27) := by
  induction xs with
  | nil => simp [indexPairs] at he
  | cons a xs ih =>
    simp only [indexPairs, List.mem_append, List.mem_map] at he
    obtain ⟨j,hj,rfl⟩ | ht := he
    · exact ⟨by simp, List.mem_cons_of_mem _ (List.mem_map_of_mem hj)⟩
    · exact ⟨List.mem_cons_of_mem _ (ih ht).1,List.mem_cons_of_mem _ (ih ht).2⟩

lemma emptyFast_good : FastBlock.good (buildFast emptyFastData) := by
  apply buildFast_good
  intro g hg
  rw [emptyFastData, List.mem_map] at hg
  obtain ⟨v,hv,rfl⟩ := hg
  have hn : ∀ v ∈ emptyOrder, ((emptyIndices v).map (Fin.ofNat 27)).Nodup := by decide +kernel
  refine ⟨hn v hv, ?_⟩
  intro t ht i hi
  apply localExpand_exp_zero _ i _ t ht
  intro e he
  obtain ⟨ha,hb⟩ := indexPairs_endpoints _ e he
  exact ⟨fun h => hi (h ▸ ha),fun h => hi (h ▸ hb)⟩

lemma emptyGroupData_short : ∀ g ∈ emptyGroupData, g.2.length < 32 := by decide +kernel

lemma emptyCompact_sound : compactEncode emptyGroupData = (buildFast emptyFastData).map encodeBlock := by
  rw [compactEncode_sound _ emptyGroupData_short, expand_emptyGroupData]

end F3ViaB
