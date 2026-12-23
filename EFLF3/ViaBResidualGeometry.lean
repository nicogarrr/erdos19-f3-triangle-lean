module

public import EFLF3.ViaBPairGeometry
public import EFLF3.ViaBGreedy

@[expose] public section

namespace EFLF3.Triangle

variable {S : LinearSpace} (tr : Triangle S)

/-- The private points have codes 0..8, and the opposite junctions 9..11. -/
noncomputable def viaBPointOf (v : Nat) : Point :=
  if hv : v < 9 then tr.privatePoint ⟨v/3,by omega⟩ ⟨v%3,by omega⟩
  else tr.viaBJunction (Fin.ofNat 3 (v-9))

@[simp] theorem viaBPointOf_private (i x : Fin 3) :
    tr.viaBPointOf (3*i.val+x.val) = tr.privatePoint i x := by
  fin_cases i <;> fin_cases x <;> rfl

@[simp] theorem viaBPointOf_junction (i : Fin 3) :
    tr.viaBPointOf (9+i.val) = tr.viaBJunction i := by
  fin_cases i <;> rfl

private theorem junction_index_val {v : Nat} (h₁ : 9 ≤ v) (h₂ : v < 12) :
    (Fin.ofNat 3 (v-9)).val = v-9 := Nat.mod_eq_of_lt (by omega)

theorem viaBPointOf_eq_iff {v w : Nat} (hv : v < 12) (hw : w < 12) :
    tr.viaBPointOf v = tr.viaBPointOf w ↔ v = w := by
  refine ⟨?_, fun h => congrArg tr.viaBPointOf h⟩
  intro h
  by_cases hv' : v < 9 <;> by_cases hw' : w < 9
  · simp only [viaBPointOf,dite_eq_left hv',dite_eq_left hw',tr.privatePoint_eq_iff,Fin.mk.injEq] at h
    omega
  · simp only [viaBPointOf,dite_eq_left hv',dite_eq_right hw'] at h
    exact False.elim (tr.viaBPrivate_ne_junction _ _ _ h)
  · simp only [viaBPointOf,dite_eq_right hv',dite_eq_left hw'] at h
    exact False.elim (tr.viaBPrivate_ne_junction _ _ _ h.symm)
  · simp only [viaBPointOf,dite_eq_right hv',dite_eq_right hw'] at h
    have hc := congrArg Fin.val (tr.viaBJunction_injective h)
    rw [junction_index_val (by omega) hv,junction_index_val (by omega) hw] at hc
    omega

theorem viaBPointOf_not_outside {v : Nat} (_hv : v < 12) : tr.viaBPointOf v ∉ tr.outside := by
  unfold viaBPointOf
  split
  · exact tr.viaBPrivate_not_outside _ _
  · exact tr.viaBJunction_not_outside _

/-- Interpret a labelled edge as a geometric two-point set. It is a line only
if it actually occurs in the linear space. -/
noncomputable def viaBPairLine (e : F3ViaB.Edge) : Line := {tr.viaBPointOf e.1,tr.viaBPointOf e.2}

private theorem cross_iff (e : F3ViaB.Edge) : e ∈ F3ViaB.cross ↔
    ∃ (i j x y : Fin 3), i < j ∧ e = (3*i.val+x.val,3*j.val+y.val) := by
  rcases e with ⟨v,w⟩
  constructor
  · intro h
    simp only [F3ViaB.cross,List.mem_flatMap,List.mem_map,List.mem_range] at h
    obtain ⟨⟨a,b⟩,hab,x,hx,y,hy,h⟩ := h
    have hb : a < 3 ∧ b < 3 ∧ a < b := by
      simp only [F3ViaB.groupPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hab
      rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    exact ⟨⟨a,hb.1⟩,⟨b,hb.2.1⟩,⟨x,hx⟩,⟨y,hy⟩,hb.2.2,h.symm⟩
  · rintro ⟨i,j,x,y,hij,heq⟩
    rw [heq]
    have h : (i.val,j.val) ∈ F3ViaB.groupPairs := by
      fin_cases i <;> fin_cases j <;> simp_all [F3ViaB.groupPairs]
    exact List.mem_flatMap.mpr ⟨(i.val,j.val),h,List.mem_flatMap.mpr
      ⟨x.val,List.mem_range.mpr x.isLt,List.mem_map.mpr ⟨y.val,List.mem_range.mpr y.isLt,rfl⟩⟩⟩

theorem viaB_cross_codes (i j x y : Fin 3) (hij : i < j) :
    (3*i.val+x.val,3*j.val+y.val) ∈ F3ViaB.cross :=
  (cross_iff _).mpr ⟨i,j,x,y,hij,rfl⟩

theorem viaB_cross_code_bounds {e : F3ViaB.Edge} (he : e ∈ F3ViaB.cross) :
    e.1 < 9 ∧ e.2 < 9 ∧ e.1 < e.2 := by
  obtain ⟨i,j,x,y,hij,rfl⟩ := (cross_iff e).mp he
  have hlt : i.val < j.val := hij
  omega

private theorem listVertex_iff_coord (a : CoreTriple) (v : Nat) :
    v ∈ F3ViaB.vertices a ↔ ∃ i : Fin 3, v = 3*i.val+(coord a i).val := by
  constructor
  · intro h
    rcases (by simpa [F3ViaB.vertices] using h : v = a.1.val ∨ v = 3+a.2.1.val ∨ v = 6+a.2.2.val) with h | h | h
    · exact ⟨0, by simpa [coord] using h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [F3ViaB.vertices,coord]

/-- The symbolic incidence count and the geometric count use the same triples. -/
theorem pointOf_mem_coreLine_iff (a : CoreTriple) {v : Nat} (hv : v < 12) :
    tr.viaBPointOf v ∈ tr.coreLine a ↔ v ∈ F3ViaB.vertices a := by
  rw [tr.mem_coreLine,listVertex_iff_coord]
  constructor
  · rintro ⟨i,h⟩
    refine ⟨i, ?_⟩
    rw [← viaBPointOf_private] at h
    exact (tr.viaBPointOf_eq_iff (by omega) hv).mp h |>.symm
  · rintro ⟨i,rfl⟩
    exact ⟨i,(tr.viaBPointOf_private _ _).symm⟩

theorem viaB_triplesAt_eq {v : Nat} (hv : v < 12) :
    F3ViaB.triplesAt tr.viaBPrivateFamily v =
      (tr.privateTriples.filter fun L => tr.viaBPointOf v ∈ L).card := by
  classical
  let as := tr.viaBPrivateFamily.filter (fun a => (F3ViaB.vertices a).contains v)
  have hn : as.Nodup := by
    have hh : tr.viaBPrivateFamily.Nodup := tr.viaBPrivateFamily_sublist.nodup (by decide)
    exact hh.filter _
  have he : as.toFinset.image tr.coreLine = tr.privateTriples.filter fun L => tr.viaBPointOf v ∈ L := by
    ext L
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      have ⟨ha,hm⟩ := List.mem_filter.mp (List.mem_toFinset.mp ha)
      exact Finset.mem_filter.mpr ⟨tr.mem_privateCore.mp ((tr.mem_viaBPrivateFamily a).mp ha),
        (tr.pointOf_mem_coreLine_iff a hv).mpr (List.contains_iff_mem.mp hm)⟩
    · intro h
      obtain ⟨hL,hvL⟩ := Finset.mem_filter.mp h
      obtain ⟨a,rfl⟩ := tr.exists_coreLine L hL
      refine Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_,?_⟩), rfl⟩
      · exact (tr.mem_viaBPrivateFamily a).mpr (tr.mem_privateCore.mpr hL)
      · exact List.contains_iff_mem.mpr ((tr.pointOf_mem_coreLine_iff a hv).mp hvL)
  calc
    F3ViaB.triplesAt tr.viaBPrivateFamily v = as.toFinset.card := (List.toFinset_card_of_nodup hn).symm
    _ = (as.toFinset.image tr.coreLine).card := (Finset.card_image_of_injective _ tr.coreLine_injective).symm
    _ = _ := congrArg Finset.card he

def viaBJunctionCodes : List F3ViaB.Edge := (List.range 9).map (fun v => (v,9+v/3))

theorem viaBJunctionCode_mem (i x : Fin 3) : (3*i.val+x.val,9+i.val) ∈ viaBJunctionCodes := by
  refine List.mem_map.mpr ⟨3*i.val+x.val,List.mem_range.mpr (by omega),?_⟩
  congr 1
  omega

theorem viaBJunctionCode_spec {e : F3ViaB.Edge} (he : e ∈ viaBJunctionCodes) :
    e.1 < 9 ∧ e.2 = 9+e.1/3 ∧ e.2 < 12 := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  have h := List.mem_range.mp hv
  exact ⟨h,rfl,by omega⟩

/-- Every genuine internal pair is one of the two types in the finite residual model. -/
theorem viaB_internal_pair_encodes (L : Line) (hL : L ∈ S.lines) (hc : L.card = 2)
    (hn : ∀ i : Fin 3, L ≠ tr.viaBAnchor i) (hi : ∀ v ∈ L, v ∉ tr.outside) :
    ∃ e, (e ∈ F3ViaB.cross ∨ e ∈ viaBJunctionCodes) ∧ tr.viaBPairLine e = L := by
  rcases tr.viaB_internal_pair_cases L hL hc hn hi with ⟨i,j,x,y,hij,rfl⟩ | ⟨i,x,rfl⟩
  · exact ⟨(3*i.val+x.val,3*j.val+y.val),Or.inl (viaB_cross_codes i j x y hij),by simp [viaBPairLine]⟩
  · exact ⟨(3*i.val+x.val,9+i.val),Or.inr (viaBJunctionCode_mem i x),by simp [viaBPairLine]⟩

private theorem adjacent_of_inter {e f : F3ViaB.Edge} (h₁ : e.1 < 12) (h₂ : e.2 < 12)
    (h₃ : f.1 < 12) (h₄ : f.2 < 12) (hi : (tr.viaBPairLine e ∩ tr.viaBPairLine f).Nonempty) :
    F3ViaB.adjacent e f = true := by
  obtain ⟨v,hv⟩ := hi
  obtain ⟨he,hf⟩ := Finset.mem_inter.mp hv
  simp only [viaBPairLine,Finset.mem_insert,Finset.mem_singleton] at he hf
  simp only [F3ViaB.adjacent,Bool.or_eq_true,beq_iff_eq]
  rcases he with h | h <;> rcases hf with h' | h'
  · exact Or.inl (Or.inl (Or.inl ((tr.viaBPointOf_eq_iff h₁ h₃).mp (h.symm.trans h'))))
  · exact Or.inl (Or.inl (Or.inr ((tr.viaBPointOf_eq_iff h₁ h₄).mp (h.symm.trans h'))))
  · exact Or.inl (Or.inr ((tr.viaBPointOf_eq_iff h₂ h₃).mp (h.symm.trans h')))
  · exact Or.inr ((tr.viaBPointOf_eq_iff h₂ h₄).mp (h.symm.trans h'))

theorem viaB_adjacent_of_inter {e f : F3ViaB.Edge}
    (he : e ∈ F3ViaB.cross ∨ e ∈ viaBJunctionCodes) (hf : f ∈ F3ViaB.cross ∨ f ∈ viaBJunctionCodes)
    (hi : (tr.viaBPairLine e ∩ tr.viaBPairLine f).Nonempty) : F3ViaB.adjacent e f = true := by
  have hb (g : F3ViaB.Edge) (hg : g ∈ F3ViaB.cross ∨ g ∈ viaBJunctionCodes) : g.1 < 12 ∧ g.2 < 12 := by
    rcases hg with hg | hg
    · have hh := viaB_cross_code_bounds hg
      omega
    · have hh := viaBJunctionCode_spec hg
      omega
  exact tr.adjacent_of_inter (hb _ he).1 (hb _ he).2 (hb _ hf).1 (hb _ hf).2 hi

end EFLF3.Triangle
