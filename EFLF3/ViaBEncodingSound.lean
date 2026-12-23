module

public import EFLF3.ViaBIndexedSound
import Mathlib.Tactic

@[expose] public section

namespace F3ViaB

def packVector {n : Nat} (v : Vector Nat n) : Nat := packDegrees (List.ofFn v.get)

lemma packedDigit_packVector {n : Nat} (v : Vector Nat n) (i : Fin n) (hv : ∀ j, v.get j < 32) :
    packedDigit (packVector v) i.val = v.get i := by
  have hi : i.val < (List.ofFn v.get).length := by simp
  rw [packVector, packedDigit_get _ _ hi, List.getElem_ofFn]
  intro a ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  exact hv j

lemma packVector_subtractOn {n : Nat} (d r : Vector Nat n) (active : List (Fin n))
    (hr : ∀ i, r.get i ≤ d.get i) (hs : ∀ i, i ∉ active → r.get i = 0) :
    packVector d - packVector r = packVector (subtractOn active d r) := by
  unfold packVector
  have hp : List.Forall₂ (· ≤ ·) (List.ofFn r.get) (List.ofFn d.get) := by
    apply List.forall₂_of_length_eq_of_get (by simp)
    intro i hi hj
    rw [List.get_ofFn, List.get_ofFn]
    exact hr ⟨i, by simpa using hi⟩
  rw [packedSub_sound hp]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_zipWith, List.getElem_ofFn, subtractOn_get]
  by_cases hm : (⟨i, by simpa using hj⟩ : Fin n) ∈ active
  · simp [hm]
  · simp [hm, hs _ hm]

def encodeBlock {n : Nat} (b : FastBlock n) : ActivePackedBlock :=
  (b.active.map fun i => (32^i.val,b.cap.get i),
    b.terms.map fun (r,s) => (packVector r, b.active.map r.get, s))

lemma activeGuard_encodeBlock {n : Nat} (b : FastBlock n) (d r : Vector Nat n) (hd : ∀ i, d.get i < 32) :
    activeGuard (((encodeBlock b).1).map fun (s,c) => (packVector d / s % 32,c))
        (b.active.map r.get) = inRange b d r := by
  have h (i : Fin n) : packVector d / 32^i.val % 32 = d.get i := packedDigit_packVector d i hd
  unfold encodeBlock inRange
  simp only [List.map_map]
  induction b.active with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.all_cons, activeGuard, List.zip_cons_cons, Function.comp_apply]
    rw [h i]
    congr 1

/-- Each indexed block may permute its terms, but must preserve both the
context (indices and bounds) and the complete multiset of signed terms. -/
def ActivePackedBlock.encodes {n : Nat} (a : ActivePackedBlock) (b : FastBlock n) : Prop :=
  a.1 = (encodeBlock b).1 ∧ a.2.Perm (encodeBlock b).2

lemma activePackedCoeff_sound {n : Nat} (as : List ActivePackedBlock) (bs : List (FastBlock n))
    (henc : List.Forall₂ ActivePackedBlock.encodes as bs)
    (hcomplete : ∀ b ∈ bs, b.activeComplete) (d : Vector Nat n) (hd : ∀ i, d.get i < 32) :
    activePackedCoeff as (packVector d) = fastCoeff bs d := by
  induction henc generalizing d with
  | nil => rfl
  | @cons a b as bs hab htail ih =>
    obtain ⟨hcontext,hperm⟩ := hab
    rw [activePackedCoeff_cons, hcontext, (hperm.map _).sum_eq, fastCoeff]
    simp only [encodeBlock, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    obtain ⟨r,s⟩ := t
    simp only [Function.comp_apply]
    have he := activeGuard_encodeBlock b d r hd
    simp only [encodeBlock, List.map_map] at he
    rw [he]
    by_cases hr : inRange b d r = true
    · rw [ite_eq_left hr, ite_eq_left hr]
      have hs (i) (hi : i ∉ b.active) := hcomplete b List.mem_cons_self (r,s) ht i hi
      have hle (i : Fin n) : r.get i ≤ d.get i := by
        by_cases hi : i ∈ b.active
        · exact (of_decide_eq_true (List.all_eq_true.mp hr i hi)).1
        · simp [hs i hi]
      rw [packVector_subtractOn d r b.active hle hs]
      have hsmall (i : Fin n) : (subtractOn b.active d r).get i < 32 := by
        rw [subtractOn_get]
        split
        · exact lt_of_le_of_lt (Nat.sub_le _ _) (hd i)
        · exact hd i
      rw [ih (fun b hb => hcomplete b (List.mem_cons_of_mem _ hb)) _ hsmall]
    · rw [ite_eq_right hr, ite_eq_right hr]

end F3ViaB
