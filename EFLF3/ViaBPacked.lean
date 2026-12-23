module

public import EFLF3.ViaBFast
import Mathlib.Tactic

@[expose] public section

namespace F3ViaB

/-- Little-endian base-32 packing used by the kernel evaluator. Each
ordinary exponent is at most fifteen; the high bit is reserved for comparisons. -/
def packDegrees : List Nat → Nat
  | [] => 0
  | x :: xs => x + 32 * packDegrees xs

def packMask (n : Nat) : Nat := packDegrees (List.replicate n 16)

def packedLE (n a b : Nat) : Bool :=
  ((b + packMask n - a) &&& packMask n) == packMask n

lemma pack_le_mask (xs : List Nat) (h : ∀ x ∈ xs, x < 16) : packDegrees xs ≤ packMask xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hl := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    change x + 32 * packDegrees xs ≤ 16 + 32 * packMask xs.length
    omega

private theorem nibble_ge : ∀ a b : Fin 16, ((b.val + 16 - a.val) &&& 16 = 16) ↔ a ≤ b := by
  decide +kernel

private lemma mask_cons_eq (a b m n : Nat) (ha : a < 32) (hb : b < 32) :
    (a + 32*m) &&& (b + 32*n) = (a &&& b) + 32*(m &&& n) := by
  have hm := Nat.and_mod_two_pow (a := a + 32*m) (b := b + 32*n) (n := 5)
  have hd := Nat.and_div_two_pow (a := a + 32*m) (b := b + 32*n) (n := 5)
  change ((a + 32*m) &&& (b + 32*n)) % 32 = _ at hm
  change ((a + 32*m) &&& (b + 32*n)) / 32 = _ at hd
  norm_num at hm hd
  have hda : (a + 32*m) / 32 = m := by omega
  have hdb : (b + 32*n) / 32 = n := by omega
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm
  rw [hda,hdb] at hd
  omega

lemma packedLE_sound (as bs : List Nat) (hlen : as.length = bs.length)
    (ha : ∀ a ∈ as, a < 16) (hb : ∀ b ∈ bs, b < 16) :
    packedLE as.length (packDegrees as) (packDegrees bs) = true ↔ List.Forall₂ (· ≤ ·) as bs := by
  induction as generalizing bs with
  | nil =>
    have he : bs = [] := List.length_eq_zero_iff.mp hlen.symm
    subst bs
    constructor
    · intro _; exact .nil
    · intro _; rfl
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ha0 : a < 16 := ha a List.mem_cons_self
      have hb0 : b < 16 := hb b List.mem_cons_self
      have ha1 : ∀ x ∈ as, x < 16 := fun x h => ha x (List.mem_cons_of_mem _ h)
      have hb1 : ∀ x ∈ bs, x < 16 := fun x h => hb x (List.mem_cons_of_mem _ h)
      have hl := Nat.succ.inj hlen
      have haa := pack_le_mask as ha1
      have he : b + 32*packDegrees bs + (16 + 32*packMask as.length) - (a + 32*packDegrees as) =
          (b+16-a) + 32*(packDegrees bs + packMask as.length - packDegrees as) := by omega
      unfold packedLE
      change (((b + 32*packDegrees bs + (16 + 32*packMask as.length) - (a + 32*packDegrees as)) &&&
        (16 + 32*packMask as.length)) == (16 + 32*packMask as.length)) = true ↔ _
      rw [beq_iff_eq, he, mask_cons_eq _ _ _ _ (by omega) (by decide)]
      have hn := nibble_ge ⟨a, ha0⟩ ⟨b,hb0⟩
      change (b + 16 - a) &&& 16 = 16 ↔ a ≤ b at hn
      let q := (packDegrees bs + packMask as.length - packDegrees as) &&& packMask as.length
      have hlt : ((b + 16 - a) &&& 16) < 32 := lt_of_le_of_lt (Nat.and_le_right ..) (by decide)
      have hEq : ((b+16-a) &&& 16) + 32*q = 16 + 32*packMask as.length ↔
          (b+16-a) &&& 16 = 16 ∧ q = packMask as.length := by omega
      change ((b+16-a) &&& 16) + 32*q = 16 + 32*packMask as.length ↔ _
      rw [hEq, hn, List.forall₂_cons]
      have hq : (q = packMask as.length) ↔ List.Forall₂ (· ≤ ·) as bs := by
        simpa [packedLE, q] using ih bs hl ha1 hb1
      rw [hq]

lemma packedSub_sound {as bs : List Nat} (h : List.Forall₂ (· ≤ ·) as bs) :
    packDegrees bs - packDegrees as = packDegrees (List.zipWith (· - ·) bs as) := by
  induction h with
  | nil => rfl
  | @cons a b as bs hab _ ih =>
    have hsum : packDegrees as ≤ packDegrees bs := by
      clear ih hab a b
      rename_i h
      induction h with
      | nil => rfl
      | cons h₁ _ h₂ => simp only [packDegrees]; omega
    simp only [packDegrees, List.zipWith_cons_cons] at *
    omega

abbrev PackedBlock := List (Nat × Int) × Nat

def packedAdvance (n : Nat) (b : PackedBlock) (d : Nat) : List (Nat × Int) :=
  b.1.filterMap fun (r,s) =>
    if packedLE n r d && packedLE n (d-r) b.2 then some (d-r,s) else none

def packedCoeff (n : Nat) : List PackedBlock → Nat → Int
  | [], _ => 1
  | b :: tail, d => ((packedAdvance n b d).map (fun (d',s) => s * packedCoeff n tail d')).sum

lemma packedCoeff_cons (n : Nat) (b : PackedBlock) (bs : List PackedBlock) (d : Nat) :
    packedCoeff n (b :: bs) d = (b.1.map (fun (r,s) =>
      if packedLE n r d && packedLE n (d-r) b.2 then s * packedCoeff n bs (d-r) else 0)).sum := by
  rw [packedCoeff]
  unfold packedAdvance
  induction b.1 with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨r,s⟩
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    by_cases he : (packedLE n r d && packedLE n (d-r) b.2) = true
    · rw [ite_eq_left he, ite_eq_left he]
      simp only [List.map_cons, List.sum_cons, ih]
    · rw [ite_eq_right he, ite_eq_right he]
      simp only [zero_add, ih]

def packedDigit (d i : Nat) : Nat := d / (32^i) % 32

lemma packedDigit_get (xs : List Nat) (i : Nat) (hi : i < xs.length)
    (h : ∀ a ∈ xs, a < 32) : packedDigit (packDegrees xs) i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have ht := fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases i with
    | zero =>
      simp only [packedDigit, packDegrees, pow_zero, Nat.div_one, List.getElem_cons_zero]
      omega
    | succ i =>
      have hi' : i < as.length := by simpa using hi
      have hh := ih i hi' ht
      unfold packedDigit at hh ⊢
      simp only [packDegrees, pow_succ', List.getElem_cons_succ]
      rw [← Nat.div_div_eq_div_mul]
      have he : (a + 32*packDegrees as) / 32 = packDegrees as := by omega
      rw [he,hh]

abbrev ActivePackedTerm := Nat × List Nat × Int
abbrev ActivePackedBlock := List (Nat × Nat) × List ActivePackedTerm

def activeGuard (ctx : List (Nat × Nat)) (ranks : List Nat) : Bool :=
  (ctx.zip ranks).all fun ((d,c), r) => r ≤ d ∧ d-r ≤ c

def activeAdvance (b : ActivePackedBlock) (d : Nat) : List (Nat × Int) :=
  let ctx := b.1.map fun (scale,c) => (d / scale % 32,c)
  b.2.filterMap fun (r,ranks,s) =>
    if activeGuard ctx ranks then some (d-r,s) else none

def activePackedCoeff : List ActivePackedBlock → Nat → Int
  | [], _ => 1
  | b :: tail, d => ((activeAdvance b d).map (fun (d',s) => s * activePackedCoeff tail d')).sum

lemma activePackedCoeff_cons (b : ActivePackedBlock) (bs : List ActivePackedBlock) (d : Nat) :
    activePackedCoeff (b :: bs) d = (b.2.map (fun (r,ranks,s) =>
      if activeGuard (b.1.map fun (scale,c) => (d / scale % 32,c)) ranks
      then s * activePackedCoeff bs (d-r) else 0)).sum := by
  rw [activePackedCoeff]
  unfold activeAdvance
  induction b.2 with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨r,ranks,s⟩
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    by_cases he : activeGuard (b.1.map fun (scale,c) => (d / scale % 32,c)) ranks = true
    · rw [ite_eq_left he, ite_eq_left he]
      simp only [List.map_cons, List.sum_cons, ih]
    · rw [ite_eq_right he, ite_eq_right he]
      simp only [zero_add, ih]

/-- Bucket keys record exactly the coordinates whose suffix capacity is zero:
only terms with matching degrees at these coordinates can survive. -/
def activeKey (scales : List Nat) (d : Nat) : Nat :=
  scales.foldr (fun s k => d / s % 32 + 32*k) 0

inductive TermIndex where
  | leaf (terms : List ActivePackedTerm)
  | node (pivot : Nat) (left right : TermIndex)

def TermIndex.items : TermIndex → List ActivePackedTerm
  | .leaf ts => ts
  | .node _ l r => l.items ++ r.items

def TermIndex.select : TermIndex → Nat → List ActivePackedTerm
  | .leaf ts, _ => ts
  | .node pivot l r, k => if k < pivot then l.select k else r.select k

structure IndexedBlock where
  context : List (Nat × Nat)
  index : TermIndex

def IndexedBlock.closed (b : IndexedBlock) : List Nat :=
  (b.context.filter fun x => x.2 == 0).map Prod.fst

def indexedAdvance (b : IndexedBlock) (d : Nat) : List (Nat × Int) :=
  activeAdvance (b.context, b.index.select (activeKey b.closed d)) d

def indexedCoeff : List IndexedBlock → Nat → Int
  | [], _ => 1
  | b :: tail, d => ((indexedAdvance b d).map (fun (d',s) => s * indexedCoeff tail d')).sum

end F3ViaB
