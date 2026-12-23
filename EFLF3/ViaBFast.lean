module

public import EFLF3.ViaBStagedCoeff
import Mathlib.Tactic

@[expose] public section

namespace F3ViaB

open MvPolynomial

/-- A block stores its active variable indices, dense local exponents, and a
precomputed upper bound on the remaining exponent at each index. -/
structure FastBlock (n : Nat) where
  active : List (Fin n)
  terms : List (Vector Nat n × Int)
  cap : Vector Nat n

abbrev vectorDegree {n : Nat} (v : Vector Nat n) : Fin n →₀ Nat := fsOf v.get

def FastBlock.polynomialTerms {n : Nat} (b : FastBlock n) : List (Term (Fin n)) :=
  b.terms.map fun (v,s) => (vectorDegree v,s)

def FastBlock.activeComplete {n : Nat} (b : FastBlock n) : Prop :=
  ∀ t ∈ b.terms, ∀ i, i ∉ b.active → t.1.get i = 0

def FastBlock.good {n : Nat} : List (FastBlock n) → Prop
  | [] => True
  | b :: tail => b.active.Nodup ∧ b.activeComplete ∧
    (∀ i, b.cap.get i = allBounds (tail.map FastBlock.polynomialTerms) i) ∧ FastBlock.good tail

def inRange {n : Nat} (b : FastBlock n) (d r : Vector Nat n) : Bool :=
  b.active.all fun i => r.get i ≤ d.get i ∧ d.get i - r.get i ≤ b.cap.get i

def subtractOn {n : Nat} (l : List (Fin n)) (d r : Vector Nat n) : Vector Nat n :=
  l.foldl (fun v (i : Fin n) => v.set i.val (d.get i - r.get i) i.isLt) d

lemma subtractOn_get {n : Nat} (l : List (Fin n)) (d r : Vector Nat n) (i : Fin n) :
    (subtractOn l d r).get i = if i ∈ l then d.get i - r.get i else d.get i := by
  unfold subtractOn
  suffices h : ∀ v : Vector Nat n,
      (l.foldl (fun v (j : Fin n) => v.set j.val (d.get j - r.get j) j.isLt) v).get i =
        if i ∈ l then d.get i - r.get i else v.get i from h d
  induction l with
  | nil => simp
  | cons j l ih =>
    intro v
    rw [List.foldl_cons, ih]
    by_cases h : i ∈ l
    · simp [h]
    · have hv : (v.set j.val (d.get j - r.get j) j.isLt).get i =
          if i = j then d.get j - r.get j else v.get i := by
        change (v.set j.val (d.get j - r.get j) j.isLt)[i.val] = _
        rw [Vector.getElem_set]
        by_cases he : i = j
        · subst j; simp
        · have hn : j.val ≠ i.val := fun hji => he (Fin.ext hji.symm)
          simp [hn, he]
          rfl
      rw [hv]
      by_cases he : i = j
      · subst j; simp
      · simp [he, h]

/-- Branch on only the active variables. The caller provides a degree within
all the block bounds, as established by `fastCoeff_sound`. -/
def fastCoeff {n : Nat} : List (FastBlock n) → Vector Nat n → Int
  | [], _ => 1
  | b :: tail, d => (b.terms.map fun (r,s) =>
      if inRange b d r then s * fastCoeff tail (subtractOn b.active d r) else 0).sum

lemma fastCoeff_sound {n : Nat} (bs : List (FastBlock n)) (d : Vector Nat n)
    (hg : FastBlock.good bs)
    (hd : ∀ i, d.get i ≤ allBounds (bs.map FastBlock.polynomialTerms) i) :
    fastCoeff bs d = (groupedPoly (bs.map FastBlock.polynomialTerms)).coeff (vectorDegree d) := by
  classical
  induction bs generalizing d with
  | nil =>
    have hz : vectorDegree d = 0 := by
      ext i
      simpa [allBounds] using hd i
    simp [fastCoeff, hz, groupedPoly]
  | cons b bs ih =>
    obtain ⟨_, hcomplete, hcap, hgood⟩ := hg
    rw [show groupedPoly ((b :: bs).map FastBlock.polynomialTerms) =
      termSum b.polynomialTerms * groupedPoly (bs.map FastBlock.polynomialTerms) by rfl,
      coeff_termSum_mul]
    simp only [fastCoeff, FastBlock.polynomialTerms, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    obtain ⟨r,s⟩ := t
    change (if inRange b d r then s * fastCoeff bs (subtractOn b.active d r) else 0) =
      (if vectorDegree r ≤ vectorDegree d then s * (groupedPoly (bs.map FastBlock.polynomialTerms)).coeff
        (vectorDegree d - vectorDegree r) else 0)
    have hz (i) (hi : i ∉ b.active) := hcomplete (r,s) ht i hi
    have hsub : vectorDegree (subtractOn b.active d r) = vectorDegree d - vectorDegree r := by
      ext i
      simp only [fsOf_apply, Finsupp.tsub_apply, subtractOn_get]
      by_cases hi : i ∈ b.active <;> simp [hi, hz]
    have hout (i) (hi : i ∉ b.active) : d.get i ≤ allBounds (bs.map FastBlock.polynomialTerms) i := by
      have hb : termBound b.polynomialTerms i = 0 := by
        unfold termBound FastBlock.polynomialTerms
        simp only [List.map_map]
        change (b.terms.map (fun t => t.1.get i)).foldl max 0 = 0
        have he : b.terms.map (fun t => t.1.get i) = b.terms.map (fun _ => 0) :=
          List.map_congr_left (fun t ht => hcomplete t ht i hi)
        rw [he]
        suffices H : ∀ xs : List (Vector Nat n × Int), (xs.map (fun _ => 0)).foldl max 0 = 0 from H _
        intro xs
        induction xs with
        | nil => rfl
        | cons t tl ih => exact ih
      simpa only [List.map_cons, allBounds, hb, Nat.zero_add] using hd i
    by_cases hr : vectorDegree r ≤ vectorDegree d
    · rw [ite_eq_left hr]
      by_cases hs : ∀ i, (vectorDegree d - vectorDegree r) i ≤ allBounds (bs.map FastBlock.polynomialTerms) i
      · have hp : inRange b d r = true := by
          apply List.all_eq_true.mpr
          intro i _
          exact decide_eq_true_eq.mpr ⟨hr i, by simpa only [Finsupp.tsub_apply, fsOf_apply, hcap] using hs i⟩
        rw [ite_eq_left (by simpa using hp), ih _ hgood, hsub]
        intro i
        change vectorDegree (subtractOn b.active d r) i ≤ _
        rw [hsub]
        exact hs i
      · push Not at hs
        obtain ⟨i,hi⟩ := hs
        rw [groupedCoeff_bound _ _ _ hi, mul_zero]
        apply ite_eq_right
        intro hp
        have hm : i ∈ b.active := by
          by_contra hn
          exact (Nat.not_lt_of_ge (by simpa [Finsupp.tsub_apply, hz i hn] using hout i hn)) hi
        have he := of_decide_eq_true (List.all_eq_true.mp hp i hm)
        exact (Nat.not_lt_of_ge (by simpa only [hcap, Finsupp.tsub_apply, fsOf_apply] using he.2)) hi
    · rw [ite_eq_right hr]
      apply ite_eq_right
      intro hp
      apply hr
      intro i
      by_cases hi : i ∈ b.active
      · exact (of_decide_eq_true (List.all_eq_true.mp hp i hi)).1
      · simp [hz i hi]

/-- Build the blocks from the very same local expansions used by the
polynomial proof, caching every suffix bound in a vector. -/
def buildFast {n : Nat} : List (List (Fin n) × List (Term (Fin n))) → List (FastBlock n)
  | [] => []
  | (active, terms) :: tail =>
    ⟨active, terms.map fun (r,s) => (Vector.ofFn r,s),
      Vector.ofFn (allBounds (tail.map Prod.snd))⟩ :: buildFast tail

@[simp] lemma get_vector_ofFn {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp

lemma buildFast_terms {n : Nat} (gs : List (List (Fin n) × List (Term (Fin n)))) :
    (buildFast gs).map FastBlock.polynomialTerms = gs.map Prod.snd := by
  induction gs with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨active, terms⟩
    simp only [buildFast, List.map_cons, ih, List.cons.injEq, and_true, FastBlock.polynomialTerms, List.map_map]
    conv => rhs; rw [← List.map_id terms]
    apply List.map_congr_left
    intro t _
    rcases t with ⟨r,s⟩
    apply Prod.ext
    · ext i
      exact get_vector_ofFn _ _
    · rfl

lemma buildFast_good {n : Nat} (gs : List (List (Fin n) × List (Term (Fin n))))
    (h : ∀ g ∈ gs, g.1.Nodup ∧ ∀ t ∈ g.2, ∀ i, i ∉ g.1 → t.1 i = 0) :
    FastBlock.good (buildFast gs) := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    rcases g with ⟨active, terms⟩
    obtain ⟨hn, ha⟩ := h _ (List.mem_cons_self)
    refine ⟨hn, ?_, ?_, ih (fun g hg => h g (List.mem_cons_of_mem _ hg))⟩
    · intro t ht i hi
      obtain ⟨⟨r,s⟩, hr, rfl⟩ := List.mem_map.mp ht
      simpa using ha (r,s) hr i hi
    · intro i
      change (Vector.ofFn (allBounds (gs.map Prod.snd))).get i = _
      simp [buildFast_terms]

def emptyFastData : List (List (Fin 27) × List (Term (Fin 27))) :=
  emptyOrder.map fun v =>
    let idx := emptyIndices v
    (idx.map (Fin.ofNat 27), localExpand (indexPairs idx))

def emptyFastDegree : Vector Nat 27 := Vector.ofFn fun i => emptyExponents[i.val]!

set_option maxRecDepth 4096 in
lemma emptyFast_terms : emptyFastData.map Prod.snd = emptyBlocks.map localExpand := by
  unfold emptyFastData emptyBlocks
  rw [List.map_map, List.map_map]
  rfl



end F3ViaB
