module

public import EFLF3.AlonTarsi
public import EFLF3.ViaBEmpty

@[expose] public section

namespace F3ViaB

open MvPolynomial

abbrev Term (ι : Type*) := (ι →₀ Nat) × Int

noncomputable def termPoly {ι : Type*} (t : Term ι) : MvPolynomial ι ℤ := monomial t.1 t.2
noncomputable def termSum {ι : Type*} (ts : List (Term ι)) : MvPolynomial ι ℤ :=
  (ts.map termPoly).sum

def insertTerm {ι : Type*} [DecidableEq ι] (e : Term ι) : List (Term ι) → List (Term ι)
  | [] => if e.2 = 0 then [] else [e]
  | a :: as => if e.1 = a.1 then
      if e.2 + a.2 = 0 then as else (e.1,e.2+a.2) :: as
    else a :: insertTerm e as

lemma termSum_insert {ι : Type*} [DecidableEq ι] (e : Term ι) (ts : List (Term ι)) :
    termSum (insertTerm e ts) = termPoly e + termSum ts := by
  induction ts with
  | nil =>
    by_cases he : e.2 = 0 <;> simp [insertTerm,termSum,termPoly,he]
  | cons a as ih =>
    by_cases h : e.1 = a.1
    · by_cases hz : e.2 + a.2 = 0
      · simp only [insertTerm,h,hz,ite_true,termSum,List.map_cons,List.sum_cons]
        unfold termPoly
        rw [← add_assoc, h, ← map_add, hz]
        simp
      · simp only [insertTerm,h,hz,ite_true,ite_false,termSum,List.map_cons,List.sum_cons]
        unfold termPoly
        rw [← add_assoc, h, ← map_add]
    · simp only [insertTerm,h,ite_false,termSum,List.map_cons,List.sum_cons] at *
      rw [ih]; ac_rfl

def normalizeTerms {ι : Type*} [DecidableEq ι] : List (Term ι) → List (Term ι)
  | [] => []
  | t :: ts => insertTerm t (normalizeTerms ts)

lemma normalizeTerms_sound {ι : Type*} [DecidableEq ι] (ts : List (Term ι)) :
    termSum (normalizeTerms ts) = termSum ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [normalizeTerms,termSum_insert,ih]; rfl

def fsOf {ι : Type*} [Fintype ι] (f : ι → Nat) : ι →₀ Nat :=
  ⟨Finset.univ.filter (fun i => f i ≠ 0), f, by simp⟩

@[simp] lemma fsOf_apply {ι : Type*} [Fintype ι] (f : ι → Nat) (i : ι) : fsOf f i = f i := rfl

def shiftTerm {ι : Type*} [DecidableEq ι] [Fintype ι] (i : ι) (s : Int) (e : Term ι) : Term ι :=
  (fsOf (fun j => (if j = i then 1 else 0) + e.1 j),s*e.2)

lemma termSum_shift {ι : Type*} [DecidableEq ι] [Fintype ι] (i : ι) (s : Int) (es : List (Term ι)) :
    termSum (es.map (shiftTerm i s)) = monomial (Finsupp.single i 1) s * termSum es := by
  induction es with
  | nil => simp [termSum]
  | cons a as ih =>
    simp only [termSum,List.map_cons,List.sum_cons] at *
    rw [mul_add, ← ih]
    have h : fsOf (fun j => (if j = i then 1 else 0) + a.1 j) = Finsupp.single i 1 + a.1 := by
      ext j; simp [Finsupp.single_apply]
    simp [termPoly,shiftTerm,h]

def localExpand {ι : Type*} [DecidableEq ι] [Fintype ι] : List (ι × ι) → List (Term ι)
  | [] => [(0,1)]
  | (i,j) :: edges =>
    let t := localExpand edges
    normalizeTerms (t.map (shiftTerm j 1) ++ t.map (shiftTerm i (-1)))

lemma localExpand_sound {ι : Type*} [DecidableEq ι] [Fintype ι] (E : List (ι × ι)) :
    termSum (localExpand E) = EFLF3.conflictPolynomial E := by
  induction E with
  | nil => simp [localExpand,termSum,termPoly,EFLF3.conflictPolynomial]
  | cons e E ih =>
    rcases e with ⟨i,j⟩
    simp only [localExpand,normalizeTerms_sound]
    rw [show termSum (((localExpand E).map (shiftTerm j 1)) ++ ((localExpand E).map (shiftTerm i (-1)))) =
      termSum ((localExpand E).map (shiftTerm j 1)) + termSum ((localExpand E).map (shiftTerm i (-1))) by
      simp [termSum]]
    rw [termSum_shift, termSum_shift, ih]
    simp only [EFLF3.conflictPolynomial,List.map_cons,List.prod_cons,sub_mul]
    simp [MvPolynomial.X, sub_eq_add_neg]

/-- The bound propagated for a suffix: a variable cannot contribute more than
its maximum exponent in each factor block. -/
def termBound {ι : Type*} (terms : List (Term ι)) (i : ι) : Nat :=
  (terms.map (fun t => t.1 i)).foldl max 0

def allBounds {ι : Type*} : List (List (Term ι)) → ι → Nat
  | [], _ => 0
  | ts :: tail, i => termBound ts i + allBounds tail i

noncomputable def groupedPoly {ι : Type*} (gs : List (List (Term ι))) : MvPolynomial ι ℤ :=
  (gs.map termSum).prod

def stagedCoeff {ι : Type*} [DecidableEq ι] [Fintype ι] :
    List (List (Term ι)) → (ι →₀ Nat) → Int
  | [], d => if d = 0 then 1 else 0
  | ts :: tail, d =>
    if ∀ i, d i ≤ allBounds (ts :: tail) i then
      (ts.map (fun (r,s) => if ∀ i, r i ≤ d i then s * stagedCoeff tail (fsOf fun i => d i - r i) else 0)).sum
    else 0

end F3ViaB

namespace F3ViaB

open MvPolynomial

lemma term_le_bound {ι : Type*} (ts : List (Term ι)) (t : Term ι) (h : t ∈ ts) (i : ι) :
    t.1 i ≤ termBound ts i := by
  unfold termBound
  have hm := List.mem_map_of_mem (f := fun t : Term ι => t.1 i) h
  generalize (ts.map fun t : Term ι => t.1 i) = xs at *
  have aux : ∀ (xs : List Nat) (z : Nat), z ≤ xs.foldl max z := by
    intro xs
    induction xs with
    | nil => intro z; exact Nat.le_refl z
    | cons a l ih => intro z; exact (Nat.le_max_left z a).trans (ih (max z a))
  have aux₂ : ∀ (xs : List Nat) (z v : Nat), v ∈ xs → v ≤ xs.foldl max z := by
    intro xs
    induction xs with
    | nil => simp
    | cons a ys ih =>
      intro z v hm
      rcases List.mem_cons.mp hm with rfl | ht
      · exact (Nat.le_max_right z v).trans (aux ys (max z v))
      · exact ih (max z a) v ht
  exact aux₂ xs 0 (t.1 i) hm

lemma coeff_termSum_mul {ι : Type*} (ts : List (Term ι)) (d : ι →₀ Nat) (P : MvPolynomial ι ℤ) :
    ((termSum ts) * P).coeff d =
      (ts.map (fun (r,s) => if r ≤ d then s * P.coeff (d-r) else 0)).sum := by
  classical
  induction ts with
  | nil => simp [termSum]
  | cons t ts ih =>
    rw [show termSum (t :: ts) = termPoly t + termSum ts by rfl]
    rw [add_mul, AddMonoidAlgebra.coeff_add, add_apply, ih]
    simp only [List.map_cons,List.sum_cons, termPoly,coeff_monomial_mul']

lemma groupedCoeff_bound {ι : Type*} (gs : List (List (Term ι))) (d : ι →₀ Nat) (i : ι)
    (he : allBounds gs i < d i) : (groupedPoly gs).coeff d = 0 := by
  classical
  induction gs generalizing d with
  | nil =>
    have hd : d ≠ 0 := by
      intro h
      subst d
      simp [allBounds] at he
    simp [groupedPoly, MvPolynomial.coeff_one,hd]
  | cons ts tail ih =>
    rw [show groupedPoly (ts :: tail) = termSum ts * groupedPoly tail by rfl,
      coeff_termSum_mul]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨⟨r,s⟩, hmem,rfl⟩ := List.mem_map.mp hx
    change (if r ≤ d then s * (groupedPoly tail).coeff (d-r) else 0) = 0
    split
    next hr =>
      have hri : r i ≤ termBound ts i := term_le_bound ts _ hmem i
      have hle : r i ≤ d i := hr i
      have ht : allBounds tail i < (d-r) i := by
        simp only [allBounds] at he
        simp only [Finsupp.tsub_apply]
        omega
      simp [ih _ ht]
    next => rfl

lemma stagedCoeff_sound {ι : Type*} [DecidableEq ι] [Fintype ι]
    (gs : List (List (Term ι))) (d : ι →₀ Nat) :
    stagedCoeff gs d = (groupedPoly gs).coeff d := by
  classical
  induction gs generalizing d with
  | nil => simp [stagedCoeff,groupedPoly, MvPolynomial.coeff_one]
  | cons ts tail ih =>
    rw [show groupedPoly (ts :: tail) = termSum ts * groupedPoly tail by rfl,
      coeff_termSum_mul]
    unfold stagedCoeff
    by_cases hcap : ∀ i, d i ≤ allBounds (ts :: tail) i
    · rw [ite_eq_left hcap]
      congr 1
      apply List.map_congr_left
      intro t _
      rcases t with ⟨r,s⟩
      change (if ∀ i, r i ≤ d i then s * stagedCoeff tail (fsOf fun i => d i - r i) else 0) =
        (if r ≤ d then s * (groupedPoly tail).coeff (d-r) else 0)
      have hsub : fsOf (fun i => d i - r i) = d-r := by ext i; simp
      rw [hsub,ih]
      exact if_congr Iff.rfl rfl rfl
    · push Not at hcap
      obtain ⟨i,hi⟩ := hcap
      have hh : ¬∀ i, d i ≤ allBounds (ts :: tail) i := fun h => (Nat.not_le_of_gt hi) (h i)
      rw [ite_eq_right hh, ← coeff_termSum_mul]
      exact (groupedCoeff_bound (ts :: tail) d i hi).symm

lemma groupedPoly_localExpand {ι : Type*} [DecidableEq ι] [Fintype ι] (gs : List (List (ι × ι))) :
    groupedPoly (gs.map localExpand) = EFLF3.conflictPolynomial gs.flatten := by
  induction gs with
  | nil => rfl
  | cons s ss ih =>
    rw [show groupedPoly ((s :: ss).map localExpand) = termSum (localExpand s) * groupedPoly (ss.map localExpand) by rfl,
       localExpand_sound, ih]
    simp [EFLF3.conflictPolynomial, List.map_append, List.prod_append]

end F3ViaB

namespace F3ViaB

def indexPairs (xs : List Nat) : List (Fin 27 × Fin 27) :=
  match xs with
  | [] => []
  | i :: is => (is.map fun j => (Fin.ofNat 27 i,Fin.ofNat 27 j)) ++ indexPairs is

def emptyOrder : List Nat := [11,6,5,10,1,3,7,2,9,0,4,8]

def emptyIndices (vertex : Nat) : List Nat := (incident emptyEdges vertex).map Prod.fst

def emptyBlocks : List (List (Fin 27 × Fin 27)) :=
  emptyOrder.map fun vertex => indexPairs (emptyIndices vertex)

def emptyAdj (i j : Fin 27) : Prop := i ≠ j ∧ adjacent (emptyEdges[i.val]!) (emptyEdges[j.val]!) = true

instance (i j : Fin 27) : Decidable (emptyAdj i j) := inferInstanceAs (Decidable (_ ∧ _))

theorem empty_conflict_coverage : ∀ i j, emptyAdj i j →
    (i,j) ∈ emptyBlocks.flatten ∨ (j,i) ∈ emptyBlocks.flatten := by decide +kernel

def emptyDegree : Fin 27 →₀ Nat := fsOf fun i => emptyExponents[i.val]!

theorem empty_degree_check : ∑ i : Fin 27, emptyDegree i = emptyBlocks.flatten.length := by
  decide +kernel

theorem empty_exponents_lt_six : ∀ i : Fin 27, emptyDegree i < 6 := by decide +kernel

end F3ViaB
