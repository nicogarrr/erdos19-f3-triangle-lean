module

public import EFLF3.ViaBEncodingSound
import Mathlib.Tactic

@[expose] public section

namespace F3ViaB

def packFn {n : Nat} (f : Fin n → Nat) : Nat := packDegrees (List.ofFn f)

lemma packFn_add {n : Nat} (f g : Fin n → Nat) :
    packFn (fun i => f i + g i) = packFn f + packFn g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [packFn, List.ofFn_succ, packDegrees] at ih ⊢
    rw [ih]
    omega

lemma packFn_single {n : Nat} (i : Fin n) : packFn (fun j => if j = i then 1 else 0) = 32^i.val := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have hz : ∀ k, packFn (fun _ : Fin k => 0) = 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          change packFn (fun _ : Fin (k+1) => 0) = 0
          simpa [packFn, List.ofFn_succ, packDegrees] using ih
      have ht : (fun j : Fin n => if j.succ = (0 : Fin (n+1)) then 1 else 0) = fun _ => 0 := by
        funext j
        simp
      simp only [packFn, List.ofFn_succ, packDegrees]
      rw [ht]
      change 1 + 32*packFn (fun _ : Fin n => 0) = 1
      rw [hz]
    · simp only [packFn, List.ofFn_succ, packDegrees, Fin.val_succ]
      have ht : (fun j' : Fin n => if j'.succ = j.succ then 1 else 0) = fun j' => if j' = j then 1 else 0 := by
        funext x; simp
      rw [ht]
      change (if (0 : Fin (n+1)) = j.succ then 1 else 0) + 32*packFn (fun x => if x = j then 1 else 0) = _
      simp [ih j, pow_succ', Ne.symm (Fin.succ_ne_zero j)]

lemma packFn_digit {n : Nat} (f : Fin n → Nat) (i : Fin n) (hf : ∀ j, f j < 32) :
    packedDigit (packFn f) i.val = f i := by
  have hi : i.val < (List.ofFn f).length := by simp
  rw [packFn, packedDigit_get _ _ hi, List.getElem_ofFn]
  intro a ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  exact hf j

lemma packFn_inj {n : Nat} (f g : Fin n → Nat) (hf : ∀ j, f j < 32) (hg : ∀ j, g j < 32)
    (h : packFn f = packFn g) : f = g := by
  funext i
  rw [← packFn_digit f i hf, h, packFn_digit g i hg]

lemma insertTerm_preserves {n : Nat} (I : (Fin n →₀ Nat) → Prop) (t : Term (Fin n))
    (ts : List (Term (Fin n))) (ht : I t.1) (hs : ∀ s ∈ ts, I s.1) :
    ∀ s ∈ insertTerm t ts, I s.1 := by
  induction ts with
  | nil =>
    by_cases h : t.2 = 0 <;> simp [insertTerm,h,ht]
  | cons a ts ih =>
    have ha := hs a List.mem_cons_self
    have hts := fun s hm => hs s (List.mem_cons_of_mem _ hm)
    by_cases h : t.1 = a.1
    · by_cases hz : t.2+a.2 = 0
      · simpa [insertTerm,h,hz] using hts
      · simpa [insertTerm,h,hz, ha] using hts
    · simpa [insertTerm,h, ha] using ih hts

lemma normalizeTerms_preserves {n : Nat} (I : (Fin n →₀ Nat) → Prop) (ts : List (Term (Fin n)))
    (h : ∀ t ∈ ts, I t.1) : ∀ t ∈ normalizeTerms ts, I t.1 := by
  induction ts with
  | nil => simp [normalizeTerms]
  | cons t ts ih =>
    exact insertTerm_preserves I t (normalizeTerms ts) (h t List.mem_cons_self)
      (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

lemma localExpand_exp_le {n : Nat} (es : List (Fin n × Fin n))
    (t : Term (Fin n)) (ht : t ∈ localExpand es) (i : Fin n) : t.1 i ≤ es.length := by
  induction es generalizing t with
  | nil =>
    have h : t = (0,1) := by simpa [localExpand] using ht
    subst t
    simp
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    apply normalizeTerms_preserves (fun r => r i ≤ ((a,b)::es).length) _ _ t ht
    intro t ht
    obtain ht | ht := List.mem_append.mp ht
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
      have he := ih s hs
      simp [shiftTerm]
      split <;> omega
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
      have he := ih s hs
      simp [shiftTerm]
      split <;> omega

lemma localExpand_exp_zero {n : Nat} (es : List (Fin n × Fin n)) (i : Fin n)
    (hi : ∀ e ∈ es, i ≠ e.1 ∧ i ≠ e.2) (t : Term (Fin n)) (ht : t ∈ localExpand es) : t.1 i = 0 := by
  induction es generalizing t with
  | nil =>
    have h : t = (0,1) := by simpa [localExpand] using ht
    subst t
    simp
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have hab := hi (a,b) List.mem_cons_self
    have hes := fun e h => hi e (List.mem_cons_of_mem _ h)
    apply normalizeTerms_preserves (fun r => r i = 0) _ _ t ht
    intro t ht
    obtain ht | ht := List.mem_append.mp ht
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
      simp [shiftTerm, hab.2, ih hes s hs]
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
      simp [shiftTerm, hab.1, ih hes s hs]

def packedTerm {n : Nat} (t : Term (Fin n)) : Nat × Int := (packFn t.1, t.2)

def packedInsert (t : Nat × Int) : List (Nat × Int) → List (Nat × Int)
  | [] => if t.2 = 0 then [] else [t]
  | a :: as => if t.1 = a.1 then
      if t.2+a.2 = 0 then as else (t.1,t.2+a.2) :: as
    else a :: packedInsert t as

def packedNormalize : List (Nat × Int) → List (Nat × Int)
  | [] => []
  | t :: ts => packedInsert t (packedNormalize ts)

lemma packedTerm_shift {n : Nat} (i : Fin n) (s : Int) (t : Term (Fin n)) :
    packedTerm (shiftTerm i s t) = (32^i.val + (packedTerm t).1, s*t.2) := by
  change (packFn (fun j => (if j = i then 1 else 0) + t.1 j), s*t.2) =
    (32^i.val + packFn t.1, s*t.2)
  rw [packFn_add, packFn_single]

lemma packedTerm_insert {n : Nat} (t : Term (Fin n)) (ts : List (Term (Fin n)))
    (ht : ∀ i, t.1 i < 32) (hs : ∀ s ∈ ts, ∀ i, s.1 i < 32) :
    (insertTerm t ts).map packedTerm = packedInsert (packedTerm t) (ts.map packedTerm) := by
  induction ts with
  | nil => simp [insertTerm,packedInsert,packedTerm]; split <;> rfl
  | cons a ts ih =>
    have ha := hs a List.mem_cons_self
    have hts := fun s h => hs s (List.mem_cons_of_mem _ h)
    have he : (packedTerm t).1 = (packedTerm a).1 ↔ t.1 = a.1 := by
      constructor
      · intro he
        exact DFunLike.coe_injective (packFn_inj _ _ ht ha he)
      · intro he; exact congrArg packFn (congrArg DFunLike.coe he)
    simp only [List.map_cons, insertTerm, packedInsert, he]
    by_cases hn : t.1 = a.1
    · simp only [hn, ite_true]
      by_cases hs : t.2 + a.2 = 0 <;> simp [packedTerm,hn,hs]
    · simp [hn, ih hts]

lemma packedTerm_normalize {n : Nat} (ts : List (Term (Fin n)))
    (hs : ∀ s ∈ ts, ∀ i, s.1 i < 32) :
    (normalizeTerms ts).map packedTerm = packedNormalize (ts.map packedTerm) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [normalizeTerms, List.map_cons, packedNormalize, packedTerm_insert, ih]
    · exact fun s h => hs s (List.mem_cons_of_mem _ h)
    · exact hs t List.mem_cons_self
    · exact normalizeTerms_preserves (fun r => ∀ i, r i < 32) _ (fun s h => hs s (List.mem_cons_of_mem _ h))

def packedExpand {n : Nat} : List (Fin n × Fin n) → List (Nat × Int)
  | [] => [(0,1)]
  | (i,j) :: xs =>
    let t := packedExpand xs
    packedNormalize ((t.map fun (r,s) => (32^j.val+r,s)) ++ (t.map fun (r,s) => (32^i.val+r,-s)))

lemma localExpand_packed {n : Nat} (es : List (Fin n × Fin n)) (h : es.length < 32) :
    (localExpand es).map packedTerm = packedExpand es := by
  induction es with
  | nil =>
    change [(packFn (fun _ : Fin n => 0),1)] = [(0,1)]
    induction n with
    | zero => rfl
    | succ n ih => simpa [packFn,List.ofFn_succ,packDegrees] using ih
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [localExpand, packedTerm_normalize, packedExpand]
    · rw [← ih (by simp only [List.length_cons] at h; omega)]
      simp only [List.map_append, List.map_map]
      congr 1
      apply congrArg₂ List.append
      · apply List.map_congr_left
        intro t _
        simp only [Function.comp_apply, packedTerm_shift, one_mul]
        rfl
      · apply List.map_congr_left
        intro t _
        simp only [Function.comp_apply, packedTerm_shift, neg_one_mul]
        rfl
    · intro t ht i
      obtain ht | ht := List.mem_append.mp ht
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
        have hle := localExpand_exp_le es s hs i
        simp only [shiftTerm,fsOf_apply]
        simp only [List.length_cons] at h
        split <;> omega
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
        have hle := localExpand_exp_le es s hs i
        simp only [shiftTerm,fsOf_apply]
        simp only [List.length_cons] at h
        split <;> omega

end F3ViaB
