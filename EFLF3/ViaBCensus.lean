module

public import EFLF3.ViaBFinite

@[expose] public section

namespace F3ViaB

/-- Depth-first exact-size certification. The chosen branch discards all
incompatible triples before recursing, rather than generating/filtering tails. -/
def checkExact (check : List Triple → Bool) (fuel k : Nat) (pre xs : List Triple) : Bool :=
  match k with
  | 0 => check pre.reverse
  | k+1 => match fuel, xs with
    | fuel+1, a :: l =>
      checkExact check fuel (k+1) pre l &&
      checkExact check fuel k (a :: pre) (l.filter (compatible a))
    | _, _ => true

theorem sublist_filter_of_all {α : Type} (p : α → Bool) {ys xs : List α}
    (h : ys.Sublist xs) (ha : ∀ a ∈ ys, p a = true) : ys.Sublist (xs.filter p) := by
  have hy : ys.filter p = ys := List.filter_eq_self.mpr ha
  rw [← hy]
  exact h.filter p

theorem checkExact_sound (check : List Triple → Bool) (fuel k : Nat) (pre xs ys : List Triple)
    (hfu : xs.length ≤ fuel) (hs : ys.Sublist xs) (hk : ys.length = k)
    (hp : ys.Pairwise (fun a b => compatible a b = true))
    (h : checkExact check fuel k pre xs = true) : check (pre.reverse ++ ys) = true := by
  induction fuel generalizing k pre xs ys with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hfu)
    subst xs
    simp at hs
    subst ys
    subst k
    simpa [checkExact] using h
  | succ fuel ih =>
    cases k with
    | zero =>
      have hy : ys = [] := List.length_eq_zero_iff.mp hk
      subst ys
      simpa [checkExact] using h
    | succ k =>
      cases xs with
      | nil =>
        simp at hs
        simp [hs] at hk
      | cons a xs =>
        have hl : xs.length ≤ fuel := Nat.le_of_succ_le_succ hfu
        have hh := Bool.and_eq_true_iff.mp h
        cases hs with
        | cons _ hs => exact ih (k+1) pre xs ys hl hs hk hp hh.1
        | @cons_cons ys _ _ hs =>
          have hp' := List.pairwise_cons.mp hp
          have hsub := sublist_filter_of_all (compatible a) hs hp'.1
          have hfl := Nat.le_trans (List.length_filter_le (p := compatible a) xs) hl
          have hyl : ys.length = k := Nat.succ.inj hk
          simpa using ih k (a :: pre) (xs.filter (compatible a)) ys hfl hsub hyl hp'.2 hh.2

theorem checkExact_step (check : List Triple → Bool) (fuel k : Nat)
    (pre xs : List Triple) (a : Triple)
    (skip : checkExact check fuel (k+1) pre xs = true)
    (keep : checkExact check fuel k (a :: pre) (xs.filter (compatible a)) = true) :
    checkExact check (fuel+1) (k+1) pre (a :: xs) = true :=
  Bool.and_eq_true_iff.mpr ⟨skip, keep⟩

end F3ViaB
