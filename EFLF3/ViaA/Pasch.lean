module

public import EFLF3.ViaA.PaschLocal
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace EFLF3.ViaA

open Finset

private def checkedSwap (p : Fin 3 → Bool) (i : Fin 3) : Equiv.Perm (Fin 3) :=
  if p i then Equiv.swap 1 2 else Equiv.refl _

private theorem recode_injective (p : Fin 3 → Equiv.Perm (Fin 3)) :
    Function.Injective (recode p) := by
  intro a b h
  funext i
  exact (p i).injective (congrFun h i)

private theorem isPasch_spec (s : Finset PrivateCode) : isPasch s = true ↔
    s.card = 4 ∧ ∀ a ∈ s, ∀ b ∈ s,
      a = b ∨ (Finset.univ.filter fun i : Fin 3 => a i = b i).card = 1 := by
  simp [isPasch]

private def paschZero := pt 0 0 0

private def paschCandidates : Finset PrivateCode :=
  Finset.univ.filter fun t => (Finset.univ.filter fun i : Fin 3 => paschZero i = t i).card = 1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem small_pasch_check : ∀ r ∈ paschCandidates.powersetCard 3,
    isPasch (insert paschZero r) = true → ∃ p : Fin 3 → Bool,
      (insert paschZero r).image (recode (checkedSwap p)) = standardPasch := by
  decide +kernel

private theorem normalized_pasch_check : ∀ b c d : PrivateCode,
    isPasch {pt 0 0 0, b, c, d} = true →
      ∃ p : Fin 3 → Bool,
        ({pt 0 0 0, b, c, d} : Finset PrivateCode).image (recode (checkedSwap p)) = standardPasch := by
  intro b c d hs
  let s : Finset PrivateCode := {paschZero, b, c, d}
  change isPasch s = true at hs
  have hz : paschZero ∈ s := Finset.mem_insert_self _ _
  have hS := (isPasch_spec s).mp hs
  let r := s.erase paschZero
  have hr : r ∈ paschCandidates.powersetCard 3 := by
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro t ht
      obtain ⟨htn, hts⟩ := Finset.mem_erase.mp ht
      rcases hS.2 paschZero hz t hts with h | h
      · exact (htn h.symm).elim
      · simp [paschCandidates, h]
    · rw [Finset.card_erase_of_mem hz, hS.1]
  have hr' := small_pasch_check r hr
  rw [show insert paschZero r = s from Finset.insert_erase hz] at hr'
  exact hr' hs

private theorem isPasch_image (s : Finset PrivateCode) (p : Fin 3 → Equiv.Perm (Fin 3))
    (hs : isPasch s = true) : isPasch (s.image (recode p)) = true := by
  rw [isPasch_spec] at hs ⊢
  refine ⟨by rw [Finset.card_image_of_injective _ (recode_injective p), hs.1], ?_⟩
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  rcases hs.2 x hx y hy with h | h
  · exact Or.inl (congrArg (recode p) h)
  · right
    have he : (Finset.univ.filter fun i : Fin 3 => recode p x i = recode p y i) =
        (Finset.univ.filter fun i : Fin 3 => x i = y i) := by
      ext i
      simp [recode]
    rwa [he]

/-- Every Pasch has the given normal form under relabeling private points in
individual groups. Group labels are unchanged. -/
theorem pasch_recode (s : Finset PrivateCode) (hs : isPasch s = true) :
    ∃ p : Fin 3 → Equiv.Perm (Fin 3), s.image (recode p) = standardPasch := by
  have hcard := ((isPasch_spec s).mp hs).1
  obtain ⟨a, b, c, d, _, _, _, _, _, _, rfl⟩ := Finset.card_eq_four.mp hcard
  let p : Fin 3 → Equiv.Perm (Fin 3) := fun i => Equiv.swap (a i) 0
  have ha : recode p a = pt 0 0 0 := by
    funext i
    fin_cases i <;> simp [recode, p, pt]
  have hi := isPasch_image {a,b,c,d} p hs
  simp only [Finset.image_insert, Finset.image_singleton, ha] at hi
  obtain ⟨q, hq⟩ := normalized_pasch_check _ _ _ hi
  refine ⟨fun i => (p i).trans (checkedSwap q i), ?_⟩
  calc
    _ = (({a,b,c,d} : Finset PrivateCode).image (recode p)).image (recode (checkedSwap q)) :=
      Finset.image_image.symm
    _ = standardPasch := by
      simp only [Finset.image_insert, Finset.image_singleton, ha] at hq ⊢
      exact hq

end EFLF3.ViaA
