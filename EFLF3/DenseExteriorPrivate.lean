module

public import EFLF3.DenseOrdinarySeven
import Mathlib.Tactic

namespace EFLF3.Triangle

variable {S : LinearSpace} (tr : Triangle S)

/-- For every dense triangle case, the core-touching exterior lines and
all private triples admit a common twelve-colour extension. Only the
interior pairs, the anchors and the purely exterior lines are left out. -/
public theorem dense_colour_exterior_and_private {α : Type*} [DecidableEq α] (enc : α ↪ ℤ)
    (hT : 7 ≤ tr.T) (P : Finset α) (hP : P.card = 12) (reserved : Fin 3 ↪ α)
    (hRP : ∀ i, reserved i ∈ P) :
    ∃ f : Line → α, ProperOn (tr.exteriorCoreFamily ∪ tr.privateTriples) f ∧
      ∀ L ∈ tr.exteriorCoreFamily ∪ tr.privateTriples, f L ∈ P := by
  have h9 := tr.T_le_nine
  by_cases e9 : tr.T = 9
  · exact tr.nine_colour_exterior_and_private enc e9 P hP reserved hRP
  by_cases e8 : tr.T = 8
  · exact tr.eight_colour_exterior_and_private enc e8 P hP reserved hRP
  have e7 : tr.T = 7 := by omega
  obtain ⟨k,p,hNorm⟩ := tr.classify_privateCore hT
  have h7 : (denseRepresentative k).card = 7 := by
    have h := congrArg Finset.card hNorm
    rw [tr.card_privateCore,e7,Finset.card_image_of_injective _ (actCore_injective p)] at h
    exact h.symm
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 :=
    (by decide +kernel : ∀ k : Fin 6, (denseRepresentative k).card = 7 → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k h7
  rcases hk with h0 | h1 | rfl | rfl
  · exact tr.seven_ordinary_exterior_and_private enc p k (Or.inl h0) hNorm P hP (reserved 0) (hRP 0)
  · exact tr.seven_ordinary_exterior_and_private enc p k (Or.inr h1) hNorm P hP (reserved 0) (hRP 0)
  · let emb : Fin 2 ↪ Fin 3 := ⟨fun i => ⟨i.val,by omega⟩,fun i j h => Fin.ext (congrArg (fun x : Fin 3 => x.val) h)⟩
    exact tr.pasch_colour_exterior_and_private enc p hNorm P hP (emb.trans reserved) (fun i => hRP (emb i))
  · exact tr.seven_boosted_exterior_and_private enc p hNorm P hP (reserved 0) (hRP 0)

end EFLF3.Triangle
