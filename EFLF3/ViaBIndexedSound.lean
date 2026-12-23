module

public import EFLF3.ViaBPacked
import Mathlib.Tactic

@[expose] public section

namespace F3ViaB

/-- The certificate must place every item on the correct side of every pivot. -/
def TermIndex.check (key : ActivePackedTerm → Nat) : TermIndex → Bool
  | .leaf _ => true
  | .node p l r => (l.items.all fun t => key t < p) &&
      ((r.items.all fun t => p ≤ key t) && (l.check key && r.check key))

lemma TermIndex.select_sound {α : Type} (tree : TermIndex) (key : ActivePackedTerm → Nat)
    (hk : tree.check key = true) (x : Nat) (f : ActivePackedTerm → Option α)
    (hf : ∀ t ∈ tree.items, key t ≠ x → f t = none) :
    (tree.select x).filterMap f = tree.items.filterMap f := by
  induction tree with
  | leaf ts => rfl
  | node p l r ihl ihr =>
    have hh : ((l.items.all fun t => key t < p) = true) ∧
        ((r.items.all fun t => p ≤ key t) = true) ∧
        l.check key = true ∧ r.check key = true := by simpa [TermIndex.check] using hk
    obtain ⟨hl,hr,hlc,hrc⟩ := hh
    simp only [TermIndex.select, TermIndex.items, List.filterMap_append]
    by_cases hp : x < p
    · rw [ite_eq_left hp, ihl hlc (fun t ht => hf t (List.mem_append_left _ ht))]
      have hz : r.items.filterMap f = [] := List.filterMap_eq_nil_iff.mpr fun t ht =>
        hf t (List.mem_append_right _ ht) (fun he => (Nat.not_lt_of_ge (of_decide_eq_true (List.all_eq_true.mp hr t ht))) (he.symm ▸ hp))
      rw [hz, List.append_nil]
    · rw [ite_eq_right hp, ihr hrc (fun t ht => hf t (List.mem_append_right _ ht))]
      have hz : l.items.filterMap f = [] := List.filterMap_eq_nil_iff.mpr fun t ht =>
        hf t (List.mem_append_left _ ht) (fun he => hp (he ▸ of_decide_eq_true (List.all_eq_true.mp hl t ht)))
      rw [hz, List.nil_append]

lemma activeKey_guard (ctx : List (Nat × Nat)) (a b : Nat)
    (h : activeGuard (ctx.map fun (s,c) => (b / s % 32,c)) (ctx.map fun (s,_) => a / s % 32) = true) :
    activeKey ((ctx.filter fun x => x.2 == 0).map Prod.fst) a =
      activeKey ((ctx.filter fun x => x.2 == 0).map Prod.fst) b := by
  induction ctx with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨s,c⟩
    have hh : (a / s % 32 ≤ b / s % 32 ∧ b / s % 32 - a / s % 32 ≤ c) ∧
      activeGuard (ts.map fun (s,c) => (b / s % 32,c)) (ts.map fun (s,_) => a / s % 32) = true := by
      simpa [activeGuard] using h
    have he := ih hh.2
    by_cases hc : c = 0
    · have hm : a / s % 32 = b / s % 32 := by omega
      simp only [List.filter_cons, hc, beq_self_eq_true, ite_true,
        List.map_cons, activeKey, List.foldr_cons]
      change a / s % 32 + _ = b / s % 32 + _
      rw [hm]
      exact congrArg (fun v : Nat => b / s % 32 + 32*v) he
    · simpa [hc] using he

def IndexedBlock.valid (b : IndexedBlock) : Prop :=
  b.index.check (fun t => activeKey b.closed t.1) = true ∧
    ∀ t ∈ b.index.items, t.2.1 = b.context.map (fun (s,_) => t.1 / s % 32)

lemma indexedAdvance_sound (b : IndexedBlock) (d : Nat) (h : b.valid) :
    indexedAdvance b d = activeAdvance (b.context,b.index.items) d := by
  obtain ⟨hindex, hranks⟩ := h
  apply TermIndex.select_sound b.index (fun t => activeKey b.closed t.1) hindex
  rintro ⟨r,ranks,s⟩ ht hf
  change (if activeGuard (b.context.map fun (w,c) => (d / w % 32, c)) ranks then some (d-r,s) else none) = none
  rw [ite_eq_right]
  intro hg
  have he := hranks (r,ranks,s) ht
  exact hf (activeKey_guard b.context r d (he ▸ hg))

lemma indexedCoeff_sound (bs : List IndexedBlock) (d : Nat) (h : ∀ b ∈ bs, b.valid) :
    indexedCoeff bs d = activePackedCoeff (bs.map fun b => (b.context,b.index.items)) d := by
  induction bs generalizing d with
  | nil => rfl
  | cons b bs ih =>
    rw [indexedCoeff, indexedAdvance_sound b d (h b List.mem_cons_self)]
    change ((activeAdvance (b.context,b.index.items) d).map (fun (d',s) => s*indexedCoeff bs d')).sum =
      ((activeAdvance (b.context,b.index.items) d).map
        (fun (d',s) => s*activePackedCoeff (bs.map fun b => (b.context,b.index.items)) d')).sum
    congr 1
    apply List.map_congr_left
    rintro ⟨d',s⟩ _
    exact congrArg (s * ·) (ih d' (fun b hb => h b (List.mem_cons_of_mem _ hb)))

end F3ViaB
