module

public import EFLF3.ViaBEmptyLists

public section

/-- The order-15 F3 triangle with at most six private triples has a proper
    line colouring in a palette of fifteen colours. -/
theorem EFLF3.f3_triangle_low (S : EFLF3.LinearSpace) (tr : EFLF3.Triangle S)
    (hT : tr.T ≤ 6) : EFLF3.Colourable15 S := by
  by_cases h0 : tr.T = 0
  · exact tr.viaB_empty_cut h0
  · exact tr.viaB_nonempty_cut (Nat.pos_of_ne_zero h0) hT
