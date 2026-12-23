module

public import EFLF3.DenseCore
public import EFLF3.MultipartiteLists
import Mathlib.Tactic

namespace EFLF3

/-- List-colouring of the private conflict graph, one vertex per transversal. -/
@[expose] public def CoreListColouring {α : Type*} [DecidableEq α] (F : Finset CoreTriple)
    (L : F → Finset α) : Prop :=
  HasListColouring (fun a b : F => a ≠ b ∧ coreMeet a.val b.val) L

private def partOf {ι κ μ : Type*} : ι ⊕ κ ⊕ μ → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

private theorem viaIndexing {ι κ μ α : Type*} [DecidableEq α]
    (F : Finset CoreTriple) (L : F → Finset α) (idx : ι ⊕ κ ⊕ μ → CoreTriple)
    (hmem : ∀ i, idx i ∈ F) (hcover : ∀ a ∈ F, ∃ i, idx i = a)
    (hconf : ∀ i j, idx i ≠ idx j → coreMeet (idx i) (idx j) → partOf i ≠ partOf j)
    (hcolour : ThreePartLists (fun i => L ⟨idx (.inl i), hmem _⟩)
      (fun i => L ⟨idx (.inr (.inl i)), hmem _⟩) (fun i => L ⟨idx (.inr (.inr i)), hmem _⟩)) :
    CoreListColouring F L := by
  classical
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := hcolour
  let p : ι ⊕ κ ⊕ μ → α := fun i => match i with
    | .inl i => a i
    | .inr (.inl i) => b i
    | .inr (.inr i) => c i
  have hp (i : ι ⊕ κ ⊕ μ) : p i ∈ L ⟨idx i, hmem i⟩ := by
    rcases i with i | (i | i)
    exacts [ha i, hb i, hc i]
  have hcross (i j : ι ⊕ κ ⊕ μ) (hne : partOf i ≠ partOf j) : p i ≠ p j := by
    rcases i with i | (i | i) <;> rcases j with j | (j | j)
    · exact False.elim (hne rfl)
    · exact hab i j
    · exact hac i j
    · exact Ne.symm (hab j i)
    · exact False.elim (hne rfl)
    · exact hbc i j
    · exact Ne.symm (hac j i)
    · exact Ne.symm (hbc j i)
    · exact False.elim (hne rfl)
  have hsel : ∀ u : F, ∃ i, idx i = u.val := fun u => hcover u.val u.property
  choose g hg using hsel
  refine ⟨fun u => p (g u), ?_, ?_⟩
  · intro u
    have hu : (⟨idx (g u), hmem (g u)⟩ : F) = u := Subtype.ext (hg u)
    simpa only [congrArg L hu] using hp (g u)
  · intro u v hv
    apply hcross
    apply hconf
    · rw [hg, hg]
      exact fun e => hv.1 (Subtype.ext e)
    · simpa only [hg] using hv.2

private abbrev V333 := Fin 3 ⊕ Fin 3 ⊕ Fin 3

private def modularIndex (i : V333) : CoreTriple :=
  let d := partOf i
  let b := match i with | .inl b => b | .inr (.inl b) => b | .inr (.inr b) => b
  (b+d, b, (b+d)+b)

private theorem modularIndex_mem : ∀ i : V333, modularIndex i ∈ modularCore := by decide +kernel
private theorem modularIndex_cover : ∀ a : CoreTriple, a ∈ modularCore →
    ∃ i : V333, modularIndex i = a := by decide +kernel
private theorem modularIndex_conf : ∀ i j : V333,
    modularIndex i ≠ modularIndex j → coreMeet (modularIndex i) (modularIndex j) →
      partOf i ≠ partOf j := by decide +kernel

/-- Four available colours per triple colour the complete modular core. -/
public theorem modularCore_choose4 {α : Type*} [DecidableEq α] (L : modularCore → Finset α)
    (hL : ∀ x, 4 ≤ (L x).card) : CoreListColouring modularCore L := by
  apply viaIndexing _ L modularIndex modularIndex_mem modularIndex_cover modularIndex_conf
  exact chooseLists333 _ _ _ (fun i => hL ⟨_, modularIndex_mem (.inl i)⟩)
    (fun i => hL ⟨_, modularIndex_mem (.inr (.inl i))⟩)
    (fun i => hL ⟨_, modularIndex_mem (.inr (.inr i))⟩)

private abbrev V322 := Fin 3 ⊕ Fin 2 ⊕ Fin 2

private def dense0Index : V322 → CoreTriple
  | .inl i => if i = 0 then (0,2,2) else if i = 1 then (1,1,1) else (2,0,0)
  | .inr (.inl i) => if i = 0 then (0,0,1) else (1,2,0)
  | .inr (.inr i) => if i = 0 then (0,1,0) else (1,0,2)

private theorem dense0Index_mem : ∀ i : V322, dense0Index i ∈ denseRepresentative 0 := by decide +kernel
private theorem dense0Index_cover : ∀ a : CoreTriple, a ∈ denseRepresentative 0 →
    ∃ i : V322, dense0Index i = a := by decide +kernel
private theorem dense0Index_conf : ∀ i j : V322,
    dense0Index i ≠ dense0Index j → coreMeet (dense0Index i) (dense0Index j) →
      partOf i ≠ partOf j := by decide +kernel

/-- Three available colours per triple colour the `305418` core. -/
public theorem dense0_choose3 {α : Type*} [DecidableEq α] (L : (denseRepresentative 0) → Finset α)
    (hL : ∀ x, 3 ≤ (L x).card) : CoreListColouring (denseRepresentative 0) L := by
  apply viaIndexing _ L dense0Index dense0Index_mem dense0Index_cover dense0Index_conf
  exact chooseLists322 _ _ _ (fun i => hL ⟨_, dense0Index_mem (.inl i)⟩)
    (fun i => hL ⟨_, dense0Index_mem (.inr (.inl i))⟩)
    (fun i => hL ⟨_, dense0Index_mem (.inr (.inr i))⟩)

private abbrev V331 := Fin 3 ⊕ Fin 3 ⊕ Unit

private def dense1Index : V331 → CoreTriple
  | .inl i => if i = 0 then (0,2,1) else if i = 1 then (1,0,2) else (2,1,0)
  | .inr (.inl i) => if i = 0 then (0,1,2) else if i = 1 then (1,2,0) else (2,0,1)
  | .inr (.inr _) => (0,0,0)

private theorem dense1Index_mem : ∀ i : V331, dense1Index i ∈ denseRepresentative 1 := by decide +kernel
private theorem dense1Index_cover : ∀ a : CoreTriple, a ∈ denseRepresentative 1 →
    ∃ i : V331, dense1Index i = a := by decide +kernel
private theorem dense1Index_conf : ∀ i j : V331,
    dense1Index i ≠ dense1Index j → coreMeet (dense1Index i) (dense1Index j) →
      partOf i ≠ partOf j := by decide +kernel

/-- Three available colours per triple colour the `2656417` core. -/
public theorem dense1_choose3 {α : Type*} [DecidableEq α] (L : (denseRepresentative 1) → Finset α)
    (hL : ∀ x, 3 ≤ (L x).card) : CoreListColouring (denseRepresentative 1) L := by
  apply viaIndexing _ L dense1Index dense1Index_mem dense1Index_cover dense1Index_conf
  exact chooseLists331 _ _ _ (fun i => hL ⟨_, dense1Index_mem (.inl i)⟩)
    (fun i => hL ⟨_, dense1Index_mem (.inr (.inl i))⟩)
    (hL ⟨_, dense1Index_mem (.inr (.inr ()))⟩)

/-- Restrict a list-colourability result to an induced subgraph, padding the
missing vertices' lists with any finite list of the required size. -/
public theorem restrict_core_list_property {α : Type*} [DecidableEq α]
    (F G : Finset CoreTriple) (hFG : F ⊆ G) (k : ℕ) (P : Finset α) (hP : k ≤ P.card)
    (hG : ∀ L : G → Finset α, (∀ x, k ≤ (L x).card) → CoreListColouring G L)
    (L : F → Finset α) (hL : ∀ x, k ≤ (L x).card) : CoreListColouring F L := by
  let M : G → Finset α := fun x => if h : x.val ∈ F then L ⟨x.val, h⟩ else P
  have hM (x : G) : k ≤ (M x).card := by
    by_cases hx : x.val ∈ F
    · simpa [M, hx] using hL ⟨x.val, hx⟩
    · simpa [M, hx] using hP
  obtain ⟨f, hf, hproper⟩ := hG M hM
  let g : F → G := fun x => ⟨x.val, hFG x.property⟩
  refine ⟨fun x => f (g x), ?_, ?_⟩
  · intro x
    simpa [M, g, x.property] using hf (g x)
  · intro x y hxy
    apply hproper (g x) (g y)
    exact ⟨fun e => hxy.1 (Subtype.ext (congrArg (fun z : G => z.val) e)), hxy.2⟩

public theorem dense4_choose4 {α : Type*} [DecidableEq α] (L : (denseRepresentative 4) → Finset α)
    (hL : ∀ x, 4 ≤ (L x).card) : CoreListColouring (denseRepresentative 4) L := by
  have hsub : denseRepresentative 4 ⊆ modularCore := by decide +kernel
  have hm : (0,1,1) ∈ denseRepresentative 4 := by decide +kernel
  exact restrict_core_list_property _ _ hsub 4 (L ⟨_, hm⟩) (hL _) modularCore_choose4 L hL

public theorem dense5_choose4 {α : Type*} [DecidableEq α] (L : (denseRepresentative 5) → Finset α)
    (hL : ∀ x, 4 ≤ (L x).card) : CoreListColouring (denseRepresentative 5) L :=
  modularCore_choose4 L hL

/-- Transport list-colourability along a relabelling of a private core. -/
public theorem core_list_relabel {α : Type*} [DecidableEq α]
    (F : Finset CoreTriple) (p : CoreAction) (k : ℕ)
    (hF : ∀ L : F → Finset α, (∀ x, k ≤ (L x).card) → CoreListColouring F L)
    (L : (F.image (actCore p)) → Finset α) (hL : ∀ x, k ≤ (L x).card) :
    CoreListColouring (F.image (actCore p)) L := by
  classical
  let g : F → (F.image (actCore p)) := fun x => ⟨actCore p x.val, Finset.mem_image_of_mem _ x.property⟩
  have hsurj : Function.Surjective g := by
    intro x
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp x.property
    exact ⟨⟨y, hy⟩, Subtype.ext heq⟩
  choose f hf using hsurj
  obtain ⟨a, ha, hp⟩ := hF (fun x => L (g x)) (fun x => hL (g x))
  refine ⟨fun x => a (f x), ?_, ?_⟩
  · intro x
    simpa only [hf] using ha (f x)
  · intro x y hxy
    apply hp
    constructor
    · exact fun e => hxy.1 (by rw [←hf x, ←hf y, e])
    · apply (actCore_preserves_meet p _ _).mp
      have hx := congrArg Subtype.val (hf x)
      have hy := congrArg Subtype.val (hf y)
      change actCore p (f x).val = x.val at hx
      change actCore p (f y).val = y.val at hy
      simpa [hx, hy] using hxy.2

end EFLF3
