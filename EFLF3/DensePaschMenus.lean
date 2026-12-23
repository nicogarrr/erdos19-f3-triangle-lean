module

public import EFLF3.DensePaschGeometry
import Mathlib.Tactic

namespace EFLF3.Triangle

variable {S : LinearSpace} (tr : Triangle S)

private def contactCode {β : Type*} [DecidableEq β] (f : Fin 3 → β) (i : Fin 3) : Fin 3 :=
  if f i = f 0 then 0 else if f i = f 1 then 1 else 2

private theorem contactCode_spec {β : Type*} [DecidableEq β] (f : Fin 3 → β) (i j : Fin 3) :
    contactCode f i = contactCode f j ↔ f i = f j := by
  have hEval (a : Fin 3) : f (contactCode f a) = f a := by
    unfold contactCode
    split
    · rename_i h; exact h.symm
    split
    · rename_i h; exact h.symm
    rename_i h0 h1
    fin_cases a <;> simp_all
  constructor
  · intro h; exact (hEval i).symm.trans (h ▸ hEval j)
  · intro h; simp [contactCode,h]

private theorem contactCode_card {β : Type*} [DecidableEq β] (f : Fin 3 → β) :
    (Finset.univ.image (contactCode f)).card = (Finset.univ.image f).card := by
  have hEval (a : Fin 3) : f (contactCode f a) = f a := by
    unfold contactCode
    split
    · rename_i h; exact h.symm
    split
    · rename_i h; exact h.symm
    rename_i h0 h1
    fin_cases a <;> simp_all
  have he : (Finset.univ.image (contactCode f)).image f = Finset.univ.image f := by
    rw [Finset.image_image]
    simp only [Function.comp_def,hEval]
  rw [← he]
  symm
  apply Finset.card_image_iff.mpr
  intro i hi j hj hij
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hj
  exact (contactCode_spec f a b).mpr ((hEval a).symm.trans (hij.trans (hEval b)))

private def soloCode (f : Fin 3 → Fin 3) (i : Fin 3) : Prop := ∀ j, f j = f i → j = i

private instance (f : Fin 3 → Fin 3) (i : Fin 3) : Decidable (soloCode f i) :=
  inferInstanceAs (Decidable (∀ j : Fin 3, f j = f i → j = i))

private def codedMenu (f : Fin 3 → Fin 3) : RowMenu :=
  if soloCode f 0 ∧ soloCode f 1 then 7 else if soloCode f 0 then 1 else
    if soloCode f 1 then 2 else if soloCode f 2 then 4 else 0

private instance (m : RowMenu) : Decidable (admissibleRowMenu m) := by unfold admissibleRowMenu; infer_instance
private instance (m : RowMenu) : Decidable (oneRowMenu m) := by unfold oneRowMenu; infer_instance
private instance (m : RowMenu) (r : RowCode) : Decidable (rowAllowed m r) := by unfold rowAllowed; infer_instance

private theorem coded_admissible : ∀ f : Fin 3 → Fin 3, admissibleRowMenu (codedMenu f) := by decide +kernel
private theorem coded_allowed : ∀ f : Fin 3 → Fin 3, ∀ a : Fin 3,
    rowAllowed (codedMenu f) a.castSucc ↔ soloCode f a := by decide +kernel
private theorem coded_card : ∀ f : Fin 3 → Fin 3,
    rowDegree (codedMenu f) = (Finset.univ.image f).card := by decide +kernel
private theorem coded_single_equal : ∀ f g : Fin 3 → Fin 3,
    oneRowMenu (codedMenu f) → codedMenu f = codedMenu g →
      ∃ a b : Fin 3, a ≠ b ∧ f a = f b ∧ g a = g b := by decide +kernel

/-- Each centre menu is obtained from equality of its three contact lines. -/
public noncomputable def paschMenu (p : CoreAction) (i : Fin 3) : RowMenu :=
  codedMenu (contactCode (tr.rowLine (tr.paschCentral p i)))

public theorem paschMenu_admissible (p : CoreAction) (i : Fin 3) : admissibleRowMenu (tr.paschMenu p i) :=
  coded_admissible _

public theorem paschMenu_card (p : CoreAction) (i : Fin 3) :
    rowDegree (tr.paschMenu p i) = (Finset.univ.image (tr.rowLine (tr.paschCentral p i))).card :=
  (coded_card _).trans (contactCode_card _)

public theorem paschMenu_allowed (p : CoreAction) (i a : Fin 3) :
    rowAllowed (tr.paschMenu p i) a.castSucc ↔
      ∀ b, tr.rowLine (tr.paschCentral p i) b = tr.rowLine (tr.paschCentral p i) a → b = a := by
  rw [paschMenu,coded_allowed]
  unfold soloCode
  simp only [contactCode_spec]

public theorem paschMenu_one_row_distinct (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 2).image (actCore p))
    (i j : Fin 3) (hij : i ≠ j) (hOne : oneRowMenu (tr.paschMenu p i)) :
    tr.paschMenu p i ≠ tr.paschMenu p j := by
  intro he
  obtain ⟨a,b,hab,hI,hJ⟩ := coded_single_equal _ _ hOne he
  have hi := (contactCode_spec (tr.rowLine (tr.paschCentral p i)) a b).mp hI
  have hj := (contactCode_spec (tr.rowLine (tr.paschCentral p j)) a b).mp hJ
  have hxOut (k : Fin 3) : tr.paschCentral p k ∉ tr.outside :=
    Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside k)
      (tr.privatePart_subset_anchorAt k (tr.privatePoint_mem k _))
  have hSpec (k a : Fin 3) := tr.rowLine_spec (hxOut k) a
  have hEq := S.pair_unique (fun h => hab (tr.exteriorPoint_injective h)) (hSpec i a).1 (hSpec j a).1
    (hSpec i a).2.2 (hi.symm ▸ (hSpec i b).2.2) (hSpec j a).2.2 (hj.symm ▸ (hSpec j b).2.2)
  have hPriv := tr.pasch_centre_unique_private p hNorm (hSpec i a).1 (hSpec i a).2.2
    (tr.exteriorPoint_mem a) i (hSpec i a).2.1 j (tr.privatePoint_mem j _) (hEq.symm ▸ (hSpec j a).2.1)
  exact hij ((tr.privatePoint_eq_iff j i ..).mp hPriv).1.symm

/-- A chosen central contact contains only its selected exterior point and
no other private point. -/
public theorem paschMenu_allowed_spec (p : CoreAction)
    (hNorm : tr.privateCore = (denseRepresentative 2).image (actCore p))
    (i a : Fin 3) (ha : rowAllowed (tr.paschMenu p i) a.castSucc) :
    (∀ e ∈ tr.rowLine (tr.paschCentral p i) a, e ∈ tr.outside → e = tr.exteriorPoint a) ∧
    tr.reserveGood (tr.paschCentral p i) a := by
  have hxOut : tr.paschCentral p i ∉ tr.outside :=
    Finset.disjoint_left.mp (tr.anchorAt_disjoint_outside i)
      (tr.privatePart_subset_anchorAt i (tr.privatePoint_mem i _))
  have hSpec := tr.rowLine_spec hxOut a
  constructor
  · intro e heL he
    obtain ⟨b,hb⟩ := tr.exteriorLabel.surjective ⟨e,he⟩
    have hEq : tr.exteriorPoint b = e := congrArg Subtype.val hb
    have hNE : tr.paschCentral p i ≠ e := fun h => hxOut (h.symm ▸ he)
    have hbSpec := tr.rowLine_spec hxOut b
    have hLine := S.pair_unique hNE hbSpec.1 hSpec.1 hbSpec.2.1 (hEq ▸ hbSpec.2.2) hSpec.2.1 heL
    have hba := (tr.paschMenu_allowed p i a).mp ha b hLine
    exact hEq.symm.trans (congrArg tr.exteriorPoint hba)
  · intro j y hy hY
    exact tr.pasch_centre_unique_private p hNorm hSpec.1 hSpec.2.2 (tr.exteriorPoint_mem a) i hSpec.2.1 j hy hY

end EFLF3.Triangle
