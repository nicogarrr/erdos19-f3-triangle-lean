module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic
import EFLF3.ViaBCensus

namespace EFLF3

/-- The coordinates of a private transversal in the three 3-point parts. -/
public abbrev CoreTriple := Fin 3 × Fin 3 × Fin 3

@[expose] public def CoreCompatible (a b : CoreTriple) : Prop :=
  (a.1 ≠ b.1 ∨ a.2.1 ≠ b.2.1) ∧
  (a.1 ≠ b.1 ∨ a.2.2 ≠ b.2.2) ∧
  (a.2.1 ≠ b.2.1 ∨ a.2.2 ≠ b.2.2)

public instance (a b : CoreTriple) : Decidable (CoreCompatible a b) := by
  unfold CoreCompatible
  infer_instance

@[expose] public def ValidPrivateCore (F : Finset CoreTriple) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a ≠ b → CoreCompatible a b

@[expose] public def allCoordinates : List CoreTriple :=
  (List.finRange 3).flatMap fun a => (List.finRange 3).flatMap fun b =>
    (List.finRange 3).map fun c => (a, b, c)

/-- A code for the permutations `x ↦ x + i` and `x ↦ i - x` of `Fin 3`. -/
@[expose] public def perm3 (p : Fin 6) (x : Fin 3) : Fin 3 :=
  let i : Fin 3 := ⟨p.val % 3, by omega⟩
  if p.val < 3 then x + i else i - x

public theorem perm3_injective (p : Fin 6) : Function.Injective (perm3 p) := by
  have h : ∀ p : Fin 6, ∀ a b : Fin 3, perm3 p a = perm3 p b → a = b := by decide +kernel
  exact fun _ _ => h p _ _

@[expose] public def coord (a : CoreTriple) (i : Fin 3) : Fin 3 :=
  if i = 0 then a.1 else if i = 1 then a.2.1 else a.2.2

/-- Relabel the three parts, and then relabel points independently within each part. -/
public abbrev CoreAction := Fin 6 × Fin 6 × Fin 6 × Fin 6

@[expose] public def actCore (p : CoreAction) (a : CoreTriple) : CoreTriple :=
  (perm3 p.2.1 (coord a (perm3 p.1 0)), perm3 p.2.2.1 (coord a (perm3 p.1 1)),
    perm3 p.2.2.2 (coord a (perm3 p.1 2)))

public theorem actCore_injective (p : CoreAction) : Function.Injective (actCore p) := by
  have hcoord (i : Fin 3) : ∃ j, perm3 p.1 j = i := by
    have h : ∀ (p : Fin 6) (i : Fin 3), ∃ j, perm3 p j = i := by decide +kernel
    exact h p.1 i
  intro a b heq
  have hh (i : Fin 3) : coord a i = coord b i := by
    obtain ⟨j, rfl⟩ := hcoord i
    fin_cases j
    · exact perm3_injective _ (congrArg Prod.fst heq)
    · exact perm3_injective _ (congrArg (fun q : CoreTriple => q.2.1) heq)
    · exact perm3_injective _ (congrArg (fun q : CoreTriple => q.2.2) heq)
  exact Prod.ext (hh 0) (Prod.ext (hh 1) (hh 2))

/-- Two private transversals meet exactly when some corresponding coordinate agrees. -/
@[expose] public def coreMeet (a b : CoreTriple) : Prop :=
  a.1 = b.1 ∨ a.2.1 = b.2.1 ∨ a.2.2 = b.2.2

public instance (a b : CoreTriple) : Decidable (coreMeet a b) := by
  unfold coreMeet
  infer_instance

public theorem actCore_preserves_meet (p : CoreAction) (a b : CoreTriple) :
    coreMeet (actCore p a) (actCore p b) ↔ coreMeet a b := by
  have hm (a b : CoreTriple) : coreMeet a b ↔ ∃ i, coord a i = coord b i := by
    constructor
    · rintro (h | h | h)
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
    · rintro ⟨i, hi⟩
      fin_cases i
      exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]
  constructor
  · unfold coreMeet actCore
    rintro (h | h | h)
    · exact (hm a b).mpr ⟨_, perm3_injective _ h⟩
    · exact (hm a b).mpr ⟨_, perm3_injective _ h⟩
    · exact (hm a b).mpr ⟨_, perm3_injective _ h⟩
  · intro h
    obtain ⟨i, hi⟩ := (hm a b).mp h
    have hs : ∀ (p : Fin 6) (i : Fin 3), ∃ j, perm3 p j = i := by decide +kernel
    obtain ⟨j, rfl⟩ := hs p.1 i
    unfold coreMeet actCore
    fin_cases j
    · exact Or.inl (congrArg (perm3 p.2.1) hi)
    · exact Or.inr (Or.inl (congrArg (perm3 p.2.2.1) hi))
    · exact Or.inr (Or.inr (congrArg (perm3 p.2.2.2) hi))

/-- The complete modular square `z = x + y`. -/
@[expose] public def modularCore : Finset CoreTriple :=
  allCoordinates.toFinset.filter fun q => q.2.2 = q.1 + q.2.1

/-- The four seven-core masks, then the 8- and 9-core modular representatives. -/
@[expose] public def denseRepresentative (r : Fin 6) : Finset CoreTriple :=
  let masked (m : Nat) := allCoordinates.toFinset.filter fun q =>
    m.testBit (9*q.1.val + 3*q.2.1.val + q.2.2.val)
  if r = 0 then masked 305418
  else if r = 1 then masked 2656417
  else if r = 2 then masked 2656529
  else if r = 3 then masked 2664705
  else if r = 4 then modularCore.erase (0,0,0)
  else modularCore

open F3ViaB (checkExact checkExact_step checkExact_sound compatible)

/-- An untrusted lookup table of candidate orbit witnesses. Every candidate is
recomputed and checked in `denseCheck`; there is no axiom about the table. -/
private def lookupDense (k : Nat) : Fin 6 × CoreAction :=
  if k < 33952848 then
    if k < 17908234 then
      if k < 5325066 then
        if k < 3227921 then
          if k < 2687572 then
            if k < 2147601 then
              if k < 606804 then
                if k < 398420 then
                  if k < 312460 then
                    (0,0,0,0,0)
                  else
                    if k < 333922 then
                      (0,0,0,0,3)
                    else
                      (0,0,0,3,0)
                else
                  if k < 567457 then
                    (0,0,0,3,3)
                  else
                    if k < 596241 then
                      (0,0,0,3,4)
                    else
                      (0,0,0,0,4)
              else
                if k < 1131274 then
                  if k < 664204 then
                    (0,0,0,0,1)
                  else
                    if k < 1099025 then
                      (0,0,0,3,1)
                    else
                      (0,0,0,3,2)
                else
                  if k < 1188450 then
                    if k < 1184929 then
                      (0,0,0,3,5)
                    else
                      (0,0,0,0,2)
                  else
                    if k < 2140321 then
                      (0,0,0,0,5)
                    else
                      (0,0,0,4,3)
            else
              if k < 2662561 then
                if k < 2631841 then
                  if k < 2179668 then
                    (0,0,0,4,0)
                  else
                    if k < 2237026 then
                      (0,0,0,1,0)
                    else
                      (0,0,0,1,3)
                else
                  if k < 2656417 then
                    if k < 2638420 then
                      (0,2,0,4,1)
                    else
                      (0,2,0,0,3)
                  else
                    if k < 2656529 then
                      (1,0,0,0,0)
                    else
                      (2,0,0,0,0)
              else
                if k < 2664608 then
                  if k < 2664481 then
                    (0,1,0,1,4)
                  else
                    if k < 2664577 then
                      (0,2,1,4,0)
                    else
                      (0,1,1,0,4)
                else
                  if k < 2664705 then
                    if k < 2664609 then
                      (1,0,1,1,1)
                    else
                      (4,0,2,2,5)
                  else
                    if k < 2670865 then
                      (3,0,0,0,0)
                    else
                      (3,0,2,1,3)
          else
            if k < 2761348 then
              if k < 2703952 then
                if k < 2703633 then
                  if k < 2689297 then
                    (0,1,0,3,0)
                  else
                    if k < 2703444 then
                      (3,0,2,3,1)
                    else
                      (1,0,0,4,4)
                else
                  if k < 2703892 then
                    (2,0,0,4,4)
                  else
                    if k < 2703940 then
                      (0,2,1,0,4)
                    else
                      (1,0,1,3,3)
              else
                if k < 2753108 then
                  if k < 2703956 then
                    (0,1,1,4,0)
                  else
                    if k < 2704144 then
                      (4,0,2,5,2)
                    else
                      (3,0,0,4,4)
                else
                  if k < 2761284 then
                    if k < 2760865 then
                      (3,0,4,0,0)
                    else
                      (3,0,4,4,4)
                  else
                    if k < 2761312 then
                      (2,0,1,3,3)
                    else
                      (3,0,5,1,3)
            else
              if k < 3195153 then
                if k < 3163409 then
                  if k < 2761376 then
                    (3,0,5,3,1)
                  else
                    if k < 3154530 then
                      (2,0,1,1,1)
                    else
                      (0,2,0,0,0)
                else
                  if k < 3179793 then
                    if k < 3179681 then
                      (0,2,0,4,5)
                    else
                      (2,0,0,0,3)
                  else
                    if k < 3186849 then
                      (1,0,0,0,3)
                    else
                      (3,0,2,1,0)
              else
                if k < 3196161 then
                  if k < 3195921 then
                    (0,1,0,1,2)
                  else
                    if k < 3196033 then
                      (0,2,1,4,3)
                    else
                      (3,0,0,0,3)
                else
                  if k < 3196177 then
                    if k < 3196176 then
                      (0,1,1,0,2)
                    else
                      (1,0,1,1,5)
                  else
                    if k < 3211874 then
                      (4,0,2,2,1)
                    else
                      (3,0,4,0,3)
        else
          if k < 4506764 then
            if k < 3285664 then
              if k < 3277985 then
                if k < 3228418 then
                  if k < 3228226 then
                    (3,0,4,4,2)
                  else
                    if k < 3228240 then
                      (2,0,1,3,0)
                    else
                      (3,0,5,1,0)
                else
                  if k < 3228432 then
                    (3,0,5,3,5)
                  else
                    if k < 3277410 then
                      (2,0,1,1,5)
                    else
                      (0,1,0,3,3)
              else
                if k < 3285538 then
                  if k < 3285090 then
                    (3,0,2,3,5)
                  else
                    if k < 3285153 then
                      (1,0,0,4,2)
                    else
                      (2,0,0,4,2)
                else
                  if k < 3285600 then
                    if k < 3285570 then
                      (0,2,1,0,2)
                    else
                      (1,0,1,3,0)
                  else
                    if k < 3285602 then
                      (0,1,1,4,3)
                    else
                      (4,0,2,5,4)
            else
              if k < 4490380 then
                if k < 4277002 then
                  if k < 4244620 then
                    (3,0,0,4,2)
                  else
                    if k < 4266082 then
                      (0,0,0,1,4)
                    else
                      (0,0,0,4,1)
                else
                  if k < 4462690 then
                    if k < 4330657 then
                      (0,0,0,4,4)
                    else
                      (0,0,0,1,1)
                  else
                    if k < 4473996 then
                      (0,2,0,4,3)
                    else
                      (0,2,0,0,1)
              else
                if k < 4505866 then
                  if k < 4491530 then
                    (0,1,0,3,4)
                  else
                    if k < 4505740 then
                      (3,0,2,3,3)
                    else
                      (1,0,0,4,0)
                else
                  if k < 4506756 then
                    if k < 4506636 then
                      (2,0,0,4,0)
                    else
                      (0,2,1,0,0)
                  else
                    if k < 4506760 then
                      (1,0,1,3,1)
                    else
                      (0,1,1,4,4)
          else
            if k < 4592736 then
              if k < 4528224 then
                if k < 4524298 then
                  if k < 4506888 then
                    (4,0,2,5,5)
                  else
                    if k < 4524130 then
                      (3,0,0,4,0)
                    else
                      (1,0,0,0,4)
                else
                  if k < 4528162 then
                    if k < 4526178 then
                      (2,0,0,0,4)
                    else
                      (0,1,0,1,0)
                  else
                    if k < 4528194 then
                      (0,2,1,4,4)
                    else
                      (0,1,1,0,0)
              else
                if k < 4538634 then
                  if k < 4528226 then
                    (1,0,1,1,3)
                  else
                    if k < 4528386 then
                      (4,0,2,2,2)
                    else
                      (3,0,0,0,4)
                else
                  if k < 4591714 then
                    if k < 4588684 then
                      (3,0,2,1,1)
                    else
                      (3,0,4,0,4)
                  else
                    if k < 4592708 then
                      (3,0,4,4,0)
                    else
                      (3,0,5,3,3)
            else
              if k < 5293185 then
                if k < 5248161 then
                  if k < 4592772 then
                    (2,0,1,1,3)
                  else
                    if k < 4592800 then
                      (2,0,1,3,1)
                    else
                      (3,0,5,1,1)
                else
                  if k < 5276833 then
                    if k < 5260042 then
                      (0,2,0,0,4)
                    else
                      (0,2,0,4,2)
                  else
                    if k < 5292298 then
                      (3,0,4,0,1)
                    else
                      (3,0,4,4,5)
              else
                if k < 5293320 then
                  if k < 5293192 then
                    (2,0,1,3,4)
                  else
                    if k < 5293313 then
                      (3,0,5,1,4)
                    else
                      (3,0,5,3,2)
                else
                  if k < 5309194 then
                    if k < 5309026 then
                      (2,0,1,1,2)
                    else
                      (2,0,0,0,1)
                  else
                    if k < 5312610 then
                      (1,0,0,0,1)
                    else
                      (3,0,2,1,4)
      else
        if k < 8982612 then
          if k < 8694018 then
            if k < 5379232 then
              if k < 5374562 then
                if k < 5325570 then
                  if k < 5325322 then
                    (0,1,0,1,5)
                  else
                    if k < 5325378 then
                      (0,2,1,4,1)
                    else
                      (3,0,0,0,1)
                else
                  if k < 5325576 then
                    (0,1,1,0,5)
                  else
                    if k < 5325578 then
                      (1,0,1,1,2)
                    else
                      (4,0,2,2,3)
              else
                if k < 5378209 then
                  if k < 5375137 then
                    (3,0,2,3,2)
                  else
                    if k < 5378146 then
                      (0,1,0,3,1)
                    else
                      (2,0,0,4,5)
                else
                  if k < 5379168 then
                    if k < 5379105 then
                      (1,0,0,4,5)
                    else
                      (0,2,1,0,5)
                  else
                    if k < 5379201 then
                      (3,0,0,4,5)
                    else
                      (1,0,1,3,4)
            else
              if k < 8661258 then
                if k < 8460561 then
                  if k < 5379233 then
                    (0,1,1,4,1)
                  else
                    if k < 8431882 then
                      (4,0,2,5,0)
                    else
                      (0,0,0,1,2)
                else
                  if k < 8528524 then
                    if k < 8524884 then
                      (0,0,0,1,5)
                    else
                      (0,0,0,4,5)
                  else
                    if k < 8655956 then
                      (0,0,0,4,2)
                    else
                      (0,2,0,4,0)
              else
                if k < 8691852 then
                  if k < 8684684 then
                    (0,2,0,0,5)
                  else
                    if k < 8685834 then
                      (3,0,2,3,0)
                    else
                      (0,1,0,3,2)
                else
                  if k < 8693770 then
                    if k < 8691978 then
                      (2,0,0,4,3)
                    else
                      (1,0,0,4,3)
                  else
                    if k < 8693896 then
                      (0,2,1,0,3)
                    else
                      (3,0,0,4,3)
          else
            if k < 8787024 then
              if k < 8722690 then
                if k < 8718602 then
                  if k < 8694024 then
                    (1,0,1,3,5)
                  else
                    if k < 8694026 then
                      (0,1,1,4,2)
                    else
                      (4,0,2,5,1)
                else
                  if k < 8722498 then
                    if k < 8720468 then
                      (3,0,4,0,2)
                    else
                      (3,0,4,4,3)
                  else
                    if k < 8722512 then
                      (3,0,5,3,0)
                    else
                      (2,0,1,1,0)
              else
                if k < 8782988 then
                  if k < 8722704 then
                    (2,0,1,3,5)
                  else
                    if k < 8782932 then
                      (3,0,5,1,5)
                    else
                      (1,0,0,0,2)
                else
                  if k < 8786964 then
                    if k < 8786004 then
                      (2,0,0,0,2)
                    else
                      (0,1,0,1,3)
                  else
                    if k < 8787012 then
                      (0,2,1,4,2)
                    else
                      (0,1,1,0,3)
            else
              if k < 8953996 then
                if k < 8790156 then
                  if k < 8787028 then
                    (1,0,1,1,0)
                  else
                    if k < 8787076 then
                      (4,0,2,2,4)
                    else
                      (3,0,0,0,2)
                else
                  if k < 8921740 then
                    if k < 8919313 then
                      (3,0,2,1,5)
                    else
                      (0,2,0,0,2)
                  else
                    if k < 8947985 then
                      (0,2,0,4,4)
                    else
                      (3,0,4,0,5)
              else
                if k < 8956161 then
                  if k < 8956033 then
                    (3,0,4,4,1)
                  else
                    if k < 8956040 then
                      (3,0,5,3,4)
                    else
                      (2,0,1,1,4)
                else
                  if k < 8979028 then
                    if k < 8956168 then
                      (2,0,1,3,2)
                    else
                      (3,0,5,1,2)
                  else
                    if k < 8980753 then
                      (3,0,2,3,4)
                    else
                      (0,1,0,3,5)
        else
          if k < 17373201 then
            if k < 9052804 then
              if k < 8984849 then
                if k < 8984656 then
                  if k < 8982801 then
                    (2,0,0,4,1)
                  else
                    if k < 8984593 then
                      (1,0,0,4,1)
                    else
                      (0,2,1,0,1)
                else
                  if k < 8984833 then
                    (3,0,0,4,1)
                  else
                    if k < 8984848 then
                      (1,0,1,3,2)
                    else
                      (0,1,1,4,5)
              else
                if k < 9048148 then
                  if k < 9044564 then
                    (4,0,2,5,3)
                  else
                    if k < 9044620 then
                      (2,0,0,0,5)
                    else
                      (1,0,0,0,5)
                else
                  if k < 9052684 then
                    if k < 9052300 then
                      (3,0,2,1,2)
                    else
                      (0,1,0,1,1)
                  else
                    if k < 9052740 then
                      (0,2,1,4,5)
                    else
                      (3,0,0,0,5)
            else
              if k < 17307809 then
                if k < 16849169 then
                  if k < 9052808 then
                    (0,1,1,0,1)
                  else
                    if k < 9052812 then
                      (1,0,1,1,4)
                    else
                      (4,0,2,2,0)
                else
                  if k < 16913569 then
                    if k < 16859914 then
                      (0,0,0,2,3)
                    else
                      (0,0,0,5,3)
                  else
                    if k < 16917132 then
                      (0,0,0,2,0)
                    else
                      (0,0,0,5,0)
              else
                if k < 17311905 then
                  if k < 17307921 then
                    (2,0,0,3,0)
                  else
                    if k < 17310348 then
                      (1,0,0,3,0)
                    else
                      (0,1,0,0,0)
                else
                  if k < 17369361 then
                    if k < 17318540 then
                      (3,0,2,0,1)
                    else
                      (3,0,4,3,0)
                  else
                    if k < 17371409 then
                      (0,2,0,2,1)
                    else
                      (0,1,0,5,4)
          else
            if k < 17441292 then
              if k < 17383956 then
                if k < 17373456 then
                  if k < 17373217 then
                    (0,1,1,3,4)
                  else
                    if k < 17373441 then
                      (3,0,0,3,0)
                    else
                      (0,2,1,2,0)
                else
                  if k < 17383697 then
                    if k < 17373457 then
                      (1,0,1,5,1)
                    else
                      (4,0,2,4,5)
                  else
                    if k < 17383948 then
                      (3,0,4,2,4)
                    else
                      (2,0,1,0,3)
              else
                if k < 17433228 then
                  if k < 17384200 then
                    (3,0,5,0,1)
                  else
                    if k < 17384208 then
                      (3,0,5,5,3)
                    else
                      (2,0,1,5,1)
                else
                  if k < 17440908 then
                    if k < 17436833 then
                      (0,2,0,3,3)
                    else
                      (3,0,2,5,3)
                  else
                    if k < 17440929 then
                      (1,0,0,2,4)
                    else
                      (2,0,0,2,4)
            else
              if k < 17834762 then
                if k < 17441420 then
                  if k < 17441412 then
                    (1,0,1,0,3)
                  else
                    if k < 17441416 then
                      (0,2,1,3,4)
                    else
                      (0,1,1,2,0)
                else
                  if k < 17831073 then
                    if k < 17441440 then
                      (4,0,2,1,2)
                    else
                      (3,0,0,2,4)
                  else
                    if k < 17831185 then
                      (1,0,0,3,3)
                    else
                      (2,0,0,3,3)
              else
                if k < 17892106 then
                  if k < 17842954 then
                    (3,0,4,3,3)
                  else
                    if k < 17843473 then
                      (0,1,0,0,3)
                    else
                      (3,0,2,0,5)
                else
                  if k < 17907978 then
                    if k < 17895697 then
                      (0,2,0,3,0)
                    else
                      (3,0,2,5,0)
                  else
                    if k < 17907985 then
                      (1,0,0,2,2)
                    else
                      (2,0,0,2,2)
    else
      if k < 25176330 then
        if k < 22037250 then
          if k < 21043458 then
            if k < 17965578 then
              if k < 17961121 then
                if k < 17908490 then
                  if k < 17908482 then
                    (1,0,1,0,0)
                  else
                    if k < 17908488 then
                      (0,2,1,3,2)
                    else
                      (0,1,1,2,3)
                else
                  if k < 17908496 then
                    (4,0,2,1,4)
                  else
                    if k < 17958049 then
                      (3,0,0,2,2)
                    else
                      (0,2,0,2,5)
              else
                if k < 17962113 then
                  if k < 17962001 then
                    (0,1,0,5,2)
                  else
                    if k < 17962017 then
                      (3,0,0,3,3)
                    else
                      (0,1,1,3,2)
                else
                  if k < 17962145 then
                    if k < 17962144 then
                      (0,2,1,2,3)
                    else
                      (1,0,1,5,5)
                  else
                    if k < 17965217 then
                      (4,0,2,4,1)
                    else
                      (3,0,4,2,2)
            else
              if k < 20988682 then
                if k < 17965728 then
                  if k < 17965602 then
                    (2,0,1,0,0)
                  else
                    if k < 17965704 then
                      (3,0,5,0,5)
                    else
                      (3,0,5,5,0)
                else
                  if k < 20977825 then
                    if k < 20976801 then
                      (2,0,1,5,5)
                    else
                      (0,1,0,4,0)
                  else
                    if k < 20988556 then
                      (3,0,4,1,0)
                    else
                      (2,0,0,1,0)
              else
                if k < 21039370 then
                  if k < 20989068 then
                    (1,0,0,1,0)
                  else
                    if k < 21037834 then
                      (3,0,2,4,1)
                    else
                      (0,1,0,2,4)
                else
                  if k < 21043234 then
                    if k < 21043233 then
                      (3,0,4,5,4)
                    else
                      (2,0,1,4,3)
                  else
                    if k < 21043457 then
                      (3,0,5,4,1)
                    else
                      (3,0,5,2,3)
          else
            if k < 21107844 then
              if k < 21054218 then
                if k < 21053964 then
                  if k < 21053706 then
                    (2,0,1,2,1)
                  else
                    if k < 21053962 then
                      (0,2,0,5,1)
                    else
                      (0,1,1,1,4)
                else
                  if k < 21054210 then
                    (3,0,0,1,0)
                  else
                    if k < 21054216 then
                      (1,0,1,2,1)
                    else
                      (0,2,1,5,0)
              else
                if k < 21103777 then
                  if k < 21103244 then
                    (4,0,2,0,5)
                  else
                    if k < 21103756 then
                      (3,0,2,2,3)
                    else
                      (2,0,0,5,4)
                else
                  if k < 21107745 then
                    if k < 21106849 then
                      (1,0,0,5,4)
                    else
                      (0,2,0,1,3)
                  else
                    if k < 21107841 then
                      (1,0,1,4,3)
                    else
                      (0,1,1,5,0)
            else
              if k < 22025345 then
                if k < 22020874 then
                  if k < 21107872 then
                    (3,0,0,5,4)
                  else
                    if k < 21107873 then
                      (0,2,1,1,4)
                    else
                      (4,0,2,3,2)
                else
                  if k < 22024353 then
                    if k < 22021281 then
                      (0,0,2,3,3)
                    else
                      (0,0,2,0,1)
                  else
                    if k < 22025249 then
                      (0,0,2,1,0)
                    else
                      (0,2,2,0,3)
              else
                if k < 22025473 then
                  if k < 22025376 then
                    (0,1,2,3,0)
                  else
                    if k < 22025377 then
                      (1,0,2,4,4)
                    else
                      (4,0,1,5,2)
                else
                  if k < 22037002 then
                    if k < 22036746 then
                      (3,0,3,0,0)
                    else
                      (0,0,2,4,5)
                  else
                    if k < 22037128 then
                      (0,2,2,4,0)
                    else
                      (3,0,3,4,3)
        else
          if k < 22102792 then
            if k < 22089761 then
              if k < 22037768 then
                if k < 22037633 then
                  if k < 22037256 then
                    (1,0,2,0,2)
                  else
                    if k < 22037258 then
                      (0,1,2,1,3)
                    else
                      (4,0,1,2,4)
                else
                  if k < 22037640 then
                    (3,0,1,3,4)
                  else
                    if k < 22037761 then
                      (2,0,2,4,1)
                    else
                      (2,0,2,0,5)
              else
                if k < 22086178 then
                  if k < 22085898 then
                    (3,0,1,1,2)
                  else
                    if k < 22086154 then
                      (0,0,2,5,4)
                    else
                      (0,1,2,0,4)
                else
                  if k < 22086408 then
                    if k < 22086402 then
                      (3,0,3,3,4)
                    else
                      (0,2,2,3,1)
                  else
                    if k < 22086410 then
                      (1,0,2,2,0)
                    else
                      (4,0,1,1,5)
            else
              if k < 22102280 then
                if k < 22089986 then
                  if k < 22089762 then
                    (3,0,1,4,3)
                  else
                    if k < 22089985 then
                      (2,0,2,1,4)
                    else
                      (2,0,2,5,0)
                else
                  if k < 22102273 then
                    if k < 22102026 then
                      (3,0,1,2,1)
                    else
                      (1,0,2,1,1)
                  else
                    if k < 22102274 then
                      (3,0,3,5,5)
                    else
                      (0,1,2,2,5)
              else
                if k < 22102536 then
                  if k < 22102282 then
                    (0,2,2,5,2)
                  else
                    if k < 22102530 then
                      (4,0,1,0,3)
                    else
                      (0,0,1,3,4)
                else
                  if k < 22102784 then
                    if k < 22102538 then
                      (0,0,1,4,3)
                    else
                      (4,0,0,2,5)
                  else
                    if k < 22102786 then
                      (0,0,1,5,5)
                    else
                      (4,0,0,1,3)
          else
            if k < 22155393 then
              if k < 22152225 then
                if k < 22151690 then
                  if k < 22102794 then
                    (4,0,0,0,4)
                  else
                    if k < 22151329 then
                      (5,0,0,0,4)
                    else
                      (0,0,2,2,2)
                else
                  if k < 22151816 then
                    if k < 22151714 then
                      (3,0,1,0,0)
                    else
                      (2,0,2,3,2)
                  else
                    if k < 22151840 then
                      (2,0,2,2,3)
                    else
                      (3,0,1,5,5)
              else
                if k < 22152352 then
                  if k < 22152321 then
                    (1,0,2,3,5)
                  else
                    if k < 22152328 then
                      (0,2,2,2,4)
                    else
                      (3,0,3,2,1)
                else
                  if k < 22155297 then
                    if k < 22152353 then
                      (0,1,2,5,1)
                    else
                      (4,0,1,4,0)
                  else
                    if k < 22155298 then
                      (0,1,2,4,2)
                    else
                      (3,0,3,1,2)
            else
              if k < 22156417 then
                if k < 22156289 then
                  if k < 22155424 then
                    (1,0,2,5,3)
                  else
                    if k < 22155425 then
                      (0,2,2,1,5)
                    else
                      (4,0,1,3,1)
                else
                  if k < 22156321 then
                    if k < 22156320 then
                      (0,0,1,0,0)
                    else
                      (0,0,1,1,2)
                  else
                    if k < 22156416 then
                      (4,0,0,5,1)
                    else
                      (0,0,1,2,1)
              else
                if k < 25171217 then
                  if k < 22156448 then
                    (4,0,0,4,2)
                  else
                    if k < 22156449 then
                      (4,0,0,3,0)
                    else
                      (5,0,0,3,0)
                else
                  if k < 25174668 then
                    if k < 25172241 then
                      (3,0,4,1,3)
                    else
                      (0,1,0,4,3)
                  else
                    if k < 25174794 then
                      (1,0,0,1,3)
                    else
                      (2,0,0,1,3)
      else
        if k < 25761793 then
          if k < 25696513 then
            if k < 25302036 then
              if k < 25237761 then
                if k < 25233681 then
                  if k < 25232138 then
                    (3,0,2,4,5)
                  else
                    if k < 25233674 then
                      (3,0,2,2,0)
                    else
                      (2,0,0,5,2)
                else
                  if k < 25235729 then
                    (1,0,0,5,2)
                  else
                    if k < 25237521 then
                      (0,2,0,1,0)
                    else
                      (1,0,1,4,0)
              else
                if k < 25237777 then
                  if k < 25237762 then
                    (0,1,1,5,3)
                  else
                    if k < 25237776 then
                      (3,0,0,5,2)
                    else
                      (0,2,1,1,2)
                else
                  if k < 25298060 then
                    if k < 25297548 then
                      (4,0,2,3,4)
                    else
                      (0,1,0,2,2)
                  else
                    if k < 25302033 then
                      (3,0,4,5,2)
                    else
                      (2,0,1,4,0)
            else
              if k < 25305736 then
                if k < 25305228 then
                  if k < 25302145 then
                    (3,0,5,4,5)
                  else
                    if k < 25302148 then
                      (3,0,5,2,0)
                    else
                      (2,0,1,2,5)
                else
                  if k < 25305612 then
                    if k < 25305610 then
                      (0,2,0,5,5)
                    else
                      (3,0,0,1,3)
                  else
                    if k < 25305732 then
                      (0,1,1,1,2)
                    else
                      (1,0,1,2,5)
              else
                if k < 25692433 then
                  if k < 25305740 then
                    (0,2,1,5,3)
                  else
                    if k < 25690764 then
                      (4,0,2,0,1)
                    else
                      (0,0,2,3,0)
                else
                  if k < 25696273 then
                    if k < 25694481 then
                      (0,0,2,0,5)
                    else
                      (0,0,2,1,3)
                  else
                    if k < 25696385 then
                      (0,2,2,0,0)
                    else
                      (3,0,3,0,3)
          else
            if k < 25756172 then
              if k < 25698956 then
                if k < 25698444 then
                  if k < 25696528 then
                    (0,1,2,3,3)
                  else
                    if k < 25696529 then
                      (1,0,2,4,2)
                    else
                      (4,0,1,5,4)
                else
                  if k < 25698948 then
                    if k < 25698828 then
                      (0,0,2,4,1)
                    else
                      (0,2,2,4,3)
                  else
                    if k < 25698952 then
                      (1,0,2,0,4)
                    else
                      (0,1,2,1,0)
              else
                if k < 25700488 then
                  if k < 25699080 then
                    (4,0,1,2,2)
                  else
                    if k < 25700481 then
                      (3,0,3,4,0)
                    else
                      (2,0,2,0,1)
                else
                  if k < 25700616 then
                    if k < 25700609 then
                      (3,0,1,1,4)
                    else
                      (3,0,1,3,2)
                  else
                    if k < 25755921 then
                      (2,0,2,4,5)
                    else
                      (0,0,2,2,4)
            else
              if k < 25757968 then
                if k < 25756432 then
                  if k < 25756180 then
                    (3,0,1,0,3)
                  else
                    if k < 25756424 then
                      (2,0,2,3,4)
                    else
                      (2,0,2,2,0)
                else
                  if k < 25757953 then
                    if k < 25757713 then
                      (3,0,1,5,1)
                    else
                      (1,0,2,3,1)
                  else
                    if k < 25757960 then
                      (0,2,2,2,2)
                    else
                      (3,0,3,2,5)
              else
                if k < 25759764 then
                  if k < 25757969 then
                    (0,1,2,5,5)
                  else
                    if k < 25759761 then
                      (4,0,1,4,3)
                    else
                      (0,1,2,4,4)
                else
                  if k < 25760016 then
                    if k < 25760001 then
                      (3,0,3,1,4)
                    else
                      (1,0,2,5,0)
                  else
                    if k < 25760017 then
                      (0,2,2,1,1)
                    else
                      (4,0,1,3,5)
        else
          if k < 25830024 then
            if k < 25825297 then
              if k < 25762065 then
                if k < 25762048 then
                  if k < 25761808 then
                    (0,0,1,0,3)
                  else
                    if k < 25761809 then
                      (0,0,1,1,4)
                    else
                      (4,0,0,5,5)
                else
                  if k < 25762049 then
                    (0,0,1,2,5)
                  else
                    if k < 25762064 then
                      (4,0,0,4,4)
                    else
                      (4,0,0,3,3)
              else
                if k < 25821716 then
                  if k < 25821324 then
                    (5,0,0,3,3)
                  else
                    if k < 25821708 then
                      (0,0,2,5,2)
                    else
                      (0,1,2,0,2)
                else
                  if k < 25821832 then
                    if k < 25821828 then
                      (3,0,3,3,2)
                    else
                      (0,2,2,3,5)
                  else
                    if k < 25821836 then
                      (1,0,2,2,3)
                    else
                      (4,0,1,1,1)
            else
              if k < 25829512 then
                if k < 25825412 then
                  if k < 25825300 then
                    (3,0,1,4,0)
                  else
                    if k < 25825409 then
                      (2,0,2,1,2)
                    else
                      (2,0,2,5,3)
                else
                  if k < 25829505 then
                    if k < 25829388 then
                      (3,0,1,2,5)
                    else
                      (1,0,2,1,5)
                  else
                    if k < 25829508 then
                      (3,0,3,5,1)
                    else
                      (0,1,2,2,1)
              else
                if k < 25829896 then
                  if k < 25829516 then
                    (0,2,2,5,4)
                  else
                    if k < 25829892 then
                      (4,0,1,0,0)
                    else
                      (0,0,1,3,2)
                else
                  if k < 25830016 then
                    if k < 25829900 then
                      (0,0,1,4,0)
                    else
                      (4,0,0,2,1)
                  else
                    if k < 25830020 then
                      (0,0,1,5,1)
                    else
                      (4,0,0,1,0)
          else
            if k < 33859618 then
              if k < 33822818 then
                if k < 33604881 then
                  if k < 25830028 then
                    (4,0,0,0,2)
                  else
                    if k < 33597706 then
                      (5,0,0,0,2)
                    else
                      (0,0,0,2,1)
                else
                  if k < 33694306 then
                    if k < 33690708 then
                      (0,0,0,5,1)
                    else
                      (0,0,0,5,4)
                  else
                    if k < 33821780 then
                      (0,0,0,2,4)
                    else
                      (0,1,0,0,4)
              else
                if k < 33834068 then
                  if k < 33826914 then
                    (3,0,2,0,3)
                  else
                    if k < 33827082 then
                      (2,0,0,3,4)
                    else
                      (1,0,0,3,4)
                else
                  if k < 33857802 then
                    if k < 33851658 then
                      (3,0,4,3,4)
                    else
                      (0,2,0,2,3)
                  else
                    if k < 33859594 then
                      (0,1,0,5,0)
                    else
                      (0,1,1,3,0)
            else
              if k < 33867016 then
                if k < 33859850 then
                  if k < 33859842 then
                    (3,0,0,3,4)
                  else
                    if k < 33859848 then
                      (0,2,1,2,4)
                    else
                      (1,0,1,5,3)
                else
                  if k < 33866764 then
                    if k < 33865994 then
                      (4,0,2,4,2)
                    else
                      (3,0,4,2,0)
                  else
                    if k < 33866772 then
                      (3,0,5,0,3)
                    else
                      (2,0,1,0,1)
              else
                if k < 33951828 then
                  if k < 33867024 then
                    (2,0,1,5,3)
                  else
                    if k < 33948756 then
                      (3,0,5,5,1)
                    else
                      (0,2,0,3,1)
                else
                  if k < 33952788 then
                    if k < 33951842 then
                      (1,0,0,2,0)
                    else
                      (2,0,0,2,0)
                  else
                    if k < 33952836 then
                      (1,0,1,0,1)
                    else
                      (0,2,1,3,0)
  else
    if k < 67414152 then
      if k < 36839520 then
        if k < 35791456 then
          if k < 34742850 then
            if k < 34653201 then
              if k < 34611978 then
                if k < 33955938 then
                  if k < 33952852 then
                    (0,1,1,2,4)
                  else
                    if k < 33952864 then
                      (4,0,2,1,5)
                    else
                      (3,0,0,2,0)
                else
                  if k < 34608401 then
                    (3,0,2,5,1)
                  else
                    if k < 34611810 then
                      (3,0,4,3,1)
                    else
                      (1,0,0,3,1)
              else
                if k < 34637073 then
                  if k < 34620170 then
                    (2,0,0,3,1)
                  else
                    if k < 34620689 then
                      (3,0,2,0,2)
                    else
                      (0,1,0,0,1)
                else
                  if k < 34652426 then
                    if k < 34644234 then
                      (0,2,0,3,4)
                    else
                      (3,0,2,5,4)
                  else
                    if k < 34652433 then
                      (2,0,0,2,5)
                    else
                      (1,0,0,2,5)
            else
              if k < 34739217 then
                if k < 34653456 then
                  if k < 34653441 then
                    (1,0,1,0,4)
                  else
                    if k < 34653448 then
                      (0,2,1,3,5)
                    else
                      (3,0,0,2,5)
                else
                  if k < 34734690 then
                    if k < 34653457 then
                      (0,1,1,2,1)
                    else
                      (4,0,2,1,0)
                  else
                    if k < 34738274 then
                      (0,2,0,2,2)
                    else
                      (3,0,4,2,5)
              else
                if k < 34739296 then
                  if k < 34739233 then
                    (2,0,1,0,4)
                  else
                    if k < 34739280 then
                      (3,0,5,0,2)
                    else
                      (3,0,5,5,4)
                else
                  if k < 34742794 then
                    if k < 34742370 then
                      (2,0,1,5,2)
                    else
                      (0,1,0,5,5)
                  else
                    if k < 34742818 then
                      (3,0,0,3,1)
                    else
                      (0,1,1,3,5)
          else
            if k < 35694850 then
              if k < 35669076 then
                if k < 35660386 then
                  if k < 34742880 then
                    (0,2,1,2,1)
                  else
                    if k < 34742882 then
                      (1,0,1,5,2)
                    else
                      (4,0,2,4,3)
                else
                  if k < 35661922 then
                    (0,1,0,4,4)
                  else
                    if k < 35668564 then
                      (3,0,4,1,4)
                    else
                      (3,0,2,4,3)
              else
                if k < 35686673 then
                  if k < 35669265 then
                    (2,0,0,1,4)
                  else
                    if k < 35685649 then
                      (1,0,0,1,4)
                    else
                      (0,1,0,2,0)
                else
                  if k < 35694626 then
                    if k < 35694625 then
                      (3,0,4,5,0)
                    else
                      (3,0,5,4,3)
                  else
                    if k < 35694849 then
                      (2,0,1,4,1)
                    else
                      (2,0,1,2,3)
            else
              if k < 35783252 then
                if k < 35701780 then
                  if k < 35701009 then
                    (3,0,5,2,1)
                  else
                    if k < 35701777 then
                      (0,2,0,5,3)
                    else
                      (0,1,1,1,0)
                else
                  if k < 35702032 then
                    if k < 35702017 then
                      (3,0,0,1,4)
                    else
                      (1,0,1,2,3)
                  else
                    if k < 35702033 then
                      (0,2,1,5,4)
                    else
                      (4,0,2,0,2)
              else
                if k < 35790946 then
                  if k < 35783266 then
                    (2,0,0,5,0)
                  else
                    if k < 35783764 then
                      (1,0,0,5,0)
                    else
                      (3,0,2,2,1)
                else
                  if k < 35791426 then
                    if k < 35791394 then
                      (0,2,0,1,1)
                    else
                      (1,0,1,4,1)
                  else
                    if k < 35791428 then
                      (0,1,1,5,4)
                    else
                      (3,0,0,5,0)
        else
          if k < 36741154 then
            if k < 36717314 then
              if k < 36708930 then
                if k < 36701457 then
                  if k < 35791458 then
                    (0,2,1,1,0)
                  else
                    if k < 36700770 then
                      (4,0,2,3,5)
                    else
                      (0,0,2,0,3)
                else
                  if k < 36708450 then
                    (0,0,2,3,1)
                  else
                    if k < 36708898 then
                      (0,0,2,1,4)
                    else
                      (0,2,2,0,1)
              else
                if k < 36709122 then
                  if k < 36708960 then
                    (0,1,2,3,4)
                  else
                    if k < 36708962 then
                      (1,0,2,4,0)
                    else
                      (4,0,1,5,5)
                else
                  if k < 36717122 then
                    if k < 36716817 then
                      (3,0,3,0,4)
                    else
                      (0,0,2,4,2)
                  else
                    if k < 36717136 then
                      (3,0,1,3,0)
                    else
                      (2,0,2,4,3)
            else
              if k < 36733201 then
                if k < 36717648 then
                  if k < 36717328 then
                    (2,0,2,0,2)
                  else
                    if k < 36717585 then
                      (3,0,1,1,5)
                    else
                      (0,2,2,4,4)
                else
                  if k < 36717840 then
                    if k < 36717825 then
                      (3,0,3,4,1)
                    else
                      (1,0,2,0,5)
                  else
                    if k < 36717841 then
                      (0,1,2,1,1)
                    else
                      (4,0,1,2,0)
              else
                if k < 36734209 then
                  if k < 36733969 then
                    (0,0,2,5,0)
                  else
                    if k < 36733985 then
                      (0,1,2,0,0)
                    else
                      (3,0,3,3,0)
                else
                  if k < 36734225 then
                    if k < 36734224 then
                      (0,2,2,3,3)
                    else
                      (1,0,2,2,4)
                  else
                    if k < 36741153 then
                      (4,0,1,1,2)
                    else
                      (2,0,2,1,0)
          else
            if k < 36750609 then
              if k < 36749585 then
                if k < 36749329 then
                  if k < 36741377 then
                    (3,0,1,4,1)
                  else
                    if k < 36741378 then
                      (3,0,1,2,3)
                    else
                      (2,0,2,5,4)
                else
                  if k < 36749570 then
                    if k < 36749569 then
                      (1,0,2,1,3)
                    else
                      (0,1,2,2,2)
                  else
                    if k < 36749584 then
                      (3,0,3,5,2)
                    else
                      (0,2,2,5,5)
              else
                if k < 36750353 then
                  if k < 36750337 then
                    (4,0,1,0,1)
                  else
                    if k < 36750352 then
                      (0,0,1,3,0)
                    else
                      (0,0,1,4,1)
                else
                  if k < 36750593 then
                    if k < 36750592 then
                      (4,0,0,2,2)
                    else
                      (0,0,1,5,2)
                  else
                    if k < 36750608 then
                      (4,0,0,1,1)
                    else
                      (4,0,0,0,0)
            else
              if k < 36832273 then
                if k < 36831810 then
                  if k < 36831330 then
                    (5,0,0,0,0)
                  else
                    if k < 36831778 then
                      (0,0,2,2,5)
                    else
                      (1,0,2,3,2)
                else
                  if k < 36831840 then
                    if k < 36831824 then
                      (0,2,2,2,0)
                    else
                      (3,0,3,2,3)
                  else
                    if k < 36831842 then
                      (0,1,2,5,3)
                    else
                      (4,0,1,4,4)
              else
                if k < 36832352 then
                  if k < 36832289 then
                    (3,0,1,0,4)
                  else
                    if k < 36832336 then
                      (2,0,2,3,5)
                    else
                      (2,0,2,2,1)
                else
                  if k < 36839458 then
                    if k < 36839457 then
                      (3,0,1,5,2)
                    else
                      (3,0,3,1,5)
                  else
                    if k < 36839490 then
                      (0,1,2,4,5)
                    else
                      (1,0,2,5,1)
      else
        if k < 42238996 then
          if k < 42079252 then
            if k < 41953546 then
              if k < 36840002 then
                if k < 36839968 then
                  if k < 36839522 then
                    (0,2,2,1,2)
                  else
                    if k < 36839938 then
                      (4,0,1,3,3)
                    else
                      (0,0,1,0,4)
                else
                  if k < 36839970 then
                    (0,0,1,1,5)
                  else
                    if k < 36840000 then
                      (4,0,0,5,3)
                    else
                      (0,0,1,2,3)
              else
                if k < 41948244 then
                  if k < 36840032 then
                    (4,0,0,4,5)
                  else
                    if k < 36840034 then
                      (4,0,0,3,4)
                    else
                      (5,0,0,3,4)
                else
                  if k < 41949457 then
                    if k < 41948433 then
                      (1,0,0,1,1)
                    else
                      (2,0,0,1,1)
                  else
                    if k < 41952010 then
                      (3,0,2,4,2)
                    else
                      (3,0,4,1,1)
            else
              if k < 41986306 then
                if k < 41978129 then
                  if k < 41977105 then
                    (0,1,0,4,1)
                  else
                    if k < 41978122 then
                      (3,0,2,2,4)
                    else
                      (1,0,0,5,5)
                else
                  if k < 41986058 then
                    if k < 41984266 then
                      (2,0,0,5,5)
                    else
                      (0,2,0,1,4)
                  else
                    if k < 41986305 then
                      (1,0,1,4,4)
                    else
                      (3,0,0,5,5)
              else
                if k < 42074708 then
                  if k < 41986312 then
                    (0,1,1,5,1)
                  else
                    if k < 41986314 then
                      (0,2,1,1,5)
                    else
                      (4,0,2,3,0)
                else
                  if k < 42078292 then
                    if k < 42075220 then
                      (3,0,4,5,5)
                    else
                      (0,1,0,2,5)
                  else
                    if k < 42079249 then
                      (0,2,0,5,2)
                    else
                      (3,0,0,1,1)
          else
            if k < 42210388 then
              if k < 42082884 then
                if k < 42079316 then
                  if k < 42079300 then
                    (0,1,1,1,5)
                  else
                    if k < 42079312 then
                      (1,0,1,2,2)
                    else
                      (0,2,1,5,1)
                else
                  if k < 42082828 then
                    if k < 42082826 then
                      (4,0,2,0,3)
                    else
                      (2,0,1,4,4)
                  else
                    if k < 42082882 then
                      (3,0,5,4,2)
                    else
                      (3,0,5,2,4)
              else
                if k < 42209364 then
                  if k < 42206292 then
                    (2,0,1,2,2)
                  else
                    if k < 42207498 then
                      (0,0,2,3,4)
                    else
                      (0,0,2,0,2)
                else
                  if k < 42210372 then
                    if k < 42210324 then
                      (0,0,2,4,3)
                    else
                      (0,2,2,4,1)
                  else
                    if k < 42210384 then
                      (1,0,2,0,0)
                    else
                      (0,1,2,1,4)
            else
              if k < 42215434 then
                if k < 42211408 then
                  if k < 42210576 then
                    (4,0,1,2,5)
                  else
                    if k < 42211394 then
                      (3,0,3,4,4)
                    else
                      (2,0,2,0,3)
                else
                  if k < 42211600 then
                    if k < 42211586 then
                      (3,0,1,1,0)
                    else
                      (3,0,1,3,5)
                  else
                    if k < 42213642 then
                      (2,0,2,4,2)
                    else
                      (0,0,2,1,1)
              else
                if k < 42215688 then
                  if k < 42215490 then
                    (0,2,2,0,4)
                  else
                    if k < 42215682 then
                      (3,0,3,0,1)
                    else
                      (0,1,2,3,1)
                else
                  if k < 42238218 then
                    if k < 42215690 then
                      (1,0,2,4,5)
                    else
                      (4,0,1,5,0)
                  else
                    if k < 42238988 then
                      (0,0,2,2,0)
                    else
                      (2,0,2,3,0)
        else
          if k < 42340418 then
            if k < 42248194 then
              if k < 42240266 then
                if k < 42240010 then
                  if k < 42239240 then
                    (3,0,1,0,1)
                  else
                    if k < 42239248 then
                      (3,0,1,5,3)
                    else
                      (2,0,2,2,4)
                else
                  if k < 42240258 then
                    (1,0,2,3,3)
                  else
                    if k < 42240264 then
                      (0,2,2,2,5)
                    else
                      (0,1,2,5,2)
              else
                if k < 42246156 then
                  if k < 42240272 then
                    (4,0,1,4,1)
                  else
                    if k < 42246154 then
                      (3,0,3,2,2)
                    else
                      (0,1,2,4,0)
                else
                  if k < 42246408 then
                    if k < 42246402 then
                      (3,0,3,1,0)
                    else
                      (1,0,2,5,4)
                  else
                    if k < 42246410 then
                      (0,2,2,1,3)
                    else
                      (4,0,1,3,2)
            else
              if k < 42336340 then
                if k < 42248448 then
                  if k < 42248200 then
                    (0,0,1,0,1)
                  else
                    if k < 42248202 then
                      (0,0,1,1,0)
                    else
                      (4,0,0,5,2)
                else
                  if k < 42248456 then
                    if k < 42248450 then
                      (0,0,1,2,2)
                    else
                      (4,0,0,4,0)
                  else
                    if k < 42248458 then
                      (4,0,0,3,1)
                    else
                      (5,0,0,3,1)
              else
                if k < 42337348 then
                  if k < 42337292 then
                    (0,0,2,5,5)
                  else
                    if k < 42337300 then
                      (3,0,3,3,5)
                    else
                      (0,1,2,0,5)
                else
                  if k < 42337364 then
                    if k < 42337360 then
                      (0,2,2,3,2)
                    else
                      (1,0,2,2,1)
                  else
                    if k < 42340372 then
                      (4,0,1,1,3)
                    else
                      (1,0,2,1,2)
          else
            if k < 42344516 then
              if k < 42341440 then
                if k < 42340436 then
                  if k < 42340420 then
                    (3,0,3,5,3)
                  else
                    if k < 42340432 then
                      (0,1,2,2,3)
                    else
                      (0,2,2,5,0)
                else
                  if k < 42341392 then
                    if k < 42341380 then
                      (4,0,1,0,4)
                    else
                      (0,0,1,3,5)
                  else
                    if k < 42341396 then
                      (0,0,1,4,4)
                    else
                      (4,0,0,2,3)
              else
                if k < 42341460 then
                  if k < 42341444 then
                    (0,0,1,5,3)
                  else
                    if k < 42341456 then
                      (4,0,0,1,4)
                    else
                      (4,0,0,0,5)
                else
                  if k < 42344460 then
                    if k < 42344458 then
                      (5,0,0,0,5)
                    else
                      (3,0,1,4,4)
                  else
                    if k < 42344514 then
                      (2,0,2,1,5)
                    else
                      (2,0,2,5,1)
            else
              if k < 67381346 then
                if k < 67180642 then
                  if k < 67152033 then
                    (3,0,1,2,2)
                  else
                    if k < 67159180 then
                      (0,0,0,5,5)
                    else
                      (0,0,0,2,5)
                else
                  if k < 67376212 then
                    if k < 67191380 then
                      (0,0,0,5,2)
                    else
                      (0,0,0,2,2)
                  else
                    if k < 67377250 then
                      (3,0,2,0,0)
                    else
                      (0,1,0,0,2)
              else
                if k < 67404940 then
                  if k < 67388500 then
                    (3,0,4,3,2)
                  else
                    if k < 67388556 then
                      (2,0,0,3,2)
                    else
                      (1,0,0,3,2)
                else
                  if k < 67414026 then
                    if k < 67412108 then
                      (0,2,0,2,0)
                    else
                      (3,0,4,2,3)
                  else
                    if k < 67414050 then
                      (3,0,5,0,0)
                    else
                      (2,0,1,0,5)
    else
      if k < 69795924 then
        if k < 69249184 then
          if k < 67676296 then
            if k < 67442768 then
              if k < 67421320 then
                if k < 67421196 then
                  if k < 67414176 then
                    (2,0,1,5,0)
                  else
                    if k < 67420300 then
                      (3,0,5,5,5)
                    else
                      (0,1,0,5,3)
                else
                  if k < 67421204 then
                    (0,1,1,3,3)
                  else
                    if k < 67421316 then
                      (3,0,0,3,2)
                    else
                      (0,2,1,2,2)
              else
                if k < 67440724 then
                  if k < 67421324 then
                    (1,0,1,5,0)
                  else
                    if k < 67438690 then
                      (4,0,2,4,4)
                    else
                      (0,2,0,3,5)
                else
                  if k < 67442722 then
                    if k < 67440738 then
                      (2,0,0,2,3)
                    else
                      (1,0,0,2,3)
                  else
                    if k < 67442754 then
                      (1,0,1,0,5)
                    else
                      (0,2,1,3,3)
            else
              if k < 67650132 then
                if k < 67453012 then
                  if k < 67442784 then
                    (3,0,0,2,3)
                  else
                    if k < 67442786 then
                      (0,1,1,2,2)
                    else
                      (4,0,2,1,1)
                else
                  if k < 67641996 then
                    if k < 67639457 then
                      (3,0,2,5,5)
                    else
                      (3,0,4,3,5)
                  else
                    if k < 67643553 then
                      (3,0,2,0,4)
                    else
                      (0,1,0,0,5)
              else
                if k < 67674252 then
                  if k < 67650188 then
                    (1,0,0,3,5)
                  else
                    if k < 67668129 then
                      (2,0,0,3,5)
                    else
                      (0,2,0,3,2)
                else
                  if k < 67676193 then
                    if k < 67674273 then
                      (2,0,0,2,1)
                    else
                      (1,0,0,2,1)
                  else
                    if k < 67676289 then
                      (1,0,1,0,2)
                    else
                      (0,2,1,3,1)
          else
            if k < 67715652 then
              if k < 67704849 then
                if k < 67682444 then
                  if k < 67676320 then
                    (3,0,0,2,1)
                  else
                    if k < 67676321 then
                      (0,1,1,2,5)
                    else
                      (4,0,2,1,3)
                else
                  if k < 67699284 then
                    (3,0,2,5,2)
                  else
                    if k < 67702868 then
                      (0,2,0,2,4)
                    else
                      (3,0,4,2,1)
              else
                if k < 67704928 then
                  if k < 67704865 then
                    (3,0,5,0,4)
                  else
                    if k < 67704912 then
                      (2,0,1,0,2)
                    else
                      (2,0,1,5,4)
                else
                  if k < 67715596 then
                    if k < 67715156 then
                      (3,0,5,5,2)
                    else
                      (0,1,0,5,1)
                  else
                    if k < 67715604 then
                      (3,0,0,3,5)
                    else
                      (0,1,1,3,1)
            else
              if k < 69223508 then
                if k < 69214818 then
                  if k < 67715664 then
                    (0,2,1,2,5)
                  else
                    if k < 67715668 then
                      (1,0,1,5,4)
                    else
                      (4,0,2,4,0)
                else
                  if k < 69216417 then
                    if k < 69216354 then
                      (3,0,2,4,0)
                    else
                      (2,0,0,1,2)
                  else
                    if k < 69222996 then
                      (1,0,0,1,2)
                    else
                      (0,1,0,4,2)
              else
                if k < 69247137 then
                  if k < 69239969 then
                    (3,0,4,1,2)
                  else
                    if k < 69240993 then
                      (3,0,4,5,3)
                    else
                      (0,1,0,2,3)
                else
                  if k < 69249058 then
                    if k < 69249057 then
                      (0,2,0,5,0)
                    else
                      (0,1,1,1,3)
                  else
                    if k < 69249153 then
                      (3,0,0,1,2)
                    else
                      (1,0,1,2,0)
        else
          if k < 69746772 then
            if k < 69288528 then
              if k < 69272148 then
                if k < 69256212 then
                  if k < 69249185 then
                    (0,2,1,5,2)
                  else
                    if k < 69256209 then
                      (4,0,2,0,4)
                    else
                      (3,0,5,4,0)
                else
                  if k < 69256321 then
                    (2,0,1,4,5)
                  else
                    if k < 69256324 then
                      (2,0,1,2,0)
                    else
                      (3,0,5,2,5)
              else
                if k < 69288020 then
                  if k < 69272162 then
                    (1,0,0,5,3)
                  else
                    if k < 69273698 then
                      (2,0,0,5,3)
                    else
                      (3,0,2,2,5)
                else
                  if k < 69288514 then
                    if k < 69288468 then
                      (0,2,0,1,5)
                    else
                      (1,0,1,4,5)
                  else
                    if k < 69288516 then
                      (3,0,0,5,3)
                    else
                      (0,1,1,5,2)
            else
              if k < 69739140 then
                if k < 69732513 then
                  if k < 69288532 then
                    (0,2,1,1,3)
                  else
                    if k < 69730900 then
                      (4,0,2,3,1)
                    else
                      (0,0,2,0,0)
                else
                  if k < 69739076 then
                    if k < 69738657 then
                      (0,0,2,3,5)
                    else
                      (0,0,2,4,4)
                  else
                    if k < 69739104 then
                      (3,0,1,3,3)
                    else
                      (2,0,2,4,0)
              else
                if k < 69740640 then
                  if k < 69739168 then
                    (2,0,2,0,4)
                  else
                    if k < 69740577 then
                      (3,0,1,1,1)
                    else
                      (0,2,2,4,2)
                else
                  if k < 69740704 then
                    if k < 69740673 then
                      (3,0,3,4,5)
                    else
                      (1,0,2,0,1)
                  else
                    if k < 69740705 then
                      (0,1,2,1,5)
                    else
                      (4,0,1,2,3)
          else
            if k < 69771396 then
              if k < 69765137 then
                if k < 69747280 then
                  if k < 69747220 then
                    (0,0,2,1,2)
                  else
                    if k < 69747268 then
                      (0,2,2,0,5)
                    else
                      (0,1,2,3,2)
                else
                  if k < 69747332 then
                    if k < 69747284 then
                      (1,0,2,4,3)
                    else
                      (4,0,1,5,1)
                  else
                    if k < 69763233 then
                      (3,0,3,0,2)
                    else
                      (0,0,2,5,3)
              else
                if k < 69765280 then
                  if k < 69765153 then
                    (3,0,3,3,3)
                  else
                    if k < 69765249 then
                      (0,1,2,0,3)
                    else
                      (0,2,2,3,0)
                else
                  if k < 69771297 then
                    if k < 69765281 then
                      (1,0,2,2,2)
                    else
                      (4,0,1,1,4)
                  else
                    if k < 69771393 then
                      (1,0,2,1,0)
                    else
                      (0,1,2,2,4)
            else
              if k < 69773441 then
                if k < 69773313 then
                  if k < 69771424 then
                    (3,0,3,5,4)
                  else
                    if k < 69771425 then
                      (0,2,2,5,1)
                    else
                      (4,0,1,0,5)
                else
                  if k < 69773345 then
                    if k < 69773344 then
                      (0,0,1,3,3)
                    else
                      (0,0,1,4,5)
                  else
                    if k < 69773440 then
                      (4,0,0,2,4)
                    else
                      (0,0,1,5,4)
              else
                if k < 69779473 then
                  if k < 69773472 then
                    (4,0,0,1,5)
                  else
                    if k < 69773473 then
                      (4,0,0,0,3)
                    else
                      (5,0,0,0,3)
                else
                  if k < 69779585 then
                    if k < 69779476 then
                      (2,0,2,1,3)
                    else
                      (3,0,1,4,5)
                  else
                    if k < 69779588 then
                      (3,0,1,2,0)
                    else
                      (2,0,2,5,2)
      else
        if k < 71571490 then
          if k < 71337100 then
            if k < 69812304 then
              if k < 69797905 then
                if k < 69796432 then
                  if k < 69796372 then
                    (0,0,2,2,1)
                  else
                    if k < 69796420 then
                      (1,0,2,3,4)
                    else
                      (0,2,2,2,3)
                else
                  if k < 69796436 then
                    (0,1,2,5,0)
                  else
                    if k < 69796448 then
                      (4,0,1,4,2)
                    else
                      (3,0,3,2,0)
              else
                if k < 69797984 then
                  if k < 69797921 then
                    (2,0,2,3,1)
                  else
                    if k < 69797968 then
                      (3,0,1,0,2)
                    else
                      (3,0,1,5,4)
                else
                  if k < 69812244 then
                    if k < 69812241 then
                      (2,0,2,2,5)
                    else
                      (3,0,3,1,1)
                  else
                    if k < 69812292 then
                      (0,1,2,4,1)
                    else
                      (1,0,2,5,5)
            else
              if k < 69812816 then
                if k < 69812752 then
                  if k < 69812308 then
                    (0,2,2,1,4)
                  else
                    if k < 69812740 then
                      (4,0,1,3,0)
                    else
                      (0,0,1,0,2)
                else
                  if k < 69812800 then
                    if k < 69812756 then
                      (0,0,1,1,1)
                    else
                      (4,0,0,5,0)
                  else
                    if k < 69812804 then
                      (0,0,1,2,0)
                    else
                      (4,0,0,4,1)
              else
                if k < 71309410 then
                  if k < 69812820 then
                    (4,0,0,3,2)
                  else
                    if k < 71308449 then
                      (5,0,0,3,2)
                    else
                      (3,0,2,4,4)
                else
                  if k < 71320204 then
                    if k < 71309473 then
                      (1,0,0,1,5)
                    else
                      (2,0,0,1,5)
                  else
                    if k < 71320716 then
                      (3,0,4,1,5)
                    else
                      (0,1,0,4,5)
          else
            if k < 71374914 then
              if k < 71353480 then
                if k < 71352460 then
                  if k < 71337121 then
                    (1,0,0,5,1)
                  else
                    if k < 71338145 then
                      (2,0,0,5,1)
                    else
                      (3,0,2,2,2)
                else
                  if k < 71353473 then
                    if k < 71353356 then
                      (0,2,0,1,2)
                    else
                      (1,0,1,4,2)
                  else
                    if k < 71353476 then
                      (3,0,0,5,1)
                    else
                      (0,1,1,5,5)
              else
                if k < 71370850 then
                  if k < 71353484 then
                    (0,2,1,1,1)
                  else
                    if k < 71369314 then
                      (4,0,2,3,3)
                    else
                      (3,0,4,5,1)
                else
                  if k < 71374881 then
                    if k < 71372898 then
                      (0,1,0,2,1)
                    else
                      (0,2,0,5,4)
                  else
                    if k < 71374882 then
                      (3,0,0,1,5)
                    else
                      (0,1,1,1,1)
            else
              if k < 71566476 then
                if k < 71385610 then
                  if k < 71374944 then
                    (1,0,1,2,4)
                  else
                    if k < 71374946 then
                      (0,2,1,5,5)
                    else
                      (4,0,2,0,0)
                else
                  if k < 71385666 then
                    if k < 71385612 then
                      (3,0,5,4,4)
                    else
                      (2,0,1,4,2)
                  else
                    if k < 71385668 then
                      (2,0,1,2,4)
                    else
                      (3,0,5,2,2)
              else
                if k < 71570500 then
                  if k < 71567458 then
                    (0,0,2,0,4)
                  else
                    if k < 71569506 then
                      (0,0,2,3,2)
                    else
                      (0,0,2,4,0)
                else
                  if k < 71570564 then
                    if k < 71570528 then
                      (2,0,2,0,0)
                    else
                      (3,0,1,1,3)
                  else
                    if k < 71570592 then
                      (3,0,1,3,1)
                    else
                      (2,0,2,4,4)
        else
          if k < 71615496 then
            if k < 71599236 then
              if k < 71582732 then
                if k < 71571554 then
                  if k < 71571522 then
                    (0,2,2,4,5)
                  else
                    if k < 71571552 then
                      (1,0,2,0,3)
                    else
                      (0,1,2,1,2)
                else
                  if k < 71571616 then
                    (4,0,1,2,1)
                  else
                    if k < 71581836 then
                      (3,0,3,4,2)
                    else
                      (0,0,2,1,5)
              else
                if k < 71582856 then
                  if k < 71582788 then
                    (0,2,2,0,2)
                  else
                    if k < 71582852 then
                      (3,0,3,0,5)
                    else
                      (0,1,2,3,5)
                else
                  if k < 71598220 then
                    if k < 71582860 then
                      (1,0,2,4,1)
                    else
                      (4,0,1,5,3)
                  else
                    if k < 71599116 then
                      (0,0,2,2,3)
                    else
                      (1,0,2,3,0)
            else
              if k < 71600288 then
                if k < 71599264 then
                  if k < 71599240 then
                    (0,2,2,2,1)
                  else
                    if k < 71599244 then
                      (0,1,2,5,4)
                    else
                      (4,0,1,4,5)
                else
                  if k < 71600162 then
                    if k < 71600138 then
                      (3,0,3,2,4)
                    else
                      (2,0,2,3,3)
                  else
                    if k < 71600264 then
                      (3,0,1,0,5)
                    else
                      (3,0,1,5,0)
              else
                if k < 71614596 then
                  if k < 71614474 then
                    (2,0,2,2,2)
                  else
                    if k < 71614476 then
                      (3,0,3,1,3)
                    else
                      (0,1,2,4,3)
                else
                  if k < 71614604 then
                    if k < 71614600 then
                      (1,0,2,5,2)
                    else
                      (0,2,2,1,0)
                  else
                    if k < 71615492 then
                      (4,0,1,3,4)
                    else
                      (0,0,1,0,5)
          else
            if k < 71635012 then
              if k < 71632906 then
                if k < 71615620 then
                  if k < 71615500 then
                    (0,0,1,1,3)
                  else
                    if k < 71615616 then
                      (4,0,0,5,4)
                    else
                      (0,0,1,2,4)
                else
                  if k < 71615628 then
                    if k < 71615624 then
                      (4,0,0,4,3)
                    else
                      (4,0,0,3,5)
                  else
                    if k < 71630946 then
                      (5,0,0,3,5)
                    else
                      (0,0,2,5,1)
              else
                if k < 71632992 then
                  if k < 71632930 then
                    (3,0,3,3,1)
                  else
                    if k < 71632962 then
                      (0,1,2,0,1)
                    else
                      (0,2,2,3,4)
                else
                  if k < 71634978 then
                    if k < 71632994 then
                      (1,0,2,2,5)
                    else
                      (4,0,1,1,0)
                  else
                    if k < 71635010 then
                      (1,0,2,1,4)
                    else
                      (0,1,2,2,0)
            else
              if k < 71637058 then
                if k < 71636994 then
                  if k < 71635040 then
                    (3,0,3,5,0)
                  else
                    if k < 71635042 then
                      (0,2,2,5,3)
                    else
                      (4,0,1,0,2)
                else
                  if k < 71637026 then
                    if k < 71637024 then
                      (0,0,1,3,1)
                    else
                      (0,0,1,4,2)
                  else
                    if k < 71637056 then
                      (4,0,0,2,0)
                    else
                      (0,0,1,5,0)
              else
                if k < 71647242 then
                  if k < 71637088 then
                    (4,0,0,1,2)
                  else
                    if k < 71637090 then
                      (4,0,0,0,1)
                    else
                      (5,0,0,0,1)
                else
                  if k < 71647298 then
                    if k < 71647244 then
                      (2,0,2,1,1)
                    else
                      (3,0,1,4,2)
                  else
                    if k < 71647300 then
                      (3,0,1,2,4)
                    else
                      (2,0,2,5,5)


private def denseRows (r : Fin 6) : List CoreTriple :=
  if r = 0 then [(0,0,1), (0,1,0), (0,2,2), (1,0,2), (1,1,1), (1,2,0), (2,0,0)] else
  if r = 1 then [(0,0,0), (0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)] else
  if r = 2 then [(0,0,0), (0,1,1), (0,2,2), (1,0,2), (1,2,0), (2,0,1), (2,1,0)] else
  if r = 3 then [(0,0,0), (0,2,2), (1,0,2), (1,1,1), (1,2,0), (2,0,1), (2,1,0)] else
  if r = 4 then [(0,1,1), (0,2,2), (1,0,1), (1,1,2), (1,2,0), (2,0,2), (2,1,0), (2,2,1)] else
  [(0,0,0), (0,1,1), (0,2,2), (1,0,1), (1,1,2), (1,2,0), (2,0,2), (2,1,0), (2,2,1)]


private theorem denseRows_eq : ∀ r : Fin 6, (denseRows r).toFinset = denseRepresentative r := by
  decide +kernel

private def denseKey (xs : List CoreTriple) : Nat :=
  (xs.map fun q => 2^(9*q.1.val + 3*q.2.1.val + q.2.2.val)).sum

private def denseWitness (xs : List CoreTriple) : Fin 6 × CoreAction :=
  lookupDense (denseKey xs)

private def denseImage (xs : List CoreTriple) : List CoreTriple :=
  let (r,p) := denseWitness xs
  (denseRows r).map (actCore p)

private def denseCheck (xs : List CoreTriple) : Bool :=
  xs.all (denseImage xs).contains && (denseImage xs).all xs.contains

private theorem denseCheck_sound (xs : List CoreTriple) (h : denseCheck xs = true) :
    ∃ r : Fin 6, ∃ p : CoreAction, xs.toFinset = (denseRepresentative r).image (actCore p) := by
  have hh := Bool.and_eq_true_iff.mp h
  refine ⟨(denseWitness xs).1, (denseWitness xs).2, ?_⟩
  rw [← denseRows_eq _, ← List.toFinset_map]
  change xs.toFinset = (denseImage xs).toFinset
  ext a
  simp only [List.mem_toFinset]
  exact ⟨fun ha => List.contains_iff_mem.mp (List.all_eq_true.mp hh.1 a ha),
    fun ha => List.contains_iff_mem.mp (List.all_eq_true.mp hh.2 a ha)⟩

section
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem dense_chunk_0 : checkExact denseCheck 6 7 [] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_1 : checkExact denseCheck 6 6 [(2,0,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_2 : checkExact denseCheck 7 6 [(2,0,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_3 : checkExact denseCheck 8 6 [(2,0,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_4 : checkExact denseCheck 6 6 [(1,2,2)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_5 : checkExact denseCheck 6 5 [(2,0,2), (1,2,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_6 : checkExact denseCheck 7 5 [(2,0,1), (1,2,2)] [(2,1,0), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem dense_chunk_7 : checkExact denseCheck 8 5 [(2,0,0), (1,2,2)] [(2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_8 : checkExact denseCheck 7 6 [(1,2,1)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_9 : checkExact denseCheck 7 5 [(2,0,2), (1,2,1)] [(2,1,0), (2,1,1), (2,2,0)] = true := by decide +kernel

private theorem dense_chunk_10 : checkExact denseCheck 8 5 [(2,0,1), (1,2,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_11 : checkExact denseCheck 9 5 [(2,0,0), (1,2,1)] [(2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_12 : checkExact denseCheck 8 6 [(1,2,0)] [(2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_13 : checkExact denseCheck 8 5 [(2,0,2), (1,2,0)] [(2,1,0), (2,1,1), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_14 : checkExact denseCheck 9 5 [(2,0,1), (1,2,0)] [(2,1,0), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_15 : checkExact denseCheck 10 5 [(2,0,0), (1,2,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_16 : checkExact denseCheck 7 6 [(1,1,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_17 : checkExact denseCheck 7 5 [(2,0,2), (1,1,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_18 : checkExact denseCheck 8 5 [(2,0,1), (1,1,2)] [(2,1,0), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_19 : checkExact denseCheck 9 5 [(2,0,0), (1,1,2)] [(2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_20 : checkExact denseCheck 10 5 [(1,2,1), (1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_21 : checkExact denseCheck 11 5 [(1,2,0), (1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_22 : checkExact denseCheck 8 6 [(1,1,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_23 : checkExact denseCheck 8 5 [(2,0,2), (1,1,1)] [(2,1,0), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_24 : checkExact denseCheck 9 5 [(2,0,1), (1,1,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_25 : checkExact denseCheck 10 5 [(2,0,0), (1,1,1)] [(2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_26 : checkExact denseCheck 11 5 [(1,2,2), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_27 : checkExact denseCheck 12 5 [(1,2,0), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_28 : checkExact denseCheck 9 6 [(1,1,0)] [(2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_29 : checkExact denseCheck 9 5 [(2,0,2), (1,1,0)] [(2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_30 : checkExact denseCheck 10 5 [(2,0,1), (1,1,0)] [(2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_31 : checkExact denseCheck 11 5 [(2,0,0), (1,1,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_32 : checkExact denseCheck 12 5 [(1,2,2), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_33 : checkExact denseCheck 13 5 [(1,2,1), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_34 : checkExact denseCheck 8 6 [(1,0,2)] [(2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_35 : checkExact denseCheck 8 5 [(2,1,0), (1,0,2)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_36 : checkExact denseCheck 9 5 [(2,0,1), (1,0,2)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_37 : checkExact denseCheck 10 5 [(2,0,0), (1,0,2)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_38 : checkExact denseCheck 11 5 [(1,2,1), (1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_39 : checkExact denseCheck 12 5 [(1,2,0), (1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_40 : checkExact denseCheck 13 5 [(1,1,1), (1,0,2)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_41 : checkExact denseCheck 14 5 [(1,1,0), (1,0,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_42 : checkExact denseCheck 9 6 [(1,0,1)] [(2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_43 : checkExact denseCheck 9 5 [(2,1,0), (1,0,1)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_44 : checkExact denseCheck 10 5 [(2,0,2), (1,0,1)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_45 : checkExact denseCheck 11 5 [(2,0,0), (1,0,1)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_46 : checkExact denseCheck 12 5 [(1,2,2), (1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_47 : checkExact denseCheck 13 5 [(1,2,0), (1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_48 : checkExact denseCheck 14 5 [(1,1,2), (1,0,1)] [(1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_49 : checkExact denseCheck 15 5 [(1,1,0), (1,0,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_50 : checkExact denseCheck 10 6 [(1,0,0)] [(2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_51 : checkExact denseCheck 10 5 [(2,1,0), (1,0,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_52 : checkExact denseCheck 11 5 [(2,0,2), (1,0,0)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_53 : checkExact denseCheck 12 5 [(2,0,1), (1,0,0)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_54 : checkExact denseCheck 13 5 [(1,2,2), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_55 : checkExact denseCheck 14 5 [(1,2,1), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_56 : checkExact denseCheck 15 5 [(1,1,2), (1,0,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_57 : checkExact denseCheck 16 5 [(1,1,1), (1,0,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_58 : checkExact denseCheck 7 6 [(0,2,2)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_59 : checkExact denseCheck 7 5 [(2,0,2), (0,2,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_60 : checkExact denseCheck 8 5 [(2,0,1), (0,2,2)] [(2,1,0), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem dense_chunk_61 : checkExact denseCheck 9 5 [(2,0,0), (0,2,2)] [(2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_62 : checkExact denseCheck 10 5 [(1,2,1), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem dense_chunk_63 : checkExact denseCheck 11 5 [(1,2,0), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_64 : checkExact denseCheck 12 5 [(1,1,2), (0,2,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_65 : checkExact denseCheck 13 5 [(1,1,1), (0,2,2)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_66 : checkExact denseCheck 14 5 [(1,1,0), (0,2,2)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_67 : checkExact denseCheck 15 5 [(1,0,2), (0,2,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_68 : checkExact denseCheck 16 5 [(1,0,1), (0,2,2)] [(1,1,0), (1,1,2), (1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_69 : checkExact denseCheck 17 5 [(1,0,0), (0,2,2)] [(1,1,1), (1,1,2), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_70 : checkExact denseCheck 8 6 [(0,2,1)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_71 : checkExact denseCheck 8 5 [(2,0,2), (0,2,1)] [(2,1,0), (2,1,1), (2,2,0)] = true := by decide +kernel

private theorem dense_chunk_72 : checkExact denseCheck 9 5 [(2,0,1), (0,2,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_73 : checkExact denseCheck 10 5 [(2,0,0), (0,2,1)] [(2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_74 : checkExact denseCheck 11 5 [(1,2,2), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem dense_chunk_75 : checkExact denseCheck 12 5 [(1,2,0), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_76 : checkExact denseCheck 13 5 [(1,1,2), (0,2,1)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_77 : checkExact denseCheck 14 5 [(1,1,1), (0,2,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_78 : checkExact denseCheck 15 5 [(1,1,0), (0,2,1)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_79 : checkExact denseCheck 16 5 [(1,0,2), (0,2,1)] [(1,1,0), (1,1,1), (1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_80 : checkExact denseCheck 17 5 [(1,0,1), (0,2,1)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_81 : checkExact denseCheck 18 5 [(1,0,0), (0,2,1)] [(1,1,1), (1,1,2), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_82 : checkExact denseCheck 9 6 [(0,2,0)] [(2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_83 : checkExact denseCheck 9 5 [(2,0,2), (0,2,0)] [(2,1,0), (2,1,1), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_84 : checkExact denseCheck 10 5 [(2,0,1), (0,2,0)] [(2,1,0), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_85 : checkExact denseCheck 11 5 [(2,0,0), (0,2,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_86 : checkExact denseCheck 12 5 [(1,2,2), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_87 : checkExact denseCheck 13 5 [(1,2,1), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_88 : checkExact denseCheck 14 5 [(1,1,2), (0,2,0)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_89 : checkExact denseCheck 15 5 [(1,1,1), (0,2,0)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_90 : checkExact denseCheck 16 5 [(1,1,0), (0,2,0)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_91 : checkExact denseCheck 17 5 [(1,0,2), (0,2,0)] [(1,1,0), (1,1,1), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_92 : checkExact denseCheck 18 5 [(1,0,1), (0,2,0)] [(1,1,0), (1,1,2), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_93 : checkExact denseCheck 19 5 [(1,0,0), (0,2,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_94 : checkExact denseCheck 8 6 [(0,1,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_95 : checkExact denseCheck 8 5 [(2,0,2), (0,1,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_96 : checkExact denseCheck 9 5 [(2,0,1), (0,1,2)] [(2,1,0), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_97 : checkExact denseCheck 10 5 [(2,0,0), (0,1,2)] [(2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_98 : checkExact denseCheck 11 5 [(1,2,2), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_99 : checkExact denseCheck 12 5 [(1,2,1), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_100 : checkExact denseCheck 13 5 [(1,2,0), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_101 : checkExact denseCheck 14 5 [(1,1,1), (0,1,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_102 : checkExact denseCheck 15 5 [(1,1,0), (0,1,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_103 : checkExact denseCheck 16 5 [(1,0,2), (0,1,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_104 : checkExact denseCheck 17 5 [(1,0,1), (0,1,2)] [(1,1,0), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_105 : checkExact denseCheck 18 5 [(1,0,0), (0,1,2)] [(1,1,1), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_106 : checkExact denseCheck 19 5 [(0,2,1), (0,1,2)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_107 : checkExact denseCheck 20 5 [(0,2,0), (0,1,2)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_108 : checkExact denseCheck 9 6 [(0,1,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_109 : checkExact denseCheck 9 5 [(2,0,2), (0,1,1)] [(2,1,0), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_110 : checkExact denseCheck 10 5 [(2,0,1), (0,1,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_111 : checkExact denseCheck 11 5 [(2,0,0), (0,1,1)] [(2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_112 : checkExact denseCheck 12 5 [(1,2,2), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_113 : checkExact denseCheck 13 5 [(1,2,1), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_114 : checkExact denseCheck 14 5 [(1,2,0), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_115 : checkExact denseCheck 15 5 [(1,1,2), (0,1,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_116 : checkExact denseCheck 16 5 [(1,1,0), (0,1,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_117 : checkExact denseCheck 17 5 [(1,0,2), (0,1,1)] [(1,1,0), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_118 : checkExact denseCheck 18 5 [(1,0,1), (0,1,1)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_119 : checkExact denseCheck 19 5 [(1,0,0), (0,1,1)] [(1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_120 : checkExact denseCheck 20 5 [(0,2,2), (0,1,1)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_121 : checkExact denseCheck 21 5 [(0,2,0), (0,1,1)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_122 : checkExact denseCheck 10 6 [(0,1,0)] [(2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_123 : checkExact denseCheck 10 5 [(2,0,2), (0,1,0)] [(2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_124 : checkExact denseCheck 11 5 [(2,0,1), (0,1,0)] [(2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_125 : checkExact denseCheck 12 5 [(2,0,0), (0,1,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_126 : checkExact denseCheck 13 5 [(1,2,2), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_127 : checkExact denseCheck 14 5 [(1,2,1), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_128 : checkExact denseCheck 15 5 [(1,2,0), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_129 : checkExact denseCheck 16 5 [(1,1,2), (0,1,0)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_130 : checkExact denseCheck 17 5 [(1,1,1), (0,1,0)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_131 : checkExact denseCheck 18 5 [(1,0,2), (0,1,0)] [(1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_132 : checkExact denseCheck 19 5 [(1,0,1), (0,1,0)] [(1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_133 : checkExact denseCheck 20 5 [(1,0,0), (0,1,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_134 : checkExact denseCheck 21 5 [(0,2,2), (0,1,0)] [(1,0,0), (1,0,1), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_135 : checkExact denseCheck 22 5 [(0,2,1), (0,1,0)] [(1,0,0), (1,0,1), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_136 : checkExact denseCheck 9 6 [(0,0,2)] [(2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_137 : checkExact denseCheck 9 5 [(2,1,0), (0,0,2)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_138 : checkExact denseCheck 10 5 [(2,0,1), (0,0,2)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_139 : checkExact denseCheck 11 5 [(2,0,0), (0,0,2)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_140 : checkExact denseCheck 12 5 [(1,2,2), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_141 : checkExact denseCheck 13 5 [(1,2,1), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_142 : checkExact denseCheck 14 5 [(1,2,0), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_143 : checkExact denseCheck 15 5 [(1,1,2), (0,0,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_144 : checkExact denseCheck 16 5 [(1,1,1), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_145 : checkExact denseCheck 17 5 [(1,1,0), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_146 : checkExact denseCheck 18 5 [(1,0,1), (0,0,2)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_147 : checkExact denseCheck 19 5 [(1,0,0), (0,0,2)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_148 : checkExact denseCheck 20 5 [(0,2,1), (0,0,2)] [(1,0,0), (1,0,1), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_149 : checkExact denseCheck 21 5 [(0,2,0), (0,0,2)] [(1,0,0), (1,0,1), (1,1,0), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_150 : checkExact denseCheck 22 5 [(0,1,1), (0,0,2)] [(0,2,0), (1,0,0), (1,0,1), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_151 : checkExact denseCheck 23 5 [(0,1,0), (0,0,2)] [(0,2,1), (1,0,0), (1,0,1), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_152 : checkExact denseCheck 10 6 [(0,0,1)] [(2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_153 : checkExact denseCheck 10 5 [(2,1,0), (0,0,1)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_154 : checkExact denseCheck 11 5 [(2,0,2), (0,0,1)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_155 : checkExact denseCheck 12 5 [(2,0,0), (0,0,1)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_156 : checkExact denseCheck 13 5 [(1,2,2), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_157 : checkExact denseCheck 14 5 [(1,2,1), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_158 : checkExact denseCheck 15 5 [(1,2,0), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_159 : checkExact denseCheck 16 5 [(1,1,2), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_160 : checkExact denseCheck 17 5 [(1,1,1), (0,0,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_161 : checkExact denseCheck 18 5 [(1,1,0), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_162 : checkExact denseCheck 19 5 [(1,0,2), (0,0,1)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_163 : checkExact denseCheck 20 5 [(1,0,0), (0,0,1)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_164 : checkExact denseCheck 21 5 [(0,2,2), (0,0,1)] [(1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_165 : checkExact denseCheck 22 5 [(0,2,0), (0,0,1)] [(1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_166 : checkExact denseCheck 23 5 [(0,1,2), (0,0,1)] [(0,2,0), (1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_167 : checkExact denseCheck 24 5 [(0,1,0), (0,0,1)] [(0,2,2), (1,0,0), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_168 : checkExact denseCheck 11 6 [(0,0,0)] [(2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_169 : checkExact denseCheck 11 5 [(2,1,0), (0,0,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_170 : checkExact denseCheck 12 5 [(2,0,2), (0,0,0)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_171 : checkExact denseCheck 13 5 [(2,0,1), (0,0,0)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_172 : checkExact denseCheck 14 5 [(1,2,2), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_173 : checkExact denseCheck 15 5 [(1,2,1), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_174 : checkExact denseCheck 16 5 [(1,2,0), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_175 : checkExact denseCheck 17 5 [(1,1,2), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_176 : checkExact denseCheck 18 5 [(1,1,1), (0,0,0)] [(1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_177 : checkExact denseCheck 19 5 [(1,1,0), (0,0,0)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_178 : checkExact denseCheck 20 5 [(1,0,2), (0,0,0)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_179 : checkExact denseCheck 21 5 [(1,0,1), (0,0,0)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_180 : checkExact denseCheck 22 5 [(0,2,2), (0,0,0)] [(1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_181 : checkExact denseCheck 23 5 [(0,2,1), (0,0,0)] [(1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_182 : checkExact denseCheck 24 5 [(0,1,2), (0,0,0)] [(0,2,1), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_183 : checkExact denseCheck 25 5 [(0,1,1), (0,0,0)] [(0,2,2), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_exact_7 : checkExact denseCheck 27 7 [] allCoordinates = true :=
  (checkExact_step _ 26 6 _ _ _ (checkExact_step _ 25 6 _ _ _ (checkExact_step _ 24 6 _ _ _ (checkExact_step _ 23 6 _ _ _ (checkExact_step _ 22 6 _ _ _ (checkExact_step _ 21 6 _ _ _ (checkExact_step _ 20 6 _ _ _ (checkExact_step _ 19 6 _ _ _ (checkExact_step _ 18 6 _ _ _ (checkExact_step _ 17 6 _ _ _ (checkExact_step _ 16 6 _ _ _ (checkExact_step _ 15 6 _ _ _ (checkExact_step _ 14 6 _ _ _ (checkExact_step _ 13 6 _ _ _ (checkExact_step _ 12 6 _ _ _ (checkExact_step _ 11 6 _ _ _ (checkExact_step _ 10 6 _ _ _ (checkExact_step _ 9 6 _ _ _ (checkExact_step _ 8 6 _ _ _ (checkExact_step _ 7 6 _ _ _ (checkExact_step _ 6 6 _ _ _ dense_chunk_0 dense_chunk_1) dense_chunk_2) dense_chunk_3) (checkExact_step _ 8 5 _ _ _ (checkExact_step _ 7 5 _ _ _ (checkExact_step _ 6 5 _ _ _ dense_chunk_4 dense_chunk_5) dense_chunk_6) dense_chunk_7)) (checkExact_step _ 9 5 _ _ _ (checkExact_step _ 8 5 _ _ _ (checkExact_step _ 7 5 _ _ _ dense_chunk_8 dense_chunk_9) dense_chunk_10) dense_chunk_11)) (checkExact_step _ 10 5 _ _ _ (checkExact_step _ 9 5 _ _ _ (checkExact_step _ 8 5 _ _ _ dense_chunk_12 dense_chunk_13) dense_chunk_14) dense_chunk_15)) (checkExact_step _ 11 5 _ _ _ (checkExact_step _ 10 5 _ _ _ (checkExact_step _ 9 5 _ _ _ (checkExact_step _ 8 5 _ _ _ (checkExact_step _ 7 5 _ _ _ dense_chunk_16 dense_chunk_17) dense_chunk_18) dense_chunk_19) dense_chunk_20) dense_chunk_21)) (checkExact_step _ 12 5 _ _ _ (checkExact_step _ 11 5 _ _ _ (checkExact_step _ 10 5 _ _ _ (checkExact_step _ 9 5 _ _ _ (checkExact_step _ 8 5 _ _ _ dense_chunk_22 dense_chunk_23) dense_chunk_24) dense_chunk_25) dense_chunk_26) dense_chunk_27)) (checkExact_step _ 13 5 _ _ _ (checkExact_step _ 12 5 _ _ _ (checkExact_step _ 11 5 _ _ _ (checkExact_step _ 10 5 _ _ _ (checkExact_step _ 9 5 _ _ _ dense_chunk_28 dense_chunk_29) dense_chunk_30) dense_chunk_31) dense_chunk_32) dense_chunk_33)) (checkExact_step _ 14 5 _ _ _ (checkExact_step _ 13 5 _ _ _ (checkExact_step _ 12 5 _ _ _ (checkExact_step _ 11 5 _ _ _ (checkExact_step _ 10 5 _ _ _ (checkExact_step _ 9 5 _ _ _ (checkExact_step _ 8 5 _ _ _ dense_chunk_34 dense_chunk_35) dense_chunk_36) dense_chunk_37) dense_chunk_38) dense_chunk_39) dense_chunk_40) dense_chunk_41)) (checkExact_step _ 15 5 _ _ _ (checkExact_step _ 14 5 _ _ _ (checkExact_step _ 13 5 _ _ _ (checkExact_step _ 12 5 _ _ _ (checkExact_step _ 11 5 _ _ _ (checkExact_step _ 10 5 _ _ _ (checkExact_step _ 9 5 _ _ _ dense_chunk_42 dense_chunk_43) dense_chunk_44) dense_chunk_45) dense_chunk_46) dense_chunk_47) dense_chunk_48) dense_chunk_49)) (checkExact_step _ 16 5 _ _ _ (checkExact_step _ 15 5 _ _ _ (checkExact_step _ 14 5 _ _ _ (checkExact_step _ 13 5 _ _ _ (checkExact_step _ 12 5 _ _ _ (checkExact_step _ 11 5 _ _ _ (checkExact_step _ 10 5 _ _ _ dense_chunk_50 dense_chunk_51) dense_chunk_52) dense_chunk_53) dense_chunk_54) dense_chunk_55) dense_chunk_56) dense_chunk_57)) (checkExact_step _ 17 5 _ _ _ (checkExact_step _ 16 5 _ _ _ (checkExact_step _ 15 5 _ _ _ (checkExact_step _ 14 5 _ _ _ (checkExact_step _ 13 5 _ _ _ (checkExact_step _ 12 5 _ _ _ (checkExact_step _ 11 5 _ _ _ (checkExact_step _ 10 5 _ _ _ (checkExact_step _ 9 5 _ _ _ (checkExact_step _ 8 5 _ _ _ (checkExact_step _ 7 5 _ _ _ dense_chunk_58 dense_chunk_59) dense_chunk_60) dense_chunk_61) dense_chunk_62) dense_chunk_63) dense_chunk_64) dense_chunk_65) dense_chunk_66) dense_chunk_67) dense_chunk_68) dense_chunk_69)) (checkExact_step _ 18 5 _ _ _ (checkExact_step _ 17 5 _ _ _ (checkExact_step _ 16 5 _ _ _ (checkExact_step _ 15 5 _ _ _ (checkExact_step _ 14 5 _ _ _ (checkExact_step _ 13 5 _ _ _ (checkExact_step _ 12 5 _ _ _ (checkExact_step _ 11 5 _ _ _ (checkExact_step _ 10 5 _ _ _ (checkExact_step _ 9 5 _ _ _ (checkExact_step _ 8 5 _ _ _ dense_chunk_70 dense_chunk_71) dense_chunk_72) dense_chunk_73) dense_chunk_74) dense_chunk_75) dense_chunk_76) dense_chunk_77) dense_chunk_78) dense_chunk_79) dense_chunk_80) dense_chunk_81)) (checkExact_step _ 19 5 _ _ _ (checkExact_step _ 18 5 _ _ _ (checkExact_step _ 17 5 _ _ _ (checkExact_step _ 16 5 _ _ _ (checkExact_step _ 15 5 _ _ _ (checkExact_step _ 14 5 _ _ _ (checkExact_step _ 13 5 _ _ _ (checkExact_step _ 12 5 _ _ _ (checkExact_step _ 11 5 _ _ _ (checkExact_step _ 10 5 _ _ _ (checkExact_step _ 9 5 _ _ _ dense_chunk_82 dense_chunk_83) dense_chunk_84) dense_chunk_85) dense_chunk_86) dense_chunk_87) dense_chunk_88) dense_chunk_89) dense_chunk_90) dense_chunk_91) dense_chunk_92) dense_chunk_93)) (checkExact_step _ 20 5 _ _ _ (checkExact_step _ 19 5 _ _ _ (checkExact_step _ 18 5 _ _ _ (checkExact_step _ 17 5 _ _ _ (checkExact_step _ 16 5 _ _ _ (checkExact_step _ 15 5 _ _ _ (checkExact_step _ 14 5 _ _ _ (checkExact_step _ 13 5 _ _ _ (checkExact_step _ 12 5 _ _ _ (checkExact_step _ 11 5 _ _ _ (checkExact_step _ 10 5 _ _ _ (checkExact_step _ 9 5 _ _ _ (checkExact_step _ 8 5 _ _ _ dense_chunk_94 dense_chunk_95) dense_chunk_96) dense_chunk_97) dense_chunk_98) dense_chunk_99) dense_chunk_100) dense_chunk_101) dense_chunk_102) dense_chunk_103) dense_chunk_104) dense_chunk_105) dense_chunk_106) dense_chunk_107)) (checkExact_step _ 21 5 _ _ _ (checkExact_step _ 20 5 _ _ _ (checkExact_step _ 19 5 _ _ _ (checkExact_step _ 18 5 _ _ _ (checkExact_step _ 17 5 _ _ _ (checkExact_step _ 16 5 _ _ _ (checkExact_step _ 15 5 _ _ _ (checkExact_step _ 14 5 _ _ _ (checkExact_step _ 13 5 _ _ _ (checkExact_step _ 12 5 _ _ _ (checkExact_step _ 11 5 _ _ _ (checkExact_step _ 10 5 _ _ _ (checkExact_step _ 9 5 _ _ _ dense_chunk_108 dense_chunk_109) dense_chunk_110) dense_chunk_111) dense_chunk_112) dense_chunk_113) dense_chunk_114) dense_chunk_115) dense_chunk_116) dense_chunk_117) dense_chunk_118) dense_chunk_119) dense_chunk_120) dense_chunk_121)) (checkExact_step _ 22 5 _ _ _ (checkExact_step _ 21 5 _ _ _ (checkExact_step _ 20 5 _ _ _ (checkExact_step _ 19 5 _ _ _ (checkExact_step _ 18 5 _ _ _ (checkExact_step _ 17 5 _ _ _ (checkExact_step _ 16 5 _ _ _ (checkExact_step _ 15 5 _ _ _ (checkExact_step _ 14 5 _ _ _ (checkExact_step _ 13 5 _ _ _ (checkExact_step _ 12 5 _ _ _ (checkExact_step _ 11 5 _ _ _ (checkExact_step _ 10 5 _ _ _ dense_chunk_122 dense_chunk_123) dense_chunk_124) dense_chunk_125) dense_chunk_126) dense_chunk_127) dense_chunk_128) dense_chunk_129) dense_chunk_130) dense_chunk_131) dense_chunk_132) dense_chunk_133) dense_chunk_134) dense_chunk_135)) (checkExact_step _ 23 5 _ _ _ (checkExact_step _ 22 5 _ _ _ (checkExact_step _ 21 5 _ _ _ (checkExact_step _ 20 5 _ _ _ (checkExact_step _ 19 5 _ _ _ (checkExact_step _ 18 5 _ _ _ (checkExact_step _ 17 5 _ _ _ (checkExact_step _ 16 5 _ _ _ (checkExact_step _ 15 5 _ _ _ (checkExact_step _ 14 5 _ _ _ (checkExact_step _ 13 5 _ _ _ (checkExact_step _ 12 5 _ _ _ (checkExact_step _ 11 5 _ _ _ (checkExact_step _ 10 5 _ _ _ (checkExact_step _ 9 5 _ _ _ dense_chunk_136 dense_chunk_137) dense_chunk_138) dense_chunk_139) dense_chunk_140) dense_chunk_141) dense_chunk_142) dense_chunk_143) dense_chunk_144) dense_chunk_145) dense_chunk_146) dense_chunk_147) dense_chunk_148) dense_chunk_149) dense_chunk_150) dense_chunk_151)) (checkExact_step _ 24 5 _ _ _ (checkExact_step _ 23 5 _ _ _ (checkExact_step _ 22 5 _ _ _ (checkExact_step _ 21 5 _ _ _ (checkExact_step _ 20 5 _ _ _ (checkExact_step _ 19 5 _ _ _ (checkExact_step _ 18 5 _ _ _ (checkExact_step _ 17 5 _ _ _ (checkExact_step _ 16 5 _ _ _ (checkExact_step _ 15 5 _ _ _ (checkExact_step _ 14 5 _ _ _ (checkExact_step _ 13 5 _ _ _ (checkExact_step _ 12 5 _ _ _ (checkExact_step _ 11 5 _ _ _ (checkExact_step _ 10 5 _ _ _ dense_chunk_152 dense_chunk_153) dense_chunk_154) dense_chunk_155) dense_chunk_156) dense_chunk_157) dense_chunk_158) dense_chunk_159) dense_chunk_160) dense_chunk_161) dense_chunk_162) dense_chunk_163) dense_chunk_164) dense_chunk_165) dense_chunk_166) dense_chunk_167)) (checkExact_step _ 25 5 _ _ _ (checkExact_step _ 24 5 _ _ _ (checkExact_step _ 23 5 _ _ _ (checkExact_step _ 22 5 _ _ _ (checkExact_step _ 21 5 _ _ _ (checkExact_step _ 20 5 _ _ _ (checkExact_step _ 19 5 _ _ _ (checkExact_step _ 18 5 _ _ _ (checkExact_step _ 17 5 _ _ _ (checkExact_step _ 16 5 _ _ _ (checkExact_step _ 15 5 _ _ _ (checkExact_step _ 14 5 _ _ _ (checkExact_step _ 13 5 _ _ _ (checkExact_step _ 12 5 _ _ _ (checkExact_step _ 11 5 _ _ _ dense_chunk_168 dense_chunk_169) dense_chunk_170) dense_chunk_171) dense_chunk_172) dense_chunk_173) dense_chunk_174) dense_chunk_175) dense_chunk_176) dense_chunk_177) dense_chunk_178) dense_chunk_179) dense_chunk_180) dense_chunk_181) dense_chunk_182) dense_chunk_183))

private theorem dense_chunk_185 : checkExact denseCheck 7 8 [] [(2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_186 : checkExact denseCheck 7 7 [(2,0,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_187 : checkExact denseCheck 8 7 [(2,0,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_188 : checkExact denseCheck 7 7 [(1,2,2)] [(2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_189 : checkExact denseCheck 7 6 [(2,0,1), (1,2,2)] [(2,1,0), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem dense_chunk_190 : checkExact denseCheck 8 6 [(2,0,0), (1,2,2)] [(2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_191 : checkExact denseCheck 8 7 [(1,2,1)] [(2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_192 : checkExact denseCheck 8 6 [(2,0,1), (1,2,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_193 : checkExact denseCheck 9 6 [(2,0,0), (1,2,1)] [(2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_194 : checkExact denseCheck 9 7 [(1,2,0)] [(2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_195 : checkExact denseCheck 9 6 [(2,0,1), (1,2,0)] [(2,1,0), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_196 : checkExact denseCheck 10 6 [(2,0,0), (1,2,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_197 : checkExact denseCheck 8 7 [(1,1,2)] [(2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_198 : checkExact denseCheck 8 6 [(2,0,1), (1,1,2)] [(2,1,0), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_199 : checkExact denseCheck 9 6 [(2,0,0), (1,1,2)] [(2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_200 : checkExact denseCheck 10 6 [(1,2,1), (1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_201 : checkExact denseCheck 11 6 [(1,2,0), (1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_202 : checkExact denseCheck 9 7 [(1,1,1)] [(2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_203 : checkExact denseCheck 9 6 [(2,0,1), (1,1,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_204 : checkExact denseCheck 10 6 [(2,0,0), (1,1,1)] [(2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_205 : checkExact denseCheck 11 6 [(1,2,2), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_206 : checkExact denseCheck 12 6 [(1,2,0), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_207 : checkExact denseCheck 10 7 [(1,1,0)] [(2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_208 : checkExact denseCheck 10 6 [(2,0,1), (1,1,0)] [(2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_209 : checkExact denseCheck 11 6 [(2,0,0), (1,1,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_210 : checkExact denseCheck 12 6 [(1,2,2), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_211 : checkExact denseCheck 13 6 [(1,2,1), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_212 : checkExact denseCheck 9 7 [(1,0,2)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_213 : checkExact denseCheck 9 6 [(2,0,1), (1,0,2)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_214 : checkExact denseCheck 10 6 [(2,0,0), (1,0,2)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_215 : checkExact denseCheck 11 6 [(1,2,1), (1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_216 : checkExact denseCheck 12 6 [(1,2,0), (1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_217 : checkExact denseCheck 13 6 [(1,1,1), (1,0,2)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_218 : checkExact denseCheck 14 6 [(1,1,0), (1,0,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_219 : checkExact denseCheck 10 7 [(1,0,1)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_220 : checkExact denseCheck 10 6 [(2,0,2), (1,0,1)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_221 : checkExact denseCheck 11 6 [(2,0,0), (1,0,1)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_222 : checkExact denseCheck 12 6 [(1,2,2), (1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_223 : checkExact denseCheck 13 6 [(1,2,0), (1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_224 : checkExact denseCheck 14 6 [(1,1,2), (1,0,1)] [(1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_225 : checkExact denseCheck 15 6 [(1,1,0), (1,0,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_226 : checkExact denseCheck 11 7 [(1,0,0)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_227 : checkExact denseCheck 11 6 [(2,0,2), (1,0,0)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_228 : checkExact denseCheck 12 6 [(2,0,1), (1,0,0)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_229 : checkExact denseCheck 13 6 [(1,2,2), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_230 : checkExact denseCheck 14 6 [(1,2,1), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_231 : checkExact denseCheck 15 6 [(1,1,2), (1,0,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_232 : checkExact denseCheck 16 6 [(1,1,1), (1,0,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_233 : checkExact denseCheck 8 7 [(0,2,2)] [(2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_234 : checkExact denseCheck 8 6 [(2,0,1), (0,2,2)] [(2,1,0), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem dense_chunk_235 : checkExact denseCheck 9 6 [(2,0,0), (0,2,2)] [(2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_236 : checkExact denseCheck 10 6 [(1,2,1), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem dense_chunk_237 : checkExact denseCheck 11 6 [(1,2,0), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_238 : checkExact denseCheck 12 6 [(1,1,2), (0,2,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_239 : checkExact denseCheck 13 6 [(1,1,1), (0,2,2)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_240 : checkExact denseCheck 14 6 [(1,1,0), (0,2,2)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_241 : checkExact denseCheck 15 6 [(1,0,2), (0,2,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_242 : checkExact denseCheck 16 6 [(1,0,1), (0,2,2)] [(1,1,0), (1,1,2), (1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_243 : checkExact denseCheck 17 6 [(1,0,0), (0,2,2)] [(1,1,1), (1,1,2), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_244 : checkExact denseCheck 9 7 [(0,2,1)] [(2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_245 : checkExact denseCheck 9 6 [(2,0,1), (0,2,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_246 : checkExact denseCheck 10 6 [(2,0,0), (0,2,1)] [(2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_247 : checkExact denseCheck 11 6 [(1,2,2), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem dense_chunk_248 : checkExact denseCheck 12 6 [(1,2,0), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_249 : checkExact denseCheck 13 6 [(1,1,2), (0,2,1)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_250 : checkExact denseCheck 14 6 [(1,1,1), (0,2,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_251 : checkExact denseCheck 15 6 [(1,1,0), (0,2,1)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_252 : checkExact denseCheck 16 6 [(1,0,2), (0,2,1)] [(1,1,0), (1,1,1), (1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_253 : checkExact denseCheck 17 6 [(1,0,1), (0,2,1)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_254 : checkExact denseCheck 18 6 [(1,0,0), (0,2,1)] [(1,1,1), (1,1,2), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_255 : checkExact denseCheck 10 7 [(0,2,0)] [(2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_256 : checkExact denseCheck 10 6 [(2,0,1), (0,2,0)] [(2,1,0), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_257 : checkExact denseCheck 11 6 [(2,0,0), (0,2,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_258 : checkExact denseCheck 12 6 [(1,2,2), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_259 : checkExact denseCheck 13 6 [(1,2,1), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_260 : checkExact denseCheck 14 6 [(1,1,2), (0,2,0)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_261 : checkExact denseCheck 15 6 [(1,1,1), (0,2,0)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_262 : checkExact denseCheck 16 6 [(1,1,0), (0,2,0)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_263 : checkExact denseCheck 17 6 [(1,0,2), (0,2,0)] [(1,1,0), (1,1,1), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_264 : checkExact denseCheck 18 6 [(1,0,1), (0,2,0)] [(1,1,0), (1,1,2), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_265 : checkExact denseCheck 19 6 [(1,0,0), (0,2,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_266 : checkExact denseCheck 9 7 [(0,1,2)] [(2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_267 : checkExact denseCheck 9 6 [(2,0,1), (0,1,2)] [(2,1,0), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_268 : checkExact denseCheck 10 6 [(2,0,0), (0,1,2)] [(2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_269 : checkExact denseCheck 11 6 [(1,2,2), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_270 : checkExact denseCheck 12 6 [(1,2,1), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_271 : checkExact denseCheck 13 6 [(1,2,0), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_272 : checkExact denseCheck 14 6 [(1,1,1), (0,1,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_273 : checkExact denseCheck 15 6 [(1,1,0), (0,1,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_274 : checkExact denseCheck 16 6 [(1,0,2), (0,1,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_275 : checkExact denseCheck 17 6 [(1,0,1), (0,1,2)] [(1,1,0), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_276 : checkExact denseCheck 18 6 [(1,0,0), (0,1,2)] [(1,1,1), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_277 : checkExact denseCheck 19 6 [(0,2,1), (0,1,2)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_278 : checkExact denseCheck 20 6 [(0,2,0), (0,1,2)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_279 : checkExact denseCheck 10 7 [(0,1,1)] [(2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_280 : checkExact denseCheck 10 6 [(2,0,1), (0,1,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_281 : checkExact denseCheck 11 6 [(2,0,0), (0,1,1)] [(2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_282 : checkExact denseCheck 12 6 [(1,2,2), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_283 : checkExact denseCheck 13 6 [(1,2,1), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_284 : checkExact denseCheck 14 6 [(1,2,0), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_285 : checkExact denseCheck 15 6 [(1,1,2), (0,1,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_286 : checkExact denseCheck 16 6 [(1,1,0), (0,1,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_287 : checkExact denseCheck 17 6 [(1,0,2), (0,1,1)] [(1,1,0), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_288 : checkExact denseCheck 18 6 [(1,0,1), (0,1,1)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_289 : checkExact denseCheck 19 6 [(1,0,0), (0,1,1)] [(1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_290 : checkExact denseCheck 20 6 [(0,2,2), (0,1,1)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_291 : checkExact denseCheck 21 6 [(0,2,0), (0,1,1)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_292 : checkExact denseCheck 11 7 [(0,1,0)] [(2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_293 : checkExact denseCheck 11 6 [(2,0,1), (0,1,0)] [(2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_294 : checkExact denseCheck 12 6 [(2,0,0), (0,1,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_295 : checkExact denseCheck 13 6 [(1,2,2), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_296 : checkExact denseCheck 14 6 [(1,2,1), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_297 : checkExact denseCheck 15 6 [(1,2,0), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_298 : checkExact denseCheck 16 6 [(1,1,2), (0,1,0)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_299 : checkExact denseCheck 17 6 [(1,1,1), (0,1,0)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_300 : checkExact denseCheck 18 6 [(1,0,2), (0,1,0)] [(1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_301 : checkExact denseCheck 19 6 [(1,0,1), (0,1,0)] [(1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_302 : checkExact denseCheck 20 6 [(1,0,0), (0,1,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_303 : checkExact denseCheck 21 6 [(0,2,2), (0,1,0)] [(1,0,0), (1,0,1), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_304 : checkExact denseCheck 22 6 [(0,2,1), (0,1,0)] [(1,0,0), (1,0,1), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_305 : checkExact denseCheck 10 7 [(0,0,2)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_306 : checkExact denseCheck 10 6 [(2,0,1), (0,0,2)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_307 : checkExact denseCheck 11 6 [(2,0,0), (0,0,2)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_308 : checkExact denseCheck 12 6 [(1,2,2), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_309 : checkExact denseCheck 13 6 [(1,2,1), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_310 : checkExact denseCheck 14 6 [(1,2,0), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_311 : checkExact denseCheck 15 6 [(1,1,2), (0,0,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_312 : checkExact denseCheck 16 6 [(1,1,1), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_313 : checkExact denseCheck 17 6 [(1,1,0), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_314 : checkExact denseCheck 18 6 [(1,0,1), (0,0,2)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_315 : checkExact denseCheck 19 6 [(1,0,0), (0,0,2)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_316 : checkExact denseCheck 20 6 [(0,2,1), (0,0,2)] [(1,0,0), (1,0,1), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_317 : checkExact denseCheck 21 6 [(0,2,0), (0,0,2)] [(1,0,0), (1,0,1), (1,1,0), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_318 : checkExact denseCheck 22 6 [(0,1,1), (0,0,2)] [(0,2,0), (1,0,0), (1,0,1), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_319 : checkExact denseCheck 23 6 [(0,1,0), (0,0,2)] [(0,2,1), (1,0,0), (1,0,1), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_320 : checkExact denseCheck 11 7 [(0,0,1)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_321 : checkExact denseCheck 11 6 [(2,0,2), (0,0,1)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_322 : checkExact denseCheck 12 6 [(2,0,0), (0,0,1)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_323 : checkExact denseCheck 13 6 [(1,2,2), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_324 : checkExact denseCheck 14 6 [(1,2,1), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_325 : checkExact denseCheck 15 6 [(1,2,0), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_326 : checkExact denseCheck 16 6 [(1,1,2), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_327 : checkExact denseCheck 17 6 [(1,1,1), (0,0,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_328 : checkExact denseCheck 18 6 [(1,1,0), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_329 : checkExact denseCheck 19 6 [(1,0,2), (0,0,1)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_330 : checkExact denseCheck 20 6 [(1,0,0), (0,0,1)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_331 : checkExact denseCheck 21 6 [(0,2,2), (0,0,1)] [(1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_332 : checkExact denseCheck 22 6 [(0,2,0), (0,0,1)] [(1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_333 : checkExact denseCheck 23 6 [(0,1,2), (0,0,1)] [(0,2,0), (1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_334 : checkExact denseCheck 24 6 [(0,1,0), (0,0,1)] [(0,2,2), (1,0,0), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_335 : checkExact denseCheck 12 7 [(0,0,0)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_336 : checkExact denseCheck 12 6 [(2,0,2), (0,0,0)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_337 : checkExact denseCheck 13 6 [(2,0,1), (0,0,0)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_338 : checkExact denseCheck 14 6 [(1,2,2), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_339 : checkExact denseCheck 15 6 [(1,2,1), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_340 : checkExact denseCheck 16 6 [(1,2,0), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_341 : checkExact denseCheck 17 6 [(1,1,2), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_342 : checkExact denseCheck 18 6 [(1,1,1), (0,0,0)] [(1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_343 : checkExact denseCheck 19 6 [(1,1,0), (0,0,0)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_344 : checkExact denseCheck 20 6 [(1,0,2), (0,0,0)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_345 : checkExact denseCheck 21 6 [(1,0,1), (0,0,0)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_346 : checkExact denseCheck 22 6 [(0,2,2), (0,0,0)] [(1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_347 : checkExact denseCheck 23 6 [(0,2,1), (0,0,0)] [(1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_348 : checkExact denseCheck 24 6 [(0,1,2), (0,0,0)] [(0,2,1), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_349 : checkExact denseCheck 25 6 [(0,1,1), (0,0,0)] [(0,2,2), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_exact_8 : checkExact denseCheck 27 8 [] allCoordinates = true :=
  (checkExact_step _ 26 7 _ _ _ (checkExact_step _ 25 7 _ _ _ (checkExact_step _ 24 7 _ _ _ (checkExact_step _ 23 7 _ _ _ (checkExact_step _ 22 7 _ _ _ (checkExact_step _ 21 7 _ _ _ (checkExact_step _ 20 7 _ _ _ (checkExact_step _ 19 7 _ _ _ (checkExact_step _ 18 7 _ _ _ (checkExact_step _ 17 7 _ _ _ (checkExact_step _ 16 7 _ _ _ (checkExact_step _ 15 7 _ _ _ (checkExact_step _ 14 7 _ _ _ (checkExact_step _ 13 7 _ _ _ (checkExact_step _ 12 7 _ _ _ (checkExact_step _ 11 7 _ _ _ (checkExact_step _ 10 7 _ _ _ (checkExact_step _ 9 7 _ _ _ (checkExact_step _ 8 7 _ _ _ (checkExact_step _ 7 7 _ _ _ dense_chunk_185 dense_chunk_186) dense_chunk_187) (checkExact_step _ 8 6 _ _ _ (checkExact_step _ 7 6 _ _ _ dense_chunk_188 dense_chunk_189) dense_chunk_190)) (checkExact_step _ 9 6 _ _ _ (checkExact_step _ 8 6 _ _ _ dense_chunk_191 dense_chunk_192) dense_chunk_193)) (checkExact_step _ 10 6 _ _ _ (checkExact_step _ 9 6 _ _ _ dense_chunk_194 dense_chunk_195) dense_chunk_196)) (checkExact_step _ 11 6 _ _ _ (checkExact_step _ 10 6 _ _ _ (checkExact_step _ 9 6 _ _ _ (checkExact_step _ 8 6 _ _ _ dense_chunk_197 dense_chunk_198) dense_chunk_199) dense_chunk_200) dense_chunk_201)) (checkExact_step _ 12 6 _ _ _ (checkExact_step _ 11 6 _ _ _ (checkExact_step _ 10 6 _ _ _ (checkExact_step _ 9 6 _ _ _ dense_chunk_202 dense_chunk_203) dense_chunk_204) dense_chunk_205) dense_chunk_206)) (checkExact_step _ 13 6 _ _ _ (checkExact_step _ 12 6 _ _ _ (checkExact_step _ 11 6 _ _ _ (checkExact_step _ 10 6 _ _ _ dense_chunk_207 dense_chunk_208) dense_chunk_209) dense_chunk_210) dense_chunk_211)) (checkExact_step _ 14 6 _ _ _ (checkExact_step _ 13 6 _ _ _ (checkExact_step _ 12 6 _ _ _ (checkExact_step _ 11 6 _ _ _ (checkExact_step _ 10 6 _ _ _ (checkExact_step _ 9 6 _ _ _ dense_chunk_212 dense_chunk_213) dense_chunk_214) dense_chunk_215) dense_chunk_216) dense_chunk_217) dense_chunk_218)) (checkExact_step _ 15 6 _ _ _ (checkExact_step _ 14 6 _ _ _ (checkExact_step _ 13 6 _ _ _ (checkExact_step _ 12 6 _ _ _ (checkExact_step _ 11 6 _ _ _ (checkExact_step _ 10 6 _ _ _ dense_chunk_219 dense_chunk_220) dense_chunk_221) dense_chunk_222) dense_chunk_223) dense_chunk_224) dense_chunk_225)) (checkExact_step _ 16 6 _ _ _ (checkExact_step _ 15 6 _ _ _ (checkExact_step _ 14 6 _ _ _ (checkExact_step _ 13 6 _ _ _ (checkExact_step _ 12 6 _ _ _ (checkExact_step _ 11 6 _ _ _ dense_chunk_226 dense_chunk_227) dense_chunk_228) dense_chunk_229) dense_chunk_230) dense_chunk_231) dense_chunk_232)) (checkExact_step _ 17 6 _ _ _ (checkExact_step _ 16 6 _ _ _ (checkExact_step _ 15 6 _ _ _ (checkExact_step _ 14 6 _ _ _ (checkExact_step _ 13 6 _ _ _ (checkExact_step _ 12 6 _ _ _ (checkExact_step _ 11 6 _ _ _ (checkExact_step _ 10 6 _ _ _ (checkExact_step _ 9 6 _ _ _ (checkExact_step _ 8 6 _ _ _ dense_chunk_233 dense_chunk_234) dense_chunk_235) dense_chunk_236) dense_chunk_237) dense_chunk_238) dense_chunk_239) dense_chunk_240) dense_chunk_241) dense_chunk_242) dense_chunk_243)) (checkExact_step _ 18 6 _ _ _ (checkExact_step _ 17 6 _ _ _ (checkExact_step _ 16 6 _ _ _ (checkExact_step _ 15 6 _ _ _ (checkExact_step _ 14 6 _ _ _ (checkExact_step _ 13 6 _ _ _ (checkExact_step _ 12 6 _ _ _ (checkExact_step _ 11 6 _ _ _ (checkExact_step _ 10 6 _ _ _ (checkExact_step _ 9 6 _ _ _ dense_chunk_244 dense_chunk_245) dense_chunk_246) dense_chunk_247) dense_chunk_248) dense_chunk_249) dense_chunk_250) dense_chunk_251) dense_chunk_252) dense_chunk_253) dense_chunk_254)) (checkExact_step _ 19 6 _ _ _ (checkExact_step _ 18 6 _ _ _ (checkExact_step _ 17 6 _ _ _ (checkExact_step _ 16 6 _ _ _ (checkExact_step _ 15 6 _ _ _ (checkExact_step _ 14 6 _ _ _ (checkExact_step _ 13 6 _ _ _ (checkExact_step _ 12 6 _ _ _ (checkExact_step _ 11 6 _ _ _ (checkExact_step _ 10 6 _ _ _ dense_chunk_255 dense_chunk_256) dense_chunk_257) dense_chunk_258) dense_chunk_259) dense_chunk_260) dense_chunk_261) dense_chunk_262) dense_chunk_263) dense_chunk_264) dense_chunk_265)) (checkExact_step _ 20 6 _ _ _ (checkExact_step _ 19 6 _ _ _ (checkExact_step _ 18 6 _ _ _ (checkExact_step _ 17 6 _ _ _ (checkExact_step _ 16 6 _ _ _ (checkExact_step _ 15 6 _ _ _ (checkExact_step _ 14 6 _ _ _ (checkExact_step _ 13 6 _ _ _ (checkExact_step _ 12 6 _ _ _ (checkExact_step _ 11 6 _ _ _ (checkExact_step _ 10 6 _ _ _ (checkExact_step _ 9 6 _ _ _ dense_chunk_266 dense_chunk_267) dense_chunk_268) dense_chunk_269) dense_chunk_270) dense_chunk_271) dense_chunk_272) dense_chunk_273) dense_chunk_274) dense_chunk_275) dense_chunk_276) dense_chunk_277) dense_chunk_278)) (checkExact_step _ 21 6 _ _ _ (checkExact_step _ 20 6 _ _ _ (checkExact_step _ 19 6 _ _ _ (checkExact_step _ 18 6 _ _ _ (checkExact_step _ 17 6 _ _ _ (checkExact_step _ 16 6 _ _ _ (checkExact_step _ 15 6 _ _ _ (checkExact_step _ 14 6 _ _ _ (checkExact_step _ 13 6 _ _ _ (checkExact_step _ 12 6 _ _ _ (checkExact_step _ 11 6 _ _ _ (checkExact_step _ 10 6 _ _ _ dense_chunk_279 dense_chunk_280) dense_chunk_281) dense_chunk_282) dense_chunk_283) dense_chunk_284) dense_chunk_285) dense_chunk_286) dense_chunk_287) dense_chunk_288) dense_chunk_289) dense_chunk_290) dense_chunk_291)) (checkExact_step _ 22 6 _ _ _ (checkExact_step _ 21 6 _ _ _ (checkExact_step _ 20 6 _ _ _ (checkExact_step _ 19 6 _ _ _ (checkExact_step _ 18 6 _ _ _ (checkExact_step _ 17 6 _ _ _ (checkExact_step _ 16 6 _ _ _ (checkExact_step _ 15 6 _ _ _ (checkExact_step _ 14 6 _ _ _ (checkExact_step _ 13 6 _ _ _ (checkExact_step _ 12 6 _ _ _ (checkExact_step _ 11 6 _ _ _ dense_chunk_292 dense_chunk_293) dense_chunk_294) dense_chunk_295) dense_chunk_296) dense_chunk_297) dense_chunk_298) dense_chunk_299) dense_chunk_300) dense_chunk_301) dense_chunk_302) dense_chunk_303) dense_chunk_304)) (checkExact_step _ 23 6 _ _ _ (checkExact_step _ 22 6 _ _ _ (checkExact_step _ 21 6 _ _ _ (checkExact_step _ 20 6 _ _ _ (checkExact_step _ 19 6 _ _ _ (checkExact_step _ 18 6 _ _ _ (checkExact_step _ 17 6 _ _ _ (checkExact_step _ 16 6 _ _ _ (checkExact_step _ 15 6 _ _ _ (checkExact_step _ 14 6 _ _ _ (checkExact_step _ 13 6 _ _ _ (checkExact_step _ 12 6 _ _ _ (checkExact_step _ 11 6 _ _ _ (checkExact_step _ 10 6 _ _ _ dense_chunk_305 dense_chunk_306) dense_chunk_307) dense_chunk_308) dense_chunk_309) dense_chunk_310) dense_chunk_311) dense_chunk_312) dense_chunk_313) dense_chunk_314) dense_chunk_315) dense_chunk_316) dense_chunk_317) dense_chunk_318) dense_chunk_319)) (checkExact_step _ 24 6 _ _ _ (checkExact_step _ 23 6 _ _ _ (checkExact_step _ 22 6 _ _ _ (checkExact_step _ 21 6 _ _ _ (checkExact_step _ 20 6 _ _ _ (checkExact_step _ 19 6 _ _ _ (checkExact_step _ 18 6 _ _ _ (checkExact_step _ 17 6 _ _ _ (checkExact_step _ 16 6 _ _ _ (checkExact_step _ 15 6 _ _ _ (checkExact_step _ 14 6 _ _ _ (checkExact_step _ 13 6 _ _ _ (checkExact_step _ 12 6 _ _ _ (checkExact_step _ 11 6 _ _ _ dense_chunk_320 dense_chunk_321) dense_chunk_322) dense_chunk_323) dense_chunk_324) dense_chunk_325) dense_chunk_326) dense_chunk_327) dense_chunk_328) dense_chunk_329) dense_chunk_330) dense_chunk_331) dense_chunk_332) dense_chunk_333) dense_chunk_334)) (checkExact_step _ 25 6 _ _ _ (checkExact_step _ 24 6 _ _ _ (checkExact_step _ 23 6 _ _ _ (checkExact_step _ 22 6 _ _ _ (checkExact_step _ 21 6 _ _ _ (checkExact_step _ 20 6 _ _ _ (checkExact_step _ 19 6 _ _ _ (checkExact_step _ 18 6 _ _ _ (checkExact_step _ 17 6 _ _ _ (checkExact_step _ 16 6 _ _ _ (checkExact_step _ 15 6 _ _ _ (checkExact_step _ 14 6 _ _ _ (checkExact_step _ 13 6 _ _ _ (checkExact_step _ 12 6 _ _ _ dense_chunk_335 dense_chunk_336) dense_chunk_337) dense_chunk_338) dense_chunk_339) dense_chunk_340) dense_chunk_341) dense_chunk_342) dense_chunk_343) dense_chunk_344) dense_chunk_345) dense_chunk_346) dense_chunk_347) dense_chunk_348) dense_chunk_349))

private theorem dense_chunk_351 : checkExact denseCheck 8 9 [] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_352 : checkExact denseCheck 8 8 [(2,0,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_353 : checkExact denseCheck 8 8 [(1,2,2)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_354 : checkExact denseCheck 8 7 [(2,0,0), (1,2,2)] [(2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_355 : checkExact denseCheck 9 8 [(1,2,1)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_356 : checkExact denseCheck 9 7 [(2,0,0), (1,2,1)] [(2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_357 : checkExact denseCheck 10 8 [(1,2,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_358 : checkExact denseCheck 10 7 [(2,0,0), (1,2,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_359 : checkExact denseCheck 9 8 [(1,1,2)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_360 : checkExact denseCheck 9 7 [(2,0,0), (1,1,2)] [(2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_361 : checkExact denseCheck 10 7 [(1,2,1), (1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_362 : checkExact denseCheck 11 7 [(1,2,0), (1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_363 : checkExact denseCheck 10 8 [(1,1,1)] [(2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_364 : checkExact denseCheck 10 7 [(2,0,0), (1,1,1)] [(2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_365 : checkExact denseCheck 11 7 [(1,2,2), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_366 : checkExact denseCheck 12 7 [(1,2,0), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_367 : checkExact denseCheck 11 8 [(1,1,0)] [(2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_368 : checkExact denseCheck 11 7 [(2,0,0), (1,1,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_369 : checkExact denseCheck 12 7 [(1,2,2), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_370 : checkExact denseCheck 13 7 [(1,2,1), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_371 : checkExact denseCheck 10 8 [(1,0,2)] [(2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_372 : checkExact denseCheck 10 7 [(2,0,0), (1,0,2)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_373 : checkExact denseCheck 11 7 [(1,2,1), (1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_374 : checkExact denseCheck 12 7 [(1,2,0), (1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_375 : checkExact denseCheck 13 7 [(1,1,1), (1,0,2)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_376 : checkExact denseCheck 14 7 [(1,1,0), (1,0,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_377 : checkExact denseCheck 11 8 [(1,0,1)] [(2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_378 : checkExact denseCheck 11 7 [(2,0,0), (1,0,1)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_379 : checkExact denseCheck 12 7 [(1,2,2), (1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_380 : checkExact denseCheck 13 7 [(1,2,0), (1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_381 : checkExact denseCheck 14 7 [(1,1,2), (1,0,1)] [(1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_382 : checkExact denseCheck 15 7 [(1,1,0), (1,0,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_383 : checkExact denseCheck 12 8 [(1,0,0)] [(2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_384 : checkExact denseCheck 12 7 [(2,0,1), (1,0,0)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_385 : checkExact denseCheck 13 7 [(1,2,2), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_386 : checkExact denseCheck 14 7 [(1,2,1), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_387 : checkExact denseCheck 15 7 [(1,1,2), (1,0,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_388 : checkExact denseCheck 16 7 [(1,1,1), (1,0,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_389 : checkExact denseCheck 9 8 [(0,2,2)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_390 : checkExact denseCheck 9 7 [(2,0,0), (0,2,2)] [(2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_391 : checkExact denseCheck 10 7 [(1,2,1), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem dense_chunk_392 : checkExact denseCheck 11 7 [(1,2,0), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_393 : checkExact denseCheck 12 7 [(1,1,2), (0,2,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_394 : checkExact denseCheck 13 7 [(1,1,1), (0,2,2)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_395 : checkExact denseCheck 14 7 [(1,1,0), (0,2,2)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_396 : checkExact denseCheck 15 7 [(1,0,2), (0,2,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_397 : checkExact denseCheck 16 7 [(1,0,1), (0,2,2)] [(1,1,0), (1,1,2), (1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_398 : checkExact denseCheck 17 7 [(1,0,0), (0,2,2)] [(1,1,1), (1,1,2), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_399 : checkExact denseCheck 10 8 [(0,2,1)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_400 : checkExact denseCheck 10 7 [(2,0,0), (0,2,1)] [(2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_401 : checkExact denseCheck 11 7 [(1,2,2), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem dense_chunk_402 : checkExact denseCheck 12 7 [(1,2,0), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_403 : checkExact denseCheck 13 7 [(1,1,2), (0,2,1)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_404 : checkExact denseCheck 14 7 [(1,1,1), (0,2,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_405 : checkExact denseCheck 15 7 [(1,1,0), (0,2,1)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_406 : checkExact denseCheck 16 7 [(1,0,2), (0,2,1)] [(1,1,0), (1,1,1), (1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_407 : checkExact denseCheck 17 7 [(1,0,1), (0,2,1)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_408 : checkExact denseCheck 18 7 [(1,0,0), (0,2,1)] [(1,1,1), (1,1,2), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_409 : checkExact denseCheck 11 8 [(0,2,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_410 : checkExact denseCheck 11 7 [(2,0,0), (0,2,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_411 : checkExact denseCheck 12 7 [(1,2,2), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_412 : checkExact denseCheck 13 7 [(1,2,1), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_413 : checkExact denseCheck 14 7 [(1,1,2), (0,2,0)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_414 : checkExact denseCheck 15 7 [(1,1,1), (0,2,0)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_415 : checkExact denseCheck 16 7 [(1,1,0), (0,2,0)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_416 : checkExact denseCheck 17 7 [(1,0,2), (0,2,0)] [(1,1,0), (1,1,1), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_417 : checkExact denseCheck 18 7 [(1,0,1), (0,2,0)] [(1,1,0), (1,1,2), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_418 : checkExact denseCheck 19 7 [(1,0,0), (0,2,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_419 : checkExact denseCheck 10 8 [(0,1,2)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_420 : checkExact denseCheck 10 7 [(2,0,0), (0,1,2)] [(2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_421 : checkExact denseCheck 11 7 [(1,2,2), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_422 : checkExact denseCheck 12 7 [(1,2,1), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_423 : checkExact denseCheck 13 7 [(1,2,0), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_424 : checkExact denseCheck 14 7 [(1,1,1), (0,1,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_425 : checkExact denseCheck 15 7 [(1,1,0), (0,1,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_426 : checkExact denseCheck 16 7 [(1,0,2), (0,1,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_427 : checkExact denseCheck 17 7 [(1,0,1), (0,1,2)] [(1,1,0), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_428 : checkExact denseCheck 18 7 [(1,0,0), (0,1,2)] [(1,1,1), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_429 : checkExact denseCheck 19 7 [(0,2,1), (0,1,2)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_430 : checkExact denseCheck 20 7 [(0,2,0), (0,1,2)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_431 : checkExact denseCheck 11 8 [(0,1,1)] [(2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_432 : checkExact denseCheck 11 7 [(2,0,0), (0,1,1)] [(2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_433 : checkExact denseCheck 12 7 [(1,2,2), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_434 : checkExact denseCheck 13 7 [(1,2,1), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_435 : checkExact denseCheck 14 7 [(1,2,0), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_436 : checkExact denseCheck 15 7 [(1,1,2), (0,1,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_437 : checkExact denseCheck 16 7 [(1,1,0), (0,1,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_438 : checkExact denseCheck 17 7 [(1,0,2), (0,1,1)] [(1,1,0), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_439 : checkExact denseCheck 18 7 [(1,0,1), (0,1,1)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_440 : checkExact denseCheck 19 7 [(1,0,0), (0,1,1)] [(1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_441 : checkExact denseCheck 20 7 [(0,2,2), (0,1,1)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_442 : checkExact denseCheck 21 7 [(0,2,0), (0,1,1)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_443 : checkExact denseCheck 12 8 [(0,1,0)] [(2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_444 : checkExact denseCheck 12 7 [(2,0,0), (0,1,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_445 : checkExact denseCheck 13 7 [(1,2,2), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_446 : checkExact denseCheck 14 7 [(1,2,1), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_447 : checkExact denseCheck 15 7 [(1,2,0), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_448 : checkExact denseCheck 16 7 [(1,1,2), (0,1,0)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_449 : checkExact denseCheck 17 7 [(1,1,1), (0,1,0)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_450 : checkExact denseCheck 18 7 [(1,0,2), (0,1,0)] [(1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_451 : checkExact denseCheck 19 7 [(1,0,1), (0,1,0)] [(1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_452 : checkExact denseCheck 20 7 [(1,0,0), (0,1,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_453 : checkExact denseCheck 21 7 [(0,2,2), (0,1,0)] [(1,0,0), (1,0,1), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_454 : checkExact denseCheck 22 7 [(0,2,1), (0,1,0)] [(1,0,0), (1,0,1), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_455 : checkExact denseCheck 11 8 [(0,0,2)] [(2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_456 : checkExact denseCheck 11 7 [(2,0,0), (0,0,2)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_457 : checkExact denseCheck 12 7 [(1,2,2), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_458 : checkExact denseCheck 13 7 [(1,2,1), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_459 : checkExact denseCheck 14 7 [(1,2,0), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_460 : checkExact denseCheck 15 7 [(1,1,2), (0,0,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_461 : checkExact denseCheck 16 7 [(1,1,1), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_462 : checkExact denseCheck 17 7 [(1,1,0), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_463 : checkExact denseCheck 18 7 [(1,0,1), (0,0,2)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_464 : checkExact denseCheck 19 7 [(1,0,0), (0,0,2)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_465 : checkExact denseCheck 20 7 [(0,2,1), (0,0,2)] [(1,0,0), (1,0,1), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_466 : checkExact denseCheck 21 7 [(0,2,0), (0,0,2)] [(1,0,0), (1,0,1), (1,1,0), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_467 : checkExact denseCheck 22 7 [(0,1,1), (0,0,2)] [(0,2,0), (1,0,0), (1,0,1), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_468 : checkExact denseCheck 23 7 [(0,1,0), (0,0,2)] [(0,2,1), (1,0,0), (1,0,1), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_469 : checkExact denseCheck 12 8 [(0,0,1)] [(2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_470 : checkExact denseCheck 12 7 [(2,0,0), (0,0,1)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_471 : checkExact denseCheck 13 7 [(1,2,2), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_472 : checkExact denseCheck 14 7 [(1,2,1), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_473 : checkExact denseCheck 15 7 [(1,2,0), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_474 : checkExact denseCheck 16 7 [(1,1,2), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_475 : checkExact denseCheck 17 7 [(1,1,1), (0,0,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_476 : checkExact denseCheck 18 7 [(1,1,0), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_477 : checkExact denseCheck 19 7 [(1,0,2), (0,0,1)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_478 : checkExact denseCheck 20 7 [(1,0,0), (0,0,1)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_479 : checkExact denseCheck 21 7 [(0,2,2), (0,0,1)] [(1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_480 : checkExact denseCheck 22 7 [(0,2,0), (0,0,1)] [(1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_481 : checkExact denseCheck 23 7 [(0,1,2), (0,0,1)] [(0,2,0), (1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_482 : checkExact denseCheck 24 7 [(0,1,0), (0,0,1)] [(0,2,2), (1,0,0), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_483 : checkExact denseCheck 13 8 [(0,0,0)] [(2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_484 : checkExact denseCheck 13 7 [(2,0,1), (0,0,0)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_485 : checkExact denseCheck 14 7 [(1,2,2), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_486 : checkExact denseCheck 15 7 [(1,2,1), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_487 : checkExact denseCheck 16 7 [(1,2,0), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_488 : checkExact denseCheck 17 7 [(1,1,2), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_489 : checkExact denseCheck 18 7 [(1,1,1), (0,0,0)] [(1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_490 : checkExact denseCheck 19 7 [(1,1,0), (0,0,0)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_491 : checkExact denseCheck 20 7 [(1,0,2), (0,0,0)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_492 : checkExact denseCheck 21 7 [(1,0,1), (0,0,0)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_493 : checkExact denseCheck 22 7 [(0,2,2), (0,0,0)] [(1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_494 : checkExact denseCheck 23 7 [(0,2,1), (0,0,0)] [(1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_495 : checkExact denseCheck 24 7 [(0,1,2), (0,0,0)] [(0,2,1), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_496 : checkExact denseCheck 25 7 [(0,1,1), (0,0,0)] [(0,2,2), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_exact_9 : checkExact denseCheck 27 9 [] allCoordinates = true :=
  (checkExact_step _ 26 8 _ _ _ (checkExact_step _ 25 8 _ _ _ (checkExact_step _ 24 8 _ _ _ (checkExact_step _ 23 8 _ _ _ (checkExact_step _ 22 8 _ _ _ (checkExact_step _ 21 8 _ _ _ (checkExact_step _ 20 8 _ _ _ (checkExact_step _ 19 8 _ _ _ (checkExact_step _ 18 8 _ _ _ (checkExact_step _ 17 8 _ _ _ (checkExact_step _ 16 8 _ _ _ (checkExact_step _ 15 8 _ _ _ (checkExact_step _ 14 8 _ _ _ (checkExact_step _ 13 8 _ _ _ (checkExact_step _ 12 8 _ _ _ (checkExact_step _ 11 8 _ _ _ (checkExact_step _ 10 8 _ _ _ (checkExact_step _ 9 8 _ _ _ (checkExact_step _ 8 8 _ _ _ dense_chunk_351 dense_chunk_352) (checkExact_step _ 8 7 _ _ _ dense_chunk_353 dense_chunk_354)) (checkExact_step _ 9 7 _ _ _ dense_chunk_355 dense_chunk_356)) (checkExact_step _ 10 7 _ _ _ dense_chunk_357 dense_chunk_358)) (checkExact_step _ 11 7 _ _ _ (checkExact_step _ 10 7 _ _ _ (checkExact_step _ 9 7 _ _ _ dense_chunk_359 dense_chunk_360) dense_chunk_361) dense_chunk_362)) (checkExact_step _ 12 7 _ _ _ (checkExact_step _ 11 7 _ _ _ (checkExact_step _ 10 7 _ _ _ dense_chunk_363 dense_chunk_364) dense_chunk_365) dense_chunk_366)) (checkExact_step _ 13 7 _ _ _ (checkExact_step _ 12 7 _ _ _ (checkExact_step _ 11 7 _ _ _ dense_chunk_367 dense_chunk_368) dense_chunk_369) dense_chunk_370)) (checkExact_step _ 14 7 _ _ _ (checkExact_step _ 13 7 _ _ _ (checkExact_step _ 12 7 _ _ _ (checkExact_step _ 11 7 _ _ _ (checkExact_step _ 10 7 _ _ _ dense_chunk_371 dense_chunk_372) dense_chunk_373) dense_chunk_374) dense_chunk_375) dense_chunk_376)) (checkExact_step _ 15 7 _ _ _ (checkExact_step _ 14 7 _ _ _ (checkExact_step _ 13 7 _ _ _ (checkExact_step _ 12 7 _ _ _ (checkExact_step _ 11 7 _ _ _ dense_chunk_377 dense_chunk_378) dense_chunk_379) dense_chunk_380) dense_chunk_381) dense_chunk_382)) (checkExact_step _ 16 7 _ _ _ (checkExact_step _ 15 7 _ _ _ (checkExact_step _ 14 7 _ _ _ (checkExact_step _ 13 7 _ _ _ (checkExact_step _ 12 7 _ _ _ dense_chunk_383 dense_chunk_384) dense_chunk_385) dense_chunk_386) dense_chunk_387) dense_chunk_388)) (checkExact_step _ 17 7 _ _ _ (checkExact_step _ 16 7 _ _ _ (checkExact_step _ 15 7 _ _ _ (checkExact_step _ 14 7 _ _ _ (checkExact_step _ 13 7 _ _ _ (checkExact_step _ 12 7 _ _ _ (checkExact_step _ 11 7 _ _ _ (checkExact_step _ 10 7 _ _ _ (checkExact_step _ 9 7 _ _ _ dense_chunk_389 dense_chunk_390) dense_chunk_391) dense_chunk_392) dense_chunk_393) dense_chunk_394) dense_chunk_395) dense_chunk_396) dense_chunk_397) dense_chunk_398)) (checkExact_step _ 18 7 _ _ _ (checkExact_step _ 17 7 _ _ _ (checkExact_step _ 16 7 _ _ _ (checkExact_step _ 15 7 _ _ _ (checkExact_step _ 14 7 _ _ _ (checkExact_step _ 13 7 _ _ _ (checkExact_step _ 12 7 _ _ _ (checkExact_step _ 11 7 _ _ _ (checkExact_step _ 10 7 _ _ _ dense_chunk_399 dense_chunk_400) dense_chunk_401) dense_chunk_402) dense_chunk_403) dense_chunk_404) dense_chunk_405) dense_chunk_406) dense_chunk_407) dense_chunk_408)) (checkExact_step _ 19 7 _ _ _ (checkExact_step _ 18 7 _ _ _ (checkExact_step _ 17 7 _ _ _ (checkExact_step _ 16 7 _ _ _ (checkExact_step _ 15 7 _ _ _ (checkExact_step _ 14 7 _ _ _ (checkExact_step _ 13 7 _ _ _ (checkExact_step _ 12 7 _ _ _ (checkExact_step _ 11 7 _ _ _ dense_chunk_409 dense_chunk_410) dense_chunk_411) dense_chunk_412) dense_chunk_413) dense_chunk_414) dense_chunk_415) dense_chunk_416) dense_chunk_417) dense_chunk_418)) (checkExact_step _ 20 7 _ _ _ (checkExact_step _ 19 7 _ _ _ (checkExact_step _ 18 7 _ _ _ (checkExact_step _ 17 7 _ _ _ (checkExact_step _ 16 7 _ _ _ (checkExact_step _ 15 7 _ _ _ (checkExact_step _ 14 7 _ _ _ (checkExact_step _ 13 7 _ _ _ (checkExact_step _ 12 7 _ _ _ (checkExact_step _ 11 7 _ _ _ (checkExact_step _ 10 7 _ _ _ dense_chunk_419 dense_chunk_420) dense_chunk_421) dense_chunk_422) dense_chunk_423) dense_chunk_424) dense_chunk_425) dense_chunk_426) dense_chunk_427) dense_chunk_428) dense_chunk_429) dense_chunk_430)) (checkExact_step _ 21 7 _ _ _ (checkExact_step _ 20 7 _ _ _ (checkExact_step _ 19 7 _ _ _ (checkExact_step _ 18 7 _ _ _ (checkExact_step _ 17 7 _ _ _ (checkExact_step _ 16 7 _ _ _ (checkExact_step _ 15 7 _ _ _ (checkExact_step _ 14 7 _ _ _ (checkExact_step _ 13 7 _ _ _ (checkExact_step _ 12 7 _ _ _ (checkExact_step _ 11 7 _ _ _ dense_chunk_431 dense_chunk_432) dense_chunk_433) dense_chunk_434) dense_chunk_435) dense_chunk_436) dense_chunk_437) dense_chunk_438) dense_chunk_439) dense_chunk_440) dense_chunk_441) dense_chunk_442)) (checkExact_step _ 22 7 _ _ _ (checkExact_step _ 21 7 _ _ _ (checkExact_step _ 20 7 _ _ _ (checkExact_step _ 19 7 _ _ _ (checkExact_step _ 18 7 _ _ _ (checkExact_step _ 17 7 _ _ _ (checkExact_step _ 16 7 _ _ _ (checkExact_step _ 15 7 _ _ _ (checkExact_step _ 14 7 _ _ _ (checkExact_step _ 13 7 _ _ _ (checkExact_step _ 12 7 _ _ _ dense_chunk_443 dense_chunk_444) dense_chunk_445) dense_chunk_446) dense_chunk_447) dense_chunk_448) dense_chunk_449) dense_chunk_450) dense_chunk_451) dense_chunk_452) dense_chunk_453) dense_chunk_454)) (checkExact_step _ 23 7 _ _ _ (checkExact_step _ 22 7 _ _ _ (checkExact_step _ 21 7 _ _ _ (checkExact_step _ 20 7 _ _ _ (checkExact_step _ 19 7 _ _ _ (checkExact_step _ 18 7 _ _ _ (checkExact_step _ 17 7 _ _ _ (checkExact_step _ 16 7 _ _ _ (checkExact_step _ 15 7 _ _ _ (checkExact_step _ 14 7 _ _ _ (checkExact_step _ 13 7 _ _ _ (checkExact_step _ 12 7 _ _ _ (checkExact_step _ 11 7 _ _ _ dense_chunk_455 dense_chunk_456) dense_chunk_457) dense_chunk_458) dense_chunk_459) dense_chunk_460) dense_chunk_461) dense_chunk_462) dense_chunk_463) dense_chunk_464) dense_chunk_465) dense_chunk_466) dense_chunk_467) dense_chunk_468)) (checkExact_step _ 24 7 _ _ _ (checkExact_step _ 23 7 _ _ _ (checkExact_step _ 22 7 _ _ _ (checkExact_step _ 21 7 _ _ _ (checkExact_step _ 20 7 _ _ _ (checkExact_step _ 19 7 _ _ _ (checkExact_step _ 18 7 _ _ _ (checkExact_step _ 17 7 _ _ _ (checkExact_step _ 16 7 _ _ _ (checkExact_step _ 15 7 _ _ _ (checkExact_step _ 14 7 _ _ _ (checkExact_step _ 13 7 _ _ _ (checkExact_step _ 12 7 _ _ _ dense_chunk_469 dense_chunk_470) dense_chunk_471) dense_chunk_472) dense_chunk_473) dense_chunk_474) dense_chunk_475) dense_chunk_476) dense_chunk_477) dense_chunk_478) dense_chunk_479) dense_chunk_480) dense_chunk_481) dense_chunk_482)) (checkExact_step _ 25 7 _ _ _ (checkExact_step _ 24 7 _ _ _ (checkExact_step _ 23 7 _ _ _ (checkExact_step _ 22 7 _ _ _ (checkExact_step _ 21 7 _ _ _ (checkExact_step _ 20 7 _ _ _ (checkExact_step _ 19 7 _ _ _ (checkExact_step _ 18 7 _ _ _ (checkExact_step _ 17 7 _ _ _ (checkExact_step _ 16 7 _ _ _ (checkExact_step _ 15 7 _ _ _ (checkExact_step _ 14 7 _ _ _ (checkExact_step _ 13 7 _ _ _ dense_chunk_483 dense_chunk_484) dense_chunk_485) dense_chunk_486) dense_chunk_487) dense_chunk_488) dense_chunk_489) dense_chunk_490) dense_chunk_491) dense_chunk_492) dense_chunk_493) dense_chunk_494) dense_chunk_495) dense_chunk_496))

private theorem dense_chunk_498 : checkExact (fun _ => false) 9 10 [] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_499 : checkExact (fun _ => false) 9 9 [(1,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_500 : checkExact (fun _ => false) 10 9 [(1,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_501 : checkExact (fun _ => false) 11 9 [(1,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_502 : checkExact (fun _ => false) 10 9 [(1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_503 : checkExact (fun _ => false) 10 8 [(1,2,1), (1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_504 : checkExact (fun _ => false) 11 8 [(1,2,0), (1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_505 : checkExact (fun _ => false) 11 9 [(1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_506 : checkExact (fun _ => false) 11 8 [(1,2,2), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_507 : checkExact (fun _ => false) 12 8 [(1,2,0), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_508 : checkExact (fun _ => false) 12 9 [(1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_509 : checkExact (fun _ => false) 12 8 [(1,2,2), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_510 : checkExact (fun _ => false) 13 8 [(1,2,1), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_511 : checkExact (fun _ => false) 11 9 [(1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_512 : checkExact (fun _ => false) 11 8 [(1,2,1), (1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_513 : checkExact (fun _ => false) 12 8 [(1,2,0), (1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_514 : checkExact (fun _ => false) 13 8 [(1,1,1), (1,0,2)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_515 : checkExact (fun _ => false) 14 8 [(1,1,0), (1,0,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_516 : checkExact (fun _ => false) 12 9 [(1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_517 : checkExact (fun _ => false) 12 8 [(1,2,2), (1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_518 : checkExact (fun _ => false) 13 8 [(1,2,0), (1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_519 : checkExact (fun _ => false) 14 8 [(1,1,2), (1,0,1)] [(1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_520 : checkExact (fun _ => false) 15 8 [(1,1,0), (1,0,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_521 : checkExact (fun _ => false) 13 9 [(1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_522 : checkExact (fun _ => false) 13 8 [(1,2,2), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_523 : checkExact (fun _ => false) 14 8 [(1,2,1), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_524 : checkExact (fun _ => false) 15 8 [(1,1,2), (1,0,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_525 : checkExact (fun _ => false) 16 8 [(1,1,1), (1,0,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_526 : checkExact (fun _ => false) 10 9 [(0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_527 : checkExact (fun _ => false) 10 8 [(1,2,1), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem dense_chunk_528 : checkExact (fun _ => false) 11 8 [(1,2,0), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_529 : checkExact (fun _ => false) 12 8 [(1,1,2), (0,2,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_530 : checkExact (fun _ => false) 13 8 [(1,1,1), (0,2,2)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_531 : checkExact (fun _ => false) 14 8 [(1,1,0), (0,2,2)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_532 : checkExact (fun _ => false) 15 8 [(1,0,2), (0,2,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_533 : checkExact (fun _ => false) 16 8 [(1,0,1), (0,2,2)] [(1,1,0), (1,1,2), (1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_534 : checkExact (fun _ => false) 17 8 [(1,0,0), (0,2,2)] [(1,1,1), (1,1,2), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_535 : checkExact (fun _ => false) 11 9 [(0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_536 : checkExact (fun _ => false) 11 8 [(1,2,2), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem dense_chunk_537 : checkExact (fun _ => false) 12 8 [(1,2,0), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_538 : checkExact (fun _ => false) 13 8 [(1,1,2), (0,2,1)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_539 : checkExact (fun _ => false) 14 8 [(1,1,1), (0,2,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_540 : checkExact (fun _ => false) 15 8 [(1,1,0), (0,2,1)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_541 : checkExact (fun _ => false) 16 8 [(1,0,2), (0,2,1)] [(1,1,0), (1,1,1), (1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_542 : checkExact (fun _ => false) 17 8 [(1,0,1), (0,2,1)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_543 : checkExact (fun _ => false) 18 8 [(1,0,0), (0,2,1)] [(1,1,1), (1,1,2), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_544 : checkExact (fun _ => false) 12 9 [(0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_545 : checkExact (fun _ => false) 12 8 [(1,2,2), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_546 : checkExact (fun _ => false) 13 8 [(1,2,1), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_547 : checkExact (fun _ => false) 14 8 [(1,1,2), (0,2,0)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_548 : checkExact (fun _ => false) 15 8 [(1,1,1), (0,2,0)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_549 : checkExact (fun _ => false) 16 8 [(1,1,0), (0,2,0)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_550 : checkExact (fun _ => false) 17 8 [(1,0,2), (0,2,0)] [(1,1,0), (1,1,1), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_551 : checkExact (fun _ => false) 18 8 [(1,0,1), (0,2,0)] [(1,1,0), (1,1,2), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_552 : checkExact (fun _ => false) 19 8 [(1,0,0), (0,2,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_553 : checkExact (fun _ => false) 11 9 [(0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_554 : checkExact (fun _ => false) 11 8 [(1,2,2), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_555 : checkExact (fun _ => false) 12 8 [(1,2,1), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_556 : checkExact (fun _ => false) 13 8 [(1,2,0), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_557 : checkExact (fun _ => false) 14 8 [(1,1,1), (0,1,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_558 : checkExact (fun _ => false) 15 8 [(1,1,0), (0,1,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_559 : checkExact (fun _ => false) 16 8 [(1,0,2), (0,1,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_560 : checkExact (fun _ => false) 17 8 [(1,0,1), (0,1,2)] [(1,1,0), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_561 : checkExact (fun _ => false) 18 8 [(1,0,0), (0,1,2)] [(1,1,1), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_562 : checkExact (fun _ => false) 19 8 [(0,2,1), (0,1,2)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_563 : checkExact (fun _ => false) 20 8 [(0,2,0), (0,1,2)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_564 : checkExact (fun _ => false) 12 9 [(0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_565 : checkExact (fun _ => false) 12 8 [(1,2,2), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_566 : checkExact (fun _ => false) 13 8 [(1,2,1), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_567 : checkExact (fun _ => false) 14 8 [(1,2,0), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_568 : checkExact (fun _ => false) 15 8 [(1,1,2), (0,1,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_569 : checkExact (fun _ => false) 16 8 [(1,1,0), (0,1,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_570 : checkExact (fun _ => false) 17 8 [(1,0,2), (0,1,1)] [(1,1,0), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_571 : checkExact (fun _ => false) 18 8 [(1,0,1), (0,1,1)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_572 : checkExact (fun _ => false) 19 8 [(1,0,0), (0,1,1)] [(1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_573 : checkExact (fun _ => false) 20 8 [(0,2,2), (0,1,1)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_574 : checkExact (fun _ => false) 21 8 [(0,2,0), (0,1,1)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_575 : checkExact (fun _ => false) 13 9 [(0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_576 : checkExact (fun _ => false) 13 8 [(1,2,2), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_577 : checkExact (fun _ => false) 14 8 [(1,2,1), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_578 : checkExact (fun _ => false) 15 8 [(1,2,0), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_579 : checkExact (fun _ => false) 16 8 [(1,1,2), (0,1,0)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_580 : checkExact (fun _ => false) 17 8 [(1,1,1), (0,1,0)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_581 : checkExact (fun _ => false) 18 8 [(1,0,2), (0,1,0)] [(1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_582 : checkExact (fun _ => false) 19 8 [(1,0,1), (0,1,0)] [(1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_583 : checkExact (fun _ => false) 20 8 [(1,0,0), (0,1,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_584 : checkExact (fun _ => false) 21 8 [(0,2,2), (0,1,0)] [(1,0,0), (1,0,1), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_585 : checkExact (fun _ => false) 22 8 [(0,2,1), (0,1,0)] [(1,0,0), (1,0,1), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_586 : checkExact (fun _ => false) 12 9 [(0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_587 : checkExact (fun _ => false) 12 8 [(1,2,2), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_588 : checkExact (fun _ => false) 13 8 [(1,2,1), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_589 : checkExact (fun _ => false) 14 8 [(1,2,0), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_590 : checkExact (fun _ => false) 15 8 [(1,1,2), (0,0,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_591 : checkExact (fun _ => false) 16 8 [(1,1,1), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_592 : checkExact (fun _ => false) 17 8 [(1,1,0), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_593 : checkExact (fun _ => false) 18 8 [(1,0,1), (0,0,2)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_594 : checkExact (fun _ => false) 19 8 [(1,0,0), (0,0,2)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_595 : checkExact (fun _ => false) 20 8 [(0,2,1), (0,0,2)] [(1,0,0), (1,0,1), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_596 : checkExact (fun _ => false) 21 8 [(0,2,0), (0,0,2)] [(1,0,0), (1,0,1), (1,1,0), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_597 : checkExact (fun _ => false) 22 8 [(0,1,1), (0,0,2)] [(0,2,0), (1,0,0), (1,0,1), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_598 : checkExact (fun _ => false) 23 8 [(0,1,0), (0,0,2)] [(0,2,1), (1,0,0), (1,0,1), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_599 : checkExact (fun _ => false) 13 9 [(0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_600 : checkExact (fun _ => false) 13 8 [(1,2,2), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_601 : checkExact (fun _ => false) 14 8 [(1,2,1), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_602 : checkExact (fun _ => false) 15 8 [(1,2,0), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_603 : checkExact (fun _ => false) 16 8 [(1,1,2), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_604 : checkExact (fun _ => false) 17 8 [(1,1,1), (0,0,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_605 : checkExact (fun _ => false) 18 8 [(1,1,0), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_606 : checkExact (fun _ => false) 19 8 [(1,0,2), (0,0,1)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_607 : checkExact (fun _ => false) 20 8 [(1,0,0), (0,0,1)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_608 : checkExact (fun _ => false) 21 8 [(0,2,2), (0,0,1)] [(1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_609 : checkExact (fun _ => false) 22 8 [(0,2,0), (0,0,1)] [(1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_610 : checkExact (fun _ => false) 23 8 [(0,1,2), (0,0,1)] [(0,2,0), (1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_611 : checkExact (fun _ => false) 24 8 [(0,1,0), (0,0,1)] [(0,2,2), (1,0,0), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_612 : checkExact (fun _ => false) 14 9 [(0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_613 : checkExact (fun _ => false) 14 8 [(1,2,2), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_614 : checkExact (fun _ => false) 15 8 [(1,2,1), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_615 : checkExact (fun _ => false) 16 8 [(1,2,0), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_616 : checkExact (fun _ => false) 17 8 [(1,1,2), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_617 : checkExact (fun _ => false) 18 8 [(1,1,1), (0,0,0)] [(1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_618 : checkExact (fun _ => false) 19 8 [(1,1,0), (0,0,0)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_619 : checkExact (fun _ => false) 20 8 [(1,0,2), (0,0,0)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_620 : checkExact (fun _ => false) 21 8 [(1,0,1), (0,0,0)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_621 : checkExact (fun _ => false) 22 8 [(0,2,2), (0,0,0)] [(1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem dense_chunk_622 : checkExact (fun _ => false) 23 8 [(0,2,1), (0,0,0)] [(1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_623 : checkExact (fun _ => false) 24 8 [(0,1,2), (0,0,0)] [(0,2,1), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_chunk_624 : checkExact (fun _ => false) 25 8 [(0,1,1), (0,0,0)] [(0,2,2), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem dense_exact_10 : checkExact (fun _ => false) 27 10 [] allCoordinates = true :=
  (checkExact_step _ 26 9 _ _ _ (checkExact_step _ 25 9 _ _ _ (checkExact_step _ 24 9 _ _ _ (checkExact_step _ 23 9 _ _ _ (checkExact_step _ 22 9 _ _ _ (checkExact_step _ 21 9 _ _ _ (checkExact_step _ 20 9 _ _ _ (checkExact_step _ 19 9 _ _ _ (checkExact_step _ 18 9 _ _ _ (checkExact_step _ 17 9 _ _ _ (checkExact_step _ 16 9 _ _ _ (checkExact_step _ 15 9 _ _ _ (checkExact_step _ 14 9 _ _ _ (checkExact_step _ 13 9 _ _ _ (checkExact_step _ 12 9 _ _ _ (checkExact_step _ 11 9 _ _ _ (checkExact_step _ 10 9 _ _ _ (checkExact_step _ 9 9 _ _ _ dense_chunk_498 dense_chunk_499) dense_chunk_500) dense_chunk_501) (checkExact_step _ 11 8 _ _ _ (checkExact_step _ 10 8 _ _ _ dense_chunk_502 dense_chunk_503) dense_chunk_504)) (checkExact_step _ 12 8 _ _ _ (checkExact_step _ 11 8 _ _ _ dense_chunk_505 dense_chunk_506) dense_chunk_507)) (checkExact_step _ 13 8 _ _ _ (checkExact_step _ 12 8 _ _ _ dense_chunk_508 dense_chunk_509) dense_chunk_510)) (checkExact_step _ 14 8 _ _ _ (checkExact_step _ 13 8 _ _ _ (checkExact_step _ 12 8 _ _ _ (checkExact_step _ 11 8 _ _ _ dense_chunk_511 dense_chunk_512) dense_chunk_513) dense_chunk_514) dense_chunk_515)) (checkExact_step _ 15 8 _ _ _ (checkExact_step _ 14 8 _ _ _ (checkExact_step _ 13 8 _ _ _ (checkExact_step _ 12 8 _ _ _ dense_chunk_516 dense_chunk_517) dense_chunk_518) dense_chunk_519) dense_chunk_520)) (checkExact_step _ 16 8 _ _ _ (checkExact_step _ 15 8 _ _ _ (checkExact_step _ 14 8 _ _ _ (checkExact_step _ 13 8 _ _ _ dense_chunk_521 dense_chunk_522) dense_chunk_523) dense_chunk_524) dense_chunk_525)) (checkExact_step _ 17 8 _ _ _ (checkExact_step _ 16 8 _ _ _ (checkExact_step _ 15 8 _ _ _ (checkExact_step _ 14 8 _ _ _ (checkExact_step _ 13 8 _ _ _ (checkExact_step _ 12 8 _ _ _ (checkExact_step _ 11 8 _ _ _ (checkExact_step _ 10 8 _ _ _ dense_chunk_526 dense_chunk_527) dense_chunk_528) dense_chunk_529) dense_chunk_530) dense_chunk_531) dense_chunk_532) dense_chunk_533) dense_chunk_534)) (checkExact_step _ 18 8 _ _ _ (checkExact_step _ 17 8 _ _ _ (checkExact_step _ 16 8 _ _ _ (checkExact_step _ 15 8 _ _ _ (checkExact_step _ 14 8 _ _ _ (checkExact_step _ 13 8 _ _ _ (checkExact_step _ 12 8 _ _ _ (checkExact_step _ 11 8 _ _ _ dense_chunk_535 dense_chunk_536) dense_chunk_537) dense_chunk_538) dense_chunk_539) dense_chunk_540) dense_chunk_541) dense_chunk_542) dense_chunk_543)) (checkExact_step _ 19 8 _ _ _ (checkExact_step _ 18 8 _ _ _ (checkExact_step _ 17 8 _ _ _ (checkExact_step _ 16 8 _ _ _ (checkExact_step _ 15 8 _ _ _ (checkExact_step _ 14 8 _ _ _ (checkExact_step _ 13 8 _ _ _ (checkExact_step _ 12 8 _ _ _ dense_chunk_544 dense_chunk_545) dense_chunk_546) dense_chunk_547) dense_chunk_548) dense_chunk_549) dense_chunk_550) dense_chunk_551) dense_chunk_552)) (checkExact_step _ 20 8 _ _ _ (checkExact_step _ 19 8 _ _ _ (checkExact_step _ 18 8 _ _ _ (checkExact_step _ 17 8 _ _ _ (checkExact_step _ 16 8 _ _ _ (checkExact_step _ 15 8 _ _ _ (checkExact_step _ 14 8 _ _ _ (checkExact_step _ 13 8 _ _ _ (checkExact_step _ 12 8 _ _ _ (checkExact_step _ 11 8 _ _ _ dense_chunk_553 dense_chunk_554) dense_chunk_555) dense_chunk_556) dense_chunk_557) dense_chunk_558) dense_chunk_559) dense_chunk_560) dense_chunk_561) dense_chunk_562) dense_chunk_563)) (checkExact_step _ 21 8 _ _ _ (checkExact_step _ 20 8 _ _ _ (checkExact_step _ 19 8 _ _ _ (checkExact_step _ 18 8 _ _ _ (checkExact_step _ 17 8 _ _ _ (checkExact_step _ 16 8 _ _ _ (checkExact_step _ 15 8 _ _ _ (checkExact_step _ 14 8 _ _ _ (checkExact_step _ 13 8 _ _ _ (checkExact_step _ 12 8 _ _ _ dense_chunk_564 dense_chunk_565) dense_chunk_566) dense_chunk_567) dense_chunk_568) dense_chunk_569) dense_chunk_570) dense_chunk_571) dense_chunk_572) dense_chunk_573) dense_chunk_574)) (checkExact_step _ 22 8 _ _ _ (checkExact_step _ 21 8 _ _ _ (checkExact_step _ 20 8 _ _ _ (checkExact_step _ 19 8 _ _ _ (checkExact_step _ 18 8 _ _ _ (checkExact_step _ 17 8 _ _ _ (checkExact_step _ 16 8 _ _ _ (checkExact_step _ 15 8 _ _ _ (checkExact_step _ 14 8 _ _ _ (checkExact_step _ 13 8 _ _ _ dense_chunk_575 dense_chunk_576) dense_chunk_577) dense_chunk_578) dense_chunk_579) dense_chunk_580) dense_chunk_581) dense_chunk_582) dense_chunk_583) dense_chunk_584) dense_chunk_585)) (checkExact_step _ 23 8 _ _ _ (checkExact_step _ 22 8 _ _ _ (checkExact_step _ 21 8 _ _ _ (checkExact_step _ 20 8 _ _ _ (checkExact_step _ 19 8 _ _ _ (checkExact_step _ 18 8 _ _ _ (checkExact_step _ 17 8 _ _ _ (checkExact_step _ 16 8 _ _ _ (checkExact_step _ 15 8 _ _ _ (checkExact_step _ 14 8 _ _ _ (checkExact_step _ 13 8 _ _ _ (checkExact_step _ 12 8 _ _ _ dense_chunk_586 dense_chunk_587) dense_chunk_588) dense_chunk_589) dense_chunk_590) dense_chunk_591) dense_chunk_592) dense_chunk_593) dense_chunk_594) dense_chunk_595) dense_chunk_596) dense_chunk_597) dense_chunk_598)) (checkExact_step _ 24 8 _ _ _ (checkExact_step _ 23 8 _ _ _ (checkExact_step _ 22 8 _ _ _ (checkExact_step _ 21 8 _ _ _ (checkExact_step _ 20 8 _ _ _ (checkExact_step _ 19 8 _ _ _ (checkExact_step _ 18 8 _ _ _ (checkExact_step _ 17 8 _ _ _ (checkExact_step _ 16 8 _ _ _ (checkExact_step _ 15 8 _ _ _ (checkExact_step _ 14 8 _ _ _ (checkExact_step _ 13 8 _ _ _ dense_chunk_599 dense_chunk_600) dense_chunk_601) dense_chunk_602) dense_chunk_603) dense_chunk_604) dense_chunk_605) dense_chunk_606) dense_chunk_607) dense_chunk_608) dense_chunk_609) dense_chunk_610) dense_chunk_611)) (checkExact_step _ 25 8 _ _ _ (checkExact_step _ 24 8 _ _ _ (checkExact_step _ 23 8 _ _ _ (checkExact_step _ 22 8 _ _ _ (checkExact_step _ 21 8 _ _ _ (checkExact_step _ 20 8 _ _ _ (checkExact_step _ 19 8 _ _ _ (checkExact_step _ 18 8 _ _ _ (checkExact_step _ 17 8 _ _ _ (checkExact_step _ 16 8 _ _ _ (checkExact_step _ 15 8 _ _ _ (checkExact_step _ 14 8 _ _ _ dense_chunk_612 dense_chunk_613) dense_chunk_614) dense_chunk_615) dense_chunk_616) dense_chunk_617) dense_chunk_618) dense_chunk_619) dense_chunk_620) dense_chunk_621) dense_chunk_622) dense_chunk_623) dense_chunk_624))

end

private theorem coreCompatible_equiv : ∀ a b : CoreTriple,
    CoreCompatible a b ↔ compatible a b = true := by decide +kernel

/-- Every private core with at least seven triples is a relabelling of one of
six explicit cores. The checked witnesses concern the private transversals only. -/
public theorem classify_dense_core (F : Finset CoreTriple) (hF : ValidPrivateCore F)
    (hsize : 7 ≤ F.card) : ∃ r : Fin 6, ∃ p : CoreAction, F = (denseRepresentative r).image (actCore p) := by
  let xs := allCoordinates.filter (fun a => decide (a ∈ F))
  have hs : xs.Sublist allCoordinates := List.filter_sublist
  have hn0 : allCoordinates.Nodup := by decide +kernel
  have hn : xs.Nodup := hn0.sublist hs
  have hF_eq : xs.toFinset = F := by
    ext a
    have ha : a ∈ allCoordinates := by
      rcases a with ⟨a,b,c⟩
      simp [allCoordinates]
    simp [xs, ha]
  have hlen : xs.length = F.card := by
    rw [← hF_eq, List.toFinset_card_of_nodup hn]
  have hp : xs.Pairwise (fun a b => compatible a b = true) := by
    apply List.pairwise_iff_forall_sublist.mpr
    intro a b hab
    apply (coreCompatible_equiv a b).mp
    have ha : a ∈ xs.toFinset := List.mem_toFinset.mpr (hab.subset (by simp))
    have hb : b ∈ xs.toFinset := List.mem_toFinset.mpr (hab.subset (by simp))
    have hne : a ≠ b := hn.forall_sublist hab
    exact hF a (hF_eq ▸ ha) b (hF_eq ▸ hb) hne
  have hlt : xs.length < 10 := by
    by_contra h
    have hge : 10 ≤ xs.length := by omega
    have hh := List.take_sublist 10 xs
    have hf := checkExact_sound (fun _ => false) 27 10 [] allCoordinates (xs.take 10)
      (by decide +kernel) (hh.trans hs) (List.length_take_of_le hge) (hp.sublist hh) dense_exact_10
    contradiction
  have hcheck : denseCheck xs = true := by
    by_cases h : xs.length = 7
    · exact checkExact_sound denseCheck 27 7 [] allCoordinates xs (by decide +kernel) hs h hp dense_exact_7
    · by_cases h' : xs.length = 8
      · exact checkExact_sound denseCheck 27 8 [] allCoordinates xs (by decide +kernel) hs h' hp dense_exact_8
      · have h'' : xs.length = 9 := by omega
        exact checkExact_sound denseCheck 27 9 [] allCoordinates xs (by decide +kernel) hs h'' hp dense_exact_9
  rw [← hF_eq]
  exact denseCheck_sound xs hcheck

end EFLF3
