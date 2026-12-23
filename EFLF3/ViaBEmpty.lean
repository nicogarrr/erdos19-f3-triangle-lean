module

public import EFLF3.ViaBFinite
meta import EFLF3.ViaBFinite

@[expose] public section

namespace F3ViaB

/-- The edge at position `i` gets the exponent at position `i`. -/
def emptyExponents : Array Nat := #[4,2,4,4,5,3,5,5,5,0,4,3,3,4,5,4,4,5,2,2,4,4,5,2,2,5,4]
def emptyEdges : List Edge := (residual [] (matchings.head!)).map Prod.fst

def incident (es : List Edge) (v : Nat) : List (Nat × Nat) := es.zipIdx.filterMap (fun ((x,y),i) =>
  if x == v then some (i,y) else if y == v then some (i,x) else none)

def inversionCount (p : List Nat) : Nat :=
  match p with
  | [] => 0
  | x :: xs => (xs.filter fun y => x > y).length + inversionCount xs

def insertAll (a : Nat) : List Nat → List (List Nat)
  | [] => [[a]]
  | x :: xs => (a :: x :: xs) :: (insertAll a xs).map (fun ys => x :: ys)

def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertAll x)

/-- All rank permutations compatible with the bounds at both endpoints of every edge. -/
def localTerms (inc : Array (List (Nat × Nat))) (target : Array Nat) (v : Nat) :
    List (List (Nat × Nat) × Int) :=
  let atV := inc[v]!
  (perms (List.range atV.length)).filterMap fun p =>
    let assignment := (atV.zip p)
    if assignment.all (fun ((e,w),r) => r ≤ target[e]! && target[e]! - r < inc[w]!.length) then
      some (assignment.map (fun ((e,_),r) => (e,r)), if inversionCount p % 2 == 0 then 1 else -1)
    else none

def fits (target : Array Nat) (partialRanks : Array (Option Nat)) (term : List (Nat × Nat) × Int) : Bool :=
  term.1.all fun (i,r) => match partialRanks[i]! with
    | none => true
    | some s => r + s == target[i]!

def recordRanks (partialRanks : Array (Option Nat)) (term : List (Nat × Nat) × Int) : Array (Option Nat) :=
  term.1.foldl (fun a (i,r) => a.set! i (some r)) partialRanks

/-- Sum signs of consistent Vandermonde terms, choosing the tightest remaining vertex first. -/
def signedSum (target : Array Nat) (options : Array (List (List (Nat × Nat) × Int)))
    (fuel : Nat) (todo : List Nat) (partialRanks : Array (Option Nat)) : Int :=
  match todo, fuel with
  | [], _ => 1
  | _, 0 => 0
  | a :: vs, fuel+1 =>
    let valid v := options[v]!.filter (fits target partialRanks)
    let start := (a, valid a)
    let (v, terms) := vs.foldl (fun best w =>
      let candidates := valid w
      if candidates.length < best.2.length then (w,candidates) else best) start
    terms.foldl (fun total term => total + term.2 * signedSum target options fuel
      ((a :: vs).erase v) (recordRanks partialRanks term)) 0

/-- Legacy search value. The verified evaluator is in `ViaBEmptyCoefficient`. -/
def emptyVandermondeSearchValue : Int :=
  let vs := List.range 12
  let inc := vs.toArray.map (incident emptyEdges)
  let options := vs.toArray.map (localTerms inc emptyExponents)
  signedSum emptyExponents options 12 vs (Array.replicate emptyEdges.length none)

theorem empty_exponent_checks :
    emptyEdges.length = 27 ∧ emptyExponents.size = 27 ∧
    emptyExponents.toList.all (fun e => e < 6) = true ∧
    emptyExponents.toList.sum = ((List.range 12).map (fun v =>
      let n := (incident emptyEdges v).length
      n * (n-1) / 2)).sum := by decide +kernel

end F3ViaB
