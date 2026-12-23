module

public import Std
meta import Std

@[expose] public section

namespace F3ViaB

abbrev Triple := Fin 3 × Fin 3 × Fin 3
abbrev Edge := Nat × Nat

def triples : List Triple := (List.finRange 3).flatMap fun a =>
  (List.finRange 3).flatMap fun b => (List.finRange 3).map fun c => (a,b,c)

theorem mem_triples (t : Triple) : t ∈ triples := by
  rcases t with ⟨a,b,c⟩
  simp [triples]

def equalCoords (a b : Triple) : Nat :=
  (if a.1 == b.1 then 1 else 0) + (if a.2.1 == b.2.1 then 1 else 0) +
  (if a.2.2 == b.2.2 then 1 else 0)

def compatible (a b : Triple) : Bool := equalCoords a b ≤ 1

def enumerate (k : Nat) (xs : List Triple) : List (List Triple) :=
  match xs with
  | [] => [[]]
  | x :: xs => enumerate k xs ++ (if k = 0 then [] else
    (enumerate (k-1) xs).filterMap fun ys =>
      if ys.all (compatible x) then some (x :: ys) else none)

/-- Every ordered subfamily of the ambient triples that satisfies the pair condition is enumerated. -/
theorem mem_enumerate_of_sublist {ys xs : List Triple} (h : ys.Sublist xs)
    (hp : ys.Pairwise (fun a b => compatible a b = true)) (k : Nat)
    (hk : ys.length ≤ k) : ys ∈ enumerate k xs := by
  induction h generalizing k with
  | slnil => simp [enumerate]
  | cons a h ih => simp [enumerate, ih hp k hk]
  | @cons_cons ys xs a h ih =>
    rw [List.pairwise_cons] at hp
    have hk' : ys.length ≤ k - 1 := by simp at hk; omega
    have hne : k ≠ 0 := by simp at hk; omega
    simp only [enumerate, hne, ite_false, List.mem_append]
    right
    rw [List.mem_filterMap]
    refine ⟨_, ih hp.2 (k-1) hk', ?_⟩
    have ha : ys.all (compatible a) = true := List.all_eq_true.mpr hp.1
    simp [ha]

def vertices (t : Triple) : List Nat := [t.1.val, 3+t.2.1.val, 6+t.2.2.val]
def triplesAt (ts : List Triple) (v : Nat) : Nat := (ts.filter fun t => (vertices t).contains v).length

def groupPairs : List (Nat × Nat) := [(0,1),(0,2),(1,2)]
def cross : List Edge := groupPairs.flatMap fun (a,b) =>
  (List.range 3).flatMap fun i => (List.range 3).map fun j => (3*a+i,3*b+j)

def permutations3 : List (List Nat) := [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

def matchings : List (List Edge) := groupPairs.foldr (fun (a,b) acc =>
  permutations3.flatMap fun p => acc.map fun rest =>
    (p.zipIdx.map fun (j,i) => (3*a+i,3*b+j)) ++ rest) [[]]

def residual (ts : List Triple) (m : List Edge) : List (Edge × Nat) :=
  (cross.filter fun e => !(m.contains e) && !ts.any (fun t =>
    (vertices t).contains e.1 && (vertices t).contains e.2)).map
      (fun e => (e,6-triplesAt ts e.1-triplesAt ts e.2)) ++
  (List.range 9).map (fun v => ((v,9+v/3),6-triplesAt ts v))

def adjacent (a b : Edge) : Bool := a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2

def peel (es : List (Edge × Nat)) (fuel : Nat := es.length) : Bool :=
  if es.isEmpty then true else
  match fuel with
  | 0 => false
  | fuel+1 =>
    match es.find? (fun e => (es.filter (fun f => f.1 != e.1 && adjacent e.1 f.1)).length < e.2) with
    | none => false
    | some e => peel (es.filter fun f => f.1 != e.1) fuel

def privateEdges (ts : List Triple) : List Edge :=
  ts.zipIdx.flatMap fun (a,i) => ts.zipIdx.filterMap fun (b,j) =>
    if i < j && equalCoords a b > 0 then some (i,j) else none

/-- Signed coefficients of the truncated product of the linear edge factors. -/
def polyStep (limits : Array Nat) (terms : Std.HashMap (Array Nat) Int) (e : Edge) :
    Std.HashMap (Array Nat) Int :=
  terms.fold (fun acc pow coeff =>
    let bump (acc : Std.HashMap (Array Nat) Int) (v : Nat) (sign : Int) :=
      if pow[v]! < limits[v]! then
        let q := pow.set! v (pow[v]! + 1)
        acc.insert q (acc.getD q 0 + sign*coeff)
      else acc
    bump (bump acc e.1 (-1)) e.2 1) {}

def privateWitness (ts : List Triple) (boost : Option Nat) : Bool :=
  let limits := (List.range ts.length).toArray.map (fun i => if boost == some i then 3 else 2)
  let constant : Std.HashMap (Array Nat) Int := ({} : Std.HashMap (Array Nat) Int).insert (Array.replicate ts.length 0) 1
  ((privateEdges ts).foldl (polyStep limits) constant).toList.any (fun (_,c) => c != 0)

def smallFamilies : List (List Triple) := enumerate 6 triples

def privateCheck (ts : List Triple) : Bool :=
  privateWitness ts none || (List.range ts.length).any (fun i => privateWitness ts (some i))

def interiorCheck (ts : List Triple) : Bool := ts.isEmpty || matchings.any (fun m => peel (residual ts m))

end F3ViaB
