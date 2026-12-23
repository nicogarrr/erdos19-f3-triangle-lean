module

public import EFLF3.ViaBCensus
meta import EFLF3.ViaBFinite

@[expose] public section

namespace F3ViaB

/-- A block is either a singleton or two disjoint private triples. -/
def blockOK (bs : List Triple) : Bool :=
  match bs with
  | [_] => true
  | [a,b] => equalCoords a b == 0
  | _ => false

/-- Enumerate all partitions into at most `k` blocks, with fuel for termination. -/
def blocks (fuel k : Nat) (ts : List Triple) : List (List (List Triple)) :=
  match ts, fuel, k with
  | [], _, _ => [[]]
  | _, 0, _ | _, _, 0 => []
  | a :: rest, fuel+1, k+1 =>
    (blocks fuel k rest).map (fun p => [a] :: p) ++
    rest.flatMap (fun b => if equalCoords a b == 0 then
      (blocks fuel k (rest.erase b)).map (fun p => [a,b] :: p) else [])

theorem blocks_sound (fuel k : Nat) (ts : List Triple) (p : List (List Triple))
    (hp : p ∈ blocks fuel k ts) :
    p.length ≤ k ∧ p.all blockOK = true ∧ p.flatten.Perm ts := by
  induction fuel generalizing k ts p with
  | zero =>
    cases ts <;> simp [blocks] at hp
    subst p
    simp
  | succ fuel ih =>
    cases ts with
    | nil => simp [blocks] at hp; subst p; simp
    | cons a ts =>
      cases k with
      | zero => simp [blocks] at hp
      | succ k =>
        simp only [blocks, List.mem_append, List.mem_map, List.mem_flatMap] at hp
        rcases hp with ⟨q,hq,rfl⟩ | ⟨b,hb,hq⟩
        · obtain ⟨h₁,h₂,h₃⟩ := ih k ts q hq
          exact ⟨Nat.succ_le_succ h₁, by simpa [blockOK] using h₂,
            by simpa using h₃.cons a⟩
        · split at hq
          next h_ab =>
            obtain ⟨q,hqin,rfl⟩ := List.mem_map.mp hq
            obtain ⟨h₁,h₂,h₃⟩ := ih k (ts.erase b) q hqin
            refine ⟨Nat.succ_le_succ h₁, by simp [blockOK,h_ab,h₂], ?_⟩
            simpa using ((h₃.cons b).trans (List.perm_cons_erase hb).symm).cons a
          next => simp at hq

def blockCheck (ts : List Triple) : Bool :=
  !(blocks ts.length 3 ts).isEmpty || ts.any fun b => !(blocks ts.length 3 (ts.erase b)).isEmpty

section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem block_chunk_0 : checkExact blockCheck 4 3 [(2,1,1), (2,0,2)] [(2,2,0)] = true := by decide +kernel

private theorem block_chunk_1 : checkExact blockCheck 5 3 [(2,1,0), (2,0,2)] [(2,2,1)] = true := by decide +kernel

private theorem block_chunk_2 : checkExact blockCheck 5 3 [(2,1,2), (2,0,1)] [(2,2,0)] = true := by decide +kernel

private theorem block_chunk_3 : checkExact blockCheck 6 3 [(2,1,0), (2,0,1)] [(2,2,2)] = true := by decide +kernel

private theorem block_chunk_4 : checkExact blockCheck 6 3 [(2,1,2), (2,0,0)] [(2,2,1)] = true := by decide +kernel

private theorem block_chunk_5 : checkExact blockCheck 7 3 [(2,1,1), (2,0,0)] [(2,2,2)] = true := by decide +kernel

private theorem block_chunk_6 : checkExact blockCheck 3 3 [(2,1,2), (1,2,2)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_7 : checkExact blockCheck 4 3 [(2,1,1), (1,2,2)] [(2,2,0)] = true := by decide +kernel

private theorem block_chunk_8 : checkExact blockCheck 5 3 [(2,1,0), (1,2,2)] [(2,2,1)] = true := by decide +kernel

private theorem block_chunk_9 : checkExact blockCheck 6 3 [(2,0,2), (1,2,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_10 : checkExact blockCheck 7 3 [(2,0,1), (1,2,2)] [(2,1,0), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem block_chunk_11 : checkExact blockCheck 8 3 [(2,0,0), (1,2,2)] [(2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_12 : checkExact blockCheck 4 3 [(2,1,2), (1,2,1)] [(2,2,0)] = true := by decide +kernel

private theorem block_chunk_13 : checkExact blockCheck 5 3 [(2,1,1), (1,2,1)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_14 : checkExact blockCheck 6 3 [(2,1,0), (1,2,1)] [(2,2,2)] = true := by decide +kernel

private theorem block_chunk_15 : checkExact blockCheck 7 3 [(2,0,2), (1,2,1)] [(2,1,0), (2,1,1), (2,2,0)] = true := by decide +kernel

private theorem block_chunk_16 : checkExact blockCheck 8 3 [(2,0,1), (1,2,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_17 : checkExact blockCheck 9 3 [(2,0,0), (1,2,1)] [(2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_18 : checkExact blockCheck 5 3 [(2,1,2), (1,2,0)] [(2,2,1)] = true := by decide +kernel

private theorem block_chunk_19 : checkExact blockCheck 6 3 [(2,1,1), (1,2,0)] [(2,2,2)] = true := by decide +kernel

private theorem block_chunk_20 : checkExact blockCheck 7 3 [(2,1,0), (1,2,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_21 : checkExact blockCheck 8 3 [(2,0,2), (1,2,0)] [(2,1,0), (2,1,1), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_22 : checkExact blockCheck 9 3 [(2,0,1), (1,2,0)] [(2,1,0), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_23 : checkExact blockCheck 10 3 [(2,0,0), (1,2,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_24 : checkExact blockCheck 5 3 [(2,1,1), (1,1,2)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_25 : checkExact blockCheck 6 3 [(2,1,0), (1,1,2)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_26 : checkExact blockCheck 7 3 [(2,0,2), (1,1,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_27 : checkExact blockCheck 8 3 [(2,0,1), (1,1,2)] [(2,1,0), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_28 : checkExact blockCheck 9 3 [(2,0,0), (1,1,2)] [(2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_29 : checkExact blockCheck 10 3 [(1,2,1), (1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_30 : checkExact blockCheck 11 3 [(1,2,0), (1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_31 : checkExact blockCheck 6 3 [(2,1,2), (1,1,1)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_32 : checkExact blockCheck 7 3 [(2,1,0), (1,1,1)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_33 : checkExact blockCheck 8 3 [(2,0,2), (1,1,1)] [(2,1,0), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_34 : checkExact blockCheck 9 3 [(2,0,1), (1,1,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_35 : checkExact blockCheck 10 3 [(2,0,0), (1,1,1)] [(2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_36 : checkExact blockCheck 11 3 [(1,2,2), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_37 : checkExact blockCheck 12 3 [(1,2,0), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_38 : checkExact blockCheck 7 3 [(2,1,2), (1,1,0)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_39 : checkExact blockCheck 8 3 [(2,1,1), (1,1,0)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_40 : checkExact blockCheck 9 3 [(2,0,2), (1,1,0)] [(2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_41 : checkExact blockCheck 10 3 [(2,0,1), (1,1,0)] [(2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_42 : checkExact blockCheck 11 3 [(2,0,0), (1,1,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_43 : checkExact blockCheck 12 3 [(1,2,2), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_44 : checkExact blockCheck 13 3 [(1,2,1), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_45 : checkExact blockCheck 6 3 [(2,1,2), (1,0,2)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_46 : checkExact blockCheck 7 3 [(2,1,1), (1,0,2)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_47 : checkExact blockCheck 8 3 [(2,1,0), (1,0,2)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_48 : checkExact blockCheck 9 3 [(2,0,1), (1,0,2)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_49 : checkExact blockCheck 10 3 [(2,0,0), (1,0,2)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_50 : checkExact blockCheck 11 3 [(1,2,1), (1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_51 : checkExact blockCheck 12 3 [(1,2,0), (1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_52 : checkExact blockCheck 13 3 [(1,1,1), (1,0,2)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_53 : checkExact blockCheck 14 3 [(1,1,0), (1,0,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_54 : checkExact blockCheck 7 3 [(2,1,2), (1,0,1)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_55 : checkExact blockCheck 8 3 [(2,1,1), (1,0,1)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_56 : checkExact blockCheck 9 3 [(2,1,0), (1,0,1)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_57 : checkExact blockCheck 10 3 [(2,0,2), (1,0,1)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_58 : checkExact blockCheck 11 3 [(2,0,0), (1,0,1)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_59 : checkExact blockCheck 12 3 [(1,2,2), (1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_60 : checkExact blockCheck 13 3 [(1,2,0), (1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_61 : checkExact blockCheck 14 3 [(1,1,2), (1,0,1)] [(1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_62 : checkExact blockCheck 15 3 [(1,1,0), (1,0,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_63 : checkExact blockCheck 8 3 [(2,1,2), (1,0,0)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_64 : checkExact blockCheck 9 3 [(2,1,1), (1,0,0)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_65 : checkExact blockCheck 10 3 [(2,1,0), (1,0,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_66 : checkExact blockCheck 11 3 [(2,0,2), (1,0,0)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_67 : checkExact blockCheck 12 3 [(2,0,1), (1,0,0)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_68 : checkExact blockCheck 13 3 [(1,2,2), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_69 : checkExact blockCheck 14 3 [(1,2,1), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_70 : checkExact blockCheck 15 3 [(1,1,2), (1,0,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_71 : checkExact blockCheck 16 3 [(1,1,1), (1,0,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_72 : checkExact blockCheck 4 3 [(2,1,2), (0,2,2)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_73 : checkExact blockCheck 5 3 [(2,1,1), (0,2,2)] [(2,2,0)] = true := by decide +kernel

private theorem block_chunk_74 : checkExact blockCheck 6 3 [(2,1,0), (0,2,2)] [(2,2,1)] = true := by decide +kernel

private theorem block_chunk_75 : checkExact blockCheck 7 3 [(2,0,2), (0,2,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_76 : checkExact blockCheck 8 3 [(2,0,1), (0,2,2)] [(2,1,0), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem block_chunk_77 : checkExact blockCheck 9 3 [(2,0,0), (0,2,2)] [(2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_78 : checkExact blockCheck 10 3 [(1,2,1), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem block_chunk_79 : checkExact blockCheck 11 3 [(1,2,0), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_80 : checkExact blockCheck 12 3 [(1,1,2), (0,2,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_81 : checkExact blockCheck 13 3 [(1,1,1), (0,2,2)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_82 : checkExact blockCheck 14 3 [(1,1,0), (0,2,2)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_83 : checkExact blockCheck 15 3 [(1,0,2), (0,2,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_84 : checkExact blockCheck 16 3 [(1,0,1), (0,2,2)] [(1,1,0), (1,1,2), (1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_85 : checkExact blockCheck 17 3 [(1,0,0), (0,2,2)] [(1,1,1), (1,1,2), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_86 : checkExact blockCheck 5 3 [(2,1,2), (0,2,1)] [(2,2,0)] = true := by decide +kernel

private theorem block_chunk_87 : checkExact blockCheck 6 3 [(2,1,1), (0,2,1)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_88 : checkExact blockCheck 7 3 [(2,1,0), (0,2,1)] [(2,2,2)] = true := by decide +kernel

private theorem block_chunk_89 : checkExact blockCheck 8 3 [(2,0,2), (0,2,1)] [(2,1,0), (2,1,1), (2,2,0)] = true := by decide +kernel

private theorem block_chunk_90 : checkExact blockCheck 9 3 [(2,0,1), (0,2,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_91 : checkExact blockCheck 10 3 [(2,0,0), (0,2,1)] [(2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_92 : checkExact blockCheck 11 3 [(1,2,2), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem block_chunk_93 : checkExact blockCheck 12 3 [(1,2,0), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_94 : checkExact blockCheck 13 3 [(1,1,2), (0,2,1)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_95 : checkExact blockCheck 14 3 [(1,1,1), (0,2,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_96 : checkExact blockCheck 15 3 [(1,1,0), (0,2,1)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_97 : checkExact blockCheck 16 3 [(1,0,2), (0,2,1)] [(1,1,0), (1,1,1), (1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_98 : checkExact blockCheck 17 3 [(1,0,1), (0,2,1)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_99 : checkExact blockCheck 18 3 [(1,0,0), (0,2,1)] [(1,1,1), (1,1,2), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_100 : checkExact blockCheck 6 3 [(2,1,2), (0,2,0)] [(2,2,1)] = true := by decide +kernel

private theorem block_chunk_101 : checkExact blockCheck 7 3 [(2,1,1), (0,2,0)] [(2,2,2)] = true := by decide +kernel

private theorem block_chunk_102 : checkExact blockCheck 8 3 [(2,1,0), (0,2,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_103 : checkExact blockCheck 9 3 [(2,0,2), (0,2,0)] [(2,1,0), (2,1,1), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_104 : checkExact blockCheck 10 3 [(2,0,1), (0,2,0)] [(2,1,0), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_105 : checkExact blockCheck 11 3 [(2,0,0), (0,2,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_106 : checkExact blockCheck 12 3 [(1,2,2), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_107 : checkExact blockCheck 13 3 [(1,2,1), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_108 : checkExact blockCheck 14 3 [(1,1,2), (0,2,0)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_109 : checkExact blockCheck 15 3 [(1,1,1), (0,2,0)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_110 : checkExact blockCheck 16 3 [(1,1,0), (0,2,0)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_111 : checkExact blockCheck 17 3 [(1,0,2), (0,2,0)] [(1,1,0), (1,1,1), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_112 : checkExact blockCheck 18 3 [(1,0,1), (0,2,0)] [(1,1,0), (1,1,2), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_113 : checkExact blockCheck 19 3 [(1,0,0), (0,2,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_114 : checkExact blockCheck 6 3 [(2,1,1), (0,1,2)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_115 : checkExact blockCheck 7 3 [(2,1,0), (0,1,2)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_116 : checkExact blockCheck 8 3 [(2,0,2), (0,1,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_117 : checkExact blockCheck 9 3 [(2,0,1), (0,1,2)] [(2,1,0), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_118 : checkExact blockCheck 10 3 [(2,0,0), (0,1,2)] [(2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_119 : checkExact blockCheck 11 3 [(1,2,2), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_120 : checkExact blockCheck 12 3 [(1,2,1), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_121 : checkExact blockCheck 13 3 [(1,2,0), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_122 : checkExact blockCheck 14 3 [(1,1,1), (0,1,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_123 : checkExact blockCheck 15 3 [(1,1,0), (0,1,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_124 : checkExact blockCheck 16 3 [(1,0,2), (0,1,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_125 : checkExact blockCheck 17 3 [(1,0,1), (0,1,2)] [(1,1,0), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_126 : checkExact blockCheck 18 3 [(1,0,0), (0,1,2)] [(1,1,1), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_127 : checkExact blockCheck 19 3 [(0,2,1), (0,1,2)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_128 : checkExact blockCheck 20 3 [(0,2,0), (0,1,2)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_129 : checkExact blockCheck 7 3 [(2,1,2), (0,1,1)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_130 : checkExact blockCheck 8 3 [(2,1,0), (0,1,1)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_131 : checkExact blockCheck 9 3 [(2,0,2), (0,1,1)] [(2,1,0), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_132 : checkExact blockCheck 10 3 [(2,0,1), (0,1,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_133 : checkExact blockCheck 11 3 [(2,0,0), (0,1,1)] [(2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_134 : checkExact blockCheck 12 3 [(1,2,2), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_135 : checkExact blockCheck 13 3 [(1,2,1), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_136 : checkExact blockCheck 14 3 [(1,2,0), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_137 : checkExact blockCheck 15 3 [(1,1,2), (0,1,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_138 : checkExact blockCheck 16 3 [(1,1,0), (0,1,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_139 : checkExact blockCheck 17 3 [(1,0,2), (0,1,1)] [(1,1,0), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_140 : checkExact blockCheck 18 3 [(1,0,1), (0,1,1)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_141 : checkExact blockCheck 19 3 [(1,0,0), (0,1,1)] [(1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_142 : checkExact blockCheck 20 3 [(0,2,2), (0,1,1)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_143 : checkExact blockCheck 21 3 [(0,2,0), (0,1,1)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_144 : checkExact blockCheck 8 3 [(2,1,2), (0,1,0)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_145 : checkExact blockCheck 9 3 [(2,1,1), (0,1,0)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_146 : checkExact blockCheck 10 3 [(2,0,2), (0,1,0)] [(2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_147 : checkExact blockCheck 11 3 [(2,0,1), (0,1,0)] [(2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_148 : checkExact blockCheck 12 3 [(2,0,0), (0,1,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_149 : checkExact blockCheck 13 3 [(1,2,2), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_150 : checkExact blockCheck 14 3 [(1,2,1), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_151 : checkExact blockCheck 15 3 [(1,2,0), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_152 : checkExact blockCheck 16 3 [(1,1,2), (0,1,0)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_153 : checkExact blockCheck 17 3 [(1,1,1), (0,1,0)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_154 : checkExact blockCheck 18 3 [(1,0,2), (0,1,0)] [(1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_155 : checkExact blockCheck 19 3 [(1,0,1), (0,1,0)] [(1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_156 : checkExact blockCheck 20 3 [(1,0,0), (0,1,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_157 : checkExact blockCheck 21 3 [(0,2,2), (0,1,0)] [(1,0,0), (1,0,1), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_158 : checkExact blockCheck 22 3 [(0,2,1), (0,1,0)] [(1,0,0), (1,0,1), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_159 : checkExact blockCheck 7 3 [(2,1,2), (0,0,2)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_160 : checkExact blockCheck 8 3 [(2,1,1), (0,0,2)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_161 : checkExact blockCheck 9 3 [(2,1,0), (0,0,2)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_162 : checkExact blockCheck 10 3 [(2,0,1), (0,0,2)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_163 : checkExact blockCheck 11 3 [(2,0,0), (0,0,2)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_164 : checkExact blockCheck 12 3 [(1,2,2), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_165 : checkExact blockCheck 13 3 [(1,2,1), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_166 : checkExact blockCheck 14 3 [(1,2,0), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_167 : checkExact blockCheck 15 3 [(1,1,2), (0,0,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_168 : checkExact blockCheck 16 3 [(1,1,1), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_169 : checkExact blockCheck 17 3 [(1,1,0), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_170 : checkExact blockCheck 18 3 [(1,0,1), (0,0,2)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_171 : checkExact blockCheck 19 3 [(1,0,0), (0,0,2)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_172 : checkExact blockCheck 20 3 [(0,2,1), (0,0,2)] [(1,0,0), (1,0,1), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_173 : checkExact blockCheck 21 3 [(0,2,0), (0,0,2)] [(1,0,0), (1,0,1), (1,1,0), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_174 : checkExact blockCheck 22 3 [(0,1,1), (0,0,2)] [(0,2,0), (1,0,0), (1,0,1), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_175 : checkExact blockCheck 23 3 [(0,1,0), (0,0,2)] [(0,2,1), (1,0,0), (1,0,1), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_176 : checkExact blockCheck 8 3 [(2,1,2), (0,0,1)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_177 : checkExact blockCheck 9 3 [(2,1,1), (0,0,1)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_178 : checkExact blockCheck 10 3 [(2,1,0), (0,0,1)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_179 : checkExact blockCheck 11 3 [(2,0,2), (0,0,1)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_180 : checkExact blockCheck 12 3 [(2,0,0), (0,0,1)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_181 : checkExact blockCheck 13 3 [(1,2,2), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_182 : checkExact blockCheck 14 3 [(1,2,1), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_183 : checkExact blockCheck 15 3 [(1,2,0), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_184 : checkExact blockCheck 16 3 [(1,1,2), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_185 : checkExact blockCheck 17 3 [(1,1,1), (0,0,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_186 : checkExact blockCheck 18 3 [(1,1,0), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_187 : checkExact blockCheck 19 3 [(1,0,2), (0,0,1)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_188 : checkExact blockCheck 20 3 [(1,0,0), (0,0,1)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_189 : checkExact blockCheck 21 3 [(0,2,2), (0,0,1)] [(1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_190 : checkExact blockCheck 22 3 [(0,2,0), (0,0,1)] [(1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_191 : checkExact blockCheck 23 3 [(0,1,2), (0,0,1)] [(0,2,0), (1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_192 : checkExact blockCheck 24 3 [(0,1,0), (0,0,1)] [(0,2,2), (1,0,0), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_193 : checkExact blockCheck 9 3 [(2,1,2), (0,0,0)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_194 : checkExact blockCheck 10 3 [(2,1,1), (0,0,0)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_195 : checkExact blockCheck 11 3 [(2,1,0), (0,0,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_196 : checkExact blockCheck 12 3 [(2,0,2), (0,0,0)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_197 : checkExact blockCheck 13 3 [(2,0,1), (0,0,0)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_198 : checkExact blockCheck 14 3 [(1,2,2), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_199 : checkExact blockCheck 15 3 [(1,2,1), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_200 : checkExact blockCheck 16 3 [(1,2,0), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_201 : checkExact blockCheck 17 3 [(1,1,2), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_202 : checkExact blockCheck 18 3 [(1,1,1), (0,0,0)] [(1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_203 : checkExact blockCheck 19 3 [(1,1,0), (0,0,0)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_204 : checkExact blockCheck 20 3 [(1,0,2), (0,0,0)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_205 : checkExact blockCheck 21 3 [(1,0,1), (0,0,0)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_206 : checkExact blockCheck 22 3 [(0,2,2), (0,0,0)] [(1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_207 : checkExact blockCheck 23 3 [(0,2,1), (0,0,0)] [(1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_208 : checkExact blockCheck 24 3 [(0,1,2), (0,0,0)] [(0,2,1), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_209 : checkExact blockCheck 25 3 [(0,1,1), (0,0,0)] [(0,2,2), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_exact_5 : checkExact blockCheck 27 5 [] triples = true :=
  (checkExact_step _ 26 4 _ _ _ (checkExact_step _ 25 4 _ _ _ (checkExact_step _ 24 4 _ _ _ (checkExact_step _ 23 4 _ _ _ (checkExact_step _ 22 4 _ _ _ (checkExact_step _ 21 4 _ _ _ (checkExact_step _ 20 4 _ _ _ (checkExact_step _ 19 4 _ _ _ (checkExact_step _ 18 4 _ _ _ (checkExact_step _ 17 4 _ _ _ (checkExact_step _ 16 4 _ _ _ (checkExact_step _ 15 4 _ _ _ (checkExact_step _ 14 4 _ _ _ (checkExact_step _ 13 4 _ _ _ (checkExact_step _ 12 4 _ _ _ (checkExact_step _ 11 4 _ _ _ (checkExact_step _ 10 4 _ _ _ (checkExact_step _ 9 4 _ _ _ (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ (checkExact_step _ 4 4 _ _ _ (checkExact_step _ 3 4 _ _ _ (checkExact_step _ 2 4 _ _ _ (checkExact_step _ 1 4 _ _ _ (checkExact_step _ 0 4 _ _ _ rfl rfl) rfl) rfl) (checkExact_step _ 2 3 _ _ _ (checkExact_step _ 1 3 _ _ _ rfl rfl) rfl)) (checkExact_step _ 3 3 _ _ _ (checkExact_step _ 2 3 _ _ _ rfl rfl) rfl)) (checkExact_step _ 4 3 _ _ _ (checkExact_step _ 3 3 _ _ _ rfl rfl) rfl)) (checkExact_step _ 5 3 _ _ _ (checkExact_step _ 4 3 _ _ _ (checkExact_step _ 3 3 _ _ _ (checkExact_step _ 2 3 _ _ _ rfl rfl) rfl) block_chunk_0) block_chunk_1)) (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ (checkExact_step _ 4 3 _ _ _ (checkExact_step _ 3 3 _ _ _ rfl rfl) rfl) block_chunk_2) block_chunk_3)) (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ (checkExact_step _ 4 3 _ _ _ rfl rfl) rfl) block_chunk_4) block_chunk_5)) (checkExact_step _ 8 3 _ _ _ (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ (checkExact_step _ 4 3 _ _ _ (checkExact_step _ 3 3 _ _ _ (checkExact_step _ 2 3 _ _ _ (checkExact_step _ 1 3 _ _ _ rfl rfl) rfl) block_chunk_6) block_chunk_7) block_chunk_8) block_chunk_9) block_chunk_10) block_chunk_11)) (checkExact_step _ 9 3 _ _ _ (checkExact_step _ 8 3 _ _ _ (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ (checkExact_step _ 4 3 _ _ _ (checkExact_step _ 3 3 _ _ _ (checkExact_step _ 2 3 _ _ _ rfl rfl) rfl) block_chunk_12) block_chunk_13) block_chunk_14) block_chunk_15) block_chunk_16) block_chunk_17)) (checkExact_step _ 10 3 _ _ _ (checkExact_step _ 9 3 _ _ _ (checkExact_step _ 8 3 _ _ _ (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ (checkExact_step _ 4 3 _ _ _ (checkExact_step _ 3 3 _ _ _ rfl rfl) rfl) block_chunk_18) block_chunk_19) block_chunk_20) block_chunk_21) block_chunk_22) block_chunk_23)) (checkExact_step _ 11 3 _ _ _ (checkExact_step _ 10 3 _ _ _ (checkExact_step _ 9 3 _ _ _ (checkExact_step _ 8 3 _ _ _ (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ (checkExact_step _ 4 3 _ _ _ (checkExact_step _ 3 3 _ _ _ (checkExact_step _ 2 3 _ _ _ rfl rfl) rfl) rfl) block_chunk_24) block_chunk_25) block_chunk_26) block_chunk_27) block_chunk_28) block_chunk_29) block_chunk_30)) (checkExact_step _ 12 3 _ _ _ (checkExact_step _ 11 3 _ _ _ (checkExact_step _ 10 3 _ _ _ (checkExact_step _ 9 3 _ _ _ (checkExact_step _ 8 3 _ _ _ (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ (checkExact_step _ 4 3 _ _ _ (checkExact_step _ 3 3 _ _ _ rfl rfl) rfl) rfl) block_chunk_31) block_chunk_32) block_chunk_33) block_chunk_34) block_chunk_35) block_chunk_36) block_chunk_37)) (checkExact_step _ 13 3 _ _ _ (checkExact_step _ 12 3 _ _ _ (checkExact_step _ 11 3 _ _ _ (checkExact_step _ 10 3 _ _ _ (checkExact_step _ 9 3 _ _ _ (checkExact_step _ 8 3 _ _ _ (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ (checkExact_step _ 4 3 _ _ _ rfl rfl) rfl) rfl) block_chunk_38) block_chunk_39) block_chunk_40) block_chunk_41) block_chunk_42) block_chunk_43) block_chunk_44)) (checkExact_step _ 14 3 _ _ _ (checkExact_step _ 13 3 _ _ _ (checkExact_step _ 12 3 _ _ _ (checkExact_step _ 11 3 _ _ _ (checkExact_step _ 10 3 _ _ _ (checkExact_step _ 9 3 _ _ _ (checkExact_step _ 8 3 _ _ _ (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ (checkExact_step _ 4 3 _ _ _ (checkExact_step _ 3 3 _ _ _ rfl rfl) rfl) rfl) block_chunk_45) block_chunk_46) block_chunk_47) block_chunk_48) block_chunk_49) block_chunk_50) block_chunk_51) block_chunk_52) block_chunk_53)) (checkExact_step _ 15 3 _ _ _ (checkExact_step _ 14 3 _ _ _ (checkExact_step _ 13 3 _ _ _ (checkExact_step _ 12 3 _ _ _ (checkExact_step _ 11 3 _ _ _ (checkExact_step _ 10 3 _ _ _ (checkExact_step _ 9 3 _ _ _ (checkExact_step _ 8 3 _ _ _ (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ (checkExact_step _ 4 3 _ _ _ rfl rfl) rfl) rfl) block_chunk_54) block_chunk_55) block_chunk_56) block_chunk_57) block_chunk_58) block_chunk_59) block_chunk_60) block_chunk_61) block_chunk_62)) (checkExact_step _ 16 3 _ _ _ (checkExact_step _ 15 3 _ _ _ (checkExact_step _ 14 3 _ _ _ (checkExact_step _ 13 3 _ _ _ (checkExact_step _ 12 3 _ _ _ (checkExact_step _ 11 3 _ _ _ (checkExact_step _ 10 3 _ _ _ (checkExact_step _ 9 3 _ _ _ (checkExact_step _ 8 3 _ _ _ (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ rfl rfl) rfl) rfl) block_chunk_63) block_chunk_64) block_chunk_65) block_chunk_66) block_chunk_67) block_chunk_68) block_chunk_69) block_chunk_70) block_chunk_71)) (checkExact_step _ 17 3 _ _ _ (checkExact_step _ 16 3 _ _ _ (checkExact_step _ 15 3 _ _ _ (checkExact_step _ 14 3 _ _ _ (checkExact_step _ 13 3 _ _ _ (checkExact_step _ 12 3 _ _ _ (checkExact_step _ 11 3 _ _ _ (checkExact_step _ 10 3 _ _ _ (checkExact_step _ 9 3 _ _ _ (checkExact_step _ 8 3 _ _ _ (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ (checkExact_step _ 4 3 _ _ _ (checkExact_step _ 3 3 _ _ _ (checkExact_step _ 2 3 _ _ _ rfl rfl) rfl) block_chunk_72) block_chunk_73) block_chunk_74) block_chunk_75) block_chunk_76) block_chunk_77) block_chunk_78) block_chunk_79) block_chunk_80) block_chunk_81) block_chunk_82) block_chunk_83) block_chunk_84) block_chunk_85)) (checkExact_step _ 18 3 _ _ _ (checkExact_step _ 17 3 _ _ _ (checkExact_step _ 16 3 _ _ _ (checkExact_step _ 15 3 _ _ _ (checkExact_step _ 14 3 _ _ _ (checkExact_step _ 13 3 _ _ _ (checkExact_step _ 12 3 _ _ _ (checkExact_step _ 11 3 _ _ _ (checkExact_step _ 10 3 _ _ _ (checkExact_step _ 9 3 _ _ _ (checkExact_step _ 8 3 _ _ _ (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ (checkExact_step _ 4 3 _ _ _ (checkExact_step _ 3 3 _ _ _ rfl rfl) rfl) block_chunk_86) block_chunk_87) block_chunk_88) block_chunk_89) block_chunk_90) block_chunk_91) block_chunk_92) block_chunk_93) block_chunk_94) block_chunk_95) block_chunk_96) block_chunk_97) block_chunk_98) block_chunk_99)) (checkExact_step _ 19 3 _ _ _ (checkExact_step _ 18 3 _ _ _ (checkExact_step _ 17 3 _ _ _ (checkExact_step _ 16 3 _ _ _ (checkExact_step _ 15 3 _ _ _ (checkExact_step _ 14 3 _ _ _ (checkExact_step _ 13 3 _ _ _ (checkExact_step _ 12 3 _ _ _ (checkExact_step _ 11 3 _ _ _ (checkExact_step _ 10 3 _ _ _ (checkExact_step _ 9 3 _ _ _ (checkExact_step _ 8 3 _ _ _ (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ (checkExact_step _ 4 3 _ _ _ rfl rfl) rfl) block_chunk_100) block_chunk_101) block_chunk_102) block_chunk_103) block_chunk_104) block_chunk_105) block_chunk_106) block_chunk_107) block_chunk_108) block_chunk_109) block_chunk_110) block_chunk_111) block_chunk_112) block_chunk_113)) (checkExact_step _ 20 3 _ _ _ (checkExact_step _ 19 3 _ _ _ (checkExact_step _ 18 3 _ _ _ (checkExact_step _ 17 3 _ _ _ (checkExact_step _ 16 3 _ _ _ (checkExact_step _ 15 3 _ _ _ (checkExact_step _ 14 3 _ _ _ (checkExact_step _ 13 3 _ _ _ (checkExact_step _ 12 3 _ _ _ (checkExact_step _ 11 3 _ _ _ (checkExact_step _ 10 3 _ _ _ (checkExact_step _ 9 3 _ _ _ (checkExact_step _ 8 3 _ _ _ (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ (checkExact_step _ 4 3 _ _ _ (checkExact_step _ 3 3 _ _ _ rfl rfl) rfl) rfl) block_chunk_114) block_chunk_115) block_chunk_116) block_chunk_117) block_chunk_118) block_chunk_119) block_chunk_120) block_chunk_121) block_chunk_122) block_chunk_123) block_chunk_124) block_chunk_125) block_chunk_126) block_chunk_127) block_chunk_128)) (checkExact_step _ 21 3 _ _ _ (checkExact_step _ 20 3 _ _ _ (checkExact_step _ 19 3 _ _ _ (checkExact_step _ 18 3 _ _ _ (checkExact_step _ 17 3 _ _ _ (checkExact_step _ 16 3 _ _ _ (checkExact_step _ 15 3 _ _ _ (checkExact_step _ 14 3 _ _ _ (checkExact_step _ 13 3 _ _ _ (checkExact_step _ 12 3 _ _ _ (checkExact_step _ 11 3 _ _ _ (checkExact_step _ 10 3 _ _ _ (checkExact_step _ 9 3 _ _ _ (checkExact_step _ 8 3 _ _ _ (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ (checkExact_step _ 4 3 _ _ _ rfl rfl) rfl) rfl) block_chunk_129) block_chunk_130) block_chunk_131) block_chunk_132) block_chunk_133) block_chunk_134) block_chunk_135) block_chunk_136) block_chunk_137) block_chunk_138) block_chunk_139) block_chunk_140) block_chunk_141) block_chunk_142) block_chunk_143)) (checkExact_step _ 22 3 _ _ _ (checkExact_step _ 21 3 _ _ _ (checkExact_step _ 20 3 _ _ _ (checkExact_step _ 19 3 _ _ _ (checkExact_step _ 18 3 _ _ _ (checkExact_step _ 17 3 _ _ _ (checkExact_step _ 16 3 _ _ _ (checkExact_step _ 15 3 _ _ _ (checkExact_step _ 14 3 _ _ _ (checkExact_step _ 13 3 _ _ _ (checkExact_step _ 12 3 _ _ _ (checkExact_step _ 11 3 _ _ _ (checkExact_step _ 10 3 _ _ _ (checkExact_step _ 9 3 _ _ _ (checkExact_step _ 8 3 _ _ _ (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ rfl rfl) rfl) rfl) block_chunk_144) block_chunk_145) block_chunk_146) block_chunk_147) block_chunk_148) block_chunk_149) block_chunk_150) block_chunk_151) block_chunk_152) block_chunk_153) block_chunk_154) block_chunk_155) block_chunk_156) block_chunk_157) block_chunk_158)) (checkExact_step _ 23 3 _ _ _ (checkExact_step _ 22 3 _ _ _ (checkExact_step _ 21 3 _ _ _ (checkExact_step _ 20 3 _ _ _ (checkExact_step _ 19 3 _ _ _ (checkExact_step _ 18 3 _ _ _ (checkExact_step _ 17 3 _ _ _ (checkExact_step _ 16 3 _ _ _ (checkExact_step _ 15 3 _ _ _ (checkExact_step _ 14 3 _ _ _ (checkExact_step _ 13 3 _ _ _ (checkExact_step _ 12 3 _ _ _ (checkExact_step _ 11 3 _ _ _ (checkExact_step _ 10 3 _ _ _ (checkExact_step _ 9 3 _ _ _ (checkExact_step _ 8 3 _ _ _ (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ (checkExact_step _ 4 3 _ _ _ rfl rfl) rfl) rfl) block_chunk_159) block_chunk_160) block_chunk_161) block_chunk_162) block_chunk_163) block_chunk_164) block_chunk_165) block_chunk_166) block_chunk_167) block_chunk_168) block_chunk_169) block_chunk_170) block_chunk_171) block_chunk_172) block_chunk_173) block_chunk_174) block_chunk_175)) (checkExact_step _ 24 3 _ _ _ (checkExact_step _ 23 3 _ _ _ (checkExact_step _ 22 3 _ _ _ (checkExact_step _ 21 3 _ _ _ (checkExact_step _ 20 3 _ _ _ (checkExact_step _ 19 3 _ _ _ (checkExact_step _ 18 3 _ _ _ (checkExact_step _ 17 3 _ _ _ (checkExact_step _ 16 3 _ _ _ (checkExact_step _ 15 3 _ _ _ (checkExact_step _ 14 3 _ _ _ (checkExact_step _ 13 3 _ _ _ (checkExact_step _ 12 3 _ _ _ (checkExact_step _ 11 3 _ _ _ (checkExact_step _ 10 3 _ _ _ (checkExact_step _ 9 3 _ _ _ (checkExact_step _ 8 3 _ _ _ (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ (checkExact_step _ 5 3 _ _ _ rfl rfl) rfl) rfl) block_chunk_176) block_chunk_177) block_chunk_178) block_chunk_179) block_chunk_180) block_chunk_181) block_chunk_182) block_chunk_183) block_chunk_184) block_chunk_185) block_chunk_186) block_chunk_187) block_chunk_188) block_chunk_189) block_chunk_190) block_chunk_191) block_chunk_192)) (checkExact_step _ 25 3 _ _ _ (checkExact_step _ 24 3 _ _ _ (checkExact_step _ 23 3 _ _ _ (checkExact_step _ 22 3 _ _ _ (checkExact_step _ 21 3 _ _ _ (checkExact_step _ 20 3 _ _ _ (checkExact_step _ 19 3 _ _ _ (checkExact_step _ 18 3 _ _ _ (checkExact_step _ 17 3 _ _ _ (checkExact_step _ 16 3 _ _ _ (checkExact_step _ 15 3 _ _ _ (checkExact_step _ 14 3 _ _ _ (checkExact_step _ 13 3 _ _ _ (checkExact_step _ 12 3 _ _ _ (checkExact_step _ 11 3 _ _ _ (checkExact_step _ 10 3 _ _ _ (checkExact_step _ 9 3 _ _ _ (checkExact_step _ 8 3 _ _ _ (checkExact_step _ 7 3 _ _ _ (checkExact_step _ 6 3 _ _ _ rfl rfl) rfl) rfl) block_chunk_193) block_chunk_194) block_chunk_195) block_chunk_196) block_chunk_197) block_chunk_198) block_chunk_199) block_chunk_200) block_chunk_201) block_chunk_202) block_chunk_203) block_chunk_204) block_chunk_205) block_chunk_206) block_chunk_207) block_chunk_208) block_chunk_209))

private theorem block_chunk_211 : checkExact blockCheck 4 4 [(2,1,1), (2,0,2)] [(2,2,0)] = true := by decide +kernel

private theorem block_chunk_212 : checkExact blockCheck 5 4 [(2,1,0), (2,0,2)] [(2,2,1)] = true := by decide +kernel

private theorem block_chunk_213 : checkExact blockCheck 5 4 [(2,1,2), (2,0,1)] [(2,2,0)] = true := by decide +kernel

private theorem block_chunk_214 : checkExact blockCheck 6 4 [(2,1,0), (2,0,1)] [(2,2,2)] = true := by decide +kernel

private theorem block_chunk_215 : checkExact blockCheck 6 4 [(2,1,2), (2,0,0)] [(2,2,1)] = true := by decide +kernel

private theorem block_chunk_216 : checkExact blockCheck 7 4 [(2,1,1), (2,0,0)] [(2,2,2)] = true := by decide +kernel

private theorem block_chunk_217 : checkExact blockCheck 3 4 [(2,1,2), (1,2,2)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_218 : checkExact blockCheck 4 4 [(2,1,1), (1,2,2)] [(2,2,0)] = true := by decide +kernel

private theorem block_chunk_219 : checkExact blockCheck 5 4 [(2,1,0), (1,2,2)] [(2,2,1)] = true := by decide +kernel

private theorem block_chunk_220 : checkExact blockCheck 6 4 [(2,0,2), (1,2,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_221 : checkExact blockCheck 7 4 [(2,0,1), (1,2,2)] [(2,1,0), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem block_chunk_222 : checkExact blockCheck 8 4 [(2,0,0), (1,2,2)] [(2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_223 : checkExact blockCheck 4 4 [(2,1,2), (1,2,1)] [(2,2,0)] = true := by decide +kernel

private theorem block_chunk_224 : checkExact blockCheck 5 4 [(2,1,1), (1,2,1)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_225 : checkExact blockCheck 6 4 [(2,1,0), (1,2,1)] [(2,2,2)] = true := by decide +kernel

private theorem block_chunk_226 : checkExact blockCheck 7 4 [(2,0,2), (1,2,1)] [(2,1,0), (2,1,1), (2,2,0)] = true := by decide +kernel

private theorem block_chunk_227 : checkExact blockCheck 8 4 [(2,0,1), (1,2,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_228 : checkExact blockCheck 9 4 [(2,0,0), (1,2,1)] [(2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_229 : checkExact blockCheck 5 4 [(2,1,2), (1,2,0)] [(2,2,1)] = true := by decide +kernel

private theorem block_chunk_230 : checkExact blockCheck 6 4 [(2,1,1), (1,2,0)] [(2,2,2)] = true := by decide +kernel

private theorem block_chunk_231 : checkExact blockCheck 7 4 [(2,1,0), (1,2,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_232 : checkExact blockCheck 8 4 [(2,0,2), (1,2,0)] [(2,1,0), (2,1,1), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_233 : checkExact blockCheck 9 4 [(2,0,1), (1,2,0)] [(2,1,0), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_234 : checkExact blockCheck 10 4 [(2,0,0), (1,2,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_235 : checkExact blockCheck 5 4 [(2,1,1), (1,1,2)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_236 : checkExact blockCheck 6 4 [(2,1,0), (1,1,2)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_237 : checkExact blockCheck 7 4 [(2,0,2), (1,1,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_238 : checkExact blockCheck 8 4 [(2,0,1), (1,1,2)] [(2,1,0), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_239 : checkExact blockCheck 9 4 [(2,0,0), (1,1,2)] [(2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_240 : checkExact blockCheck 10 4 [(1,2,1), (1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_241 : checkExact blockCheck 11 4 [(1,2,0), (1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_242 : checkExact blockCheck 6 4 [(2,1,2), (1,1,1)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_243 : checkExact blockCheck 7 4 [(2,1,0), (1,1,1)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_244 : checkExact blockCheck 8 4 [(2,0,2), (1,1,1)] [(2,1,0), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_245 : checkExact blockCheck 9 4 [(2,0,1), (1,1,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_246 : checkExact blockCheck 10 4 [(2,0,0), (1,1,1)] [(2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_247 : checkExact blockCheck 11 4 [(1,2,2), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_248 : checkExact blockCheck 12 4 [(1,2,0), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_249 : checkExact blockCheck 7 4 [(2,1,2), (1,1,0)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_250 : checkExact blockCheck 8 4 [(2,1,1), (1,1,0)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_251 : checkExact blockCheck 9 4 [(2,0,2), (1,1,0)] [(2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_252 : checkExact blockCheck 10 4 [(2,0,1), (1,1,0)] [(2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_253 : checkExact blockCheck 11 4 [(2,0,0), (1,1,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_254 : checkExact blockCheck 12 4 [(1,2,2), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_255 : checkExact blockCheck 13 4 [(1,2,1), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_256 : checkExact blockCheck 6 4 [(2,1,2), (1,0,2)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_257 : checkExact blockCheck 7 4 [(2,1,1), (1,0,2)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_258 : checkExact blockCheck 8 4 [(2,1,0), (1,0,2)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_259 : checkExact blockCheck 9 4 [(2,0,1), (1,0,2)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_260 : checkExact blockCheck 10 4 [(2,0,0), (1,0,2)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_261 : checkExact blockCheck 11 4 [(1,2,1), (1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_262 : checkExact blockCheck 12 4 [(1,2,0), (1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_263 : checkExact blockCheck 13 4 [(1,1,1), (1,0,2)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_264 : checkExact blockCheck 14 4 [(1,1,0), (1,0,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_265 : checkExact blockCheck 7 4 [(2,1,2), (1,0,1)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_266 : checkExact blockCheck 8 4 [(2,1,1), (1,0,1)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_267 : checkExact blockCheck 9 4 [(2,1,0), (1,0,1)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_268 : checkExact blockCheck 10 4 [(2,0,2), (1,0,1)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_269 : checkExact blockCheck 11 4 [(2,0,0), (1,0,1)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_270 : checkExact blockCheck 12 4 [(1,2,2), (1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_271 : checkExact blockCheck 13 4 [(1,2,0), (1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_272 : checkExact blockCheck 14 4 [(1,1,2), (1,0,1)] [(1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_273 : checkExact blockCheck 15 4 [(1,1,0), (1,0,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_274 : checkExact blockCheck 8 4 [(2,1,2), (1,0,0)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_275 : checkExact blockCheck 9 4 [(2,1,1), (1,0,0)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_276 : checkExact blockCheck 10 4 [(2,1,0), (1,0,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_277 : checkExact blockCheck 11 4 [(2,0,2), (1,0,0)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_278 : checkExact blockCheck 12 4 [(2,0,1), (1,0,0)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_279 : checkExact blockCheck 13 4 [(1,2,2), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_280 : checkExact blockCheck 14 4 [(1,2,1), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_281 : checkExact blockCheck 15 4 [(1,1,2), (1,0,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_282 : checkExact blockCheck 16 4 [(1,1,1), (1,0,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_283 : checkExact blockCheck 4 4 [(2,1,2), (0,2,2)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_284 : checkExact blockCheck 5 4 [(2,1,1), (0,2,2)] [(2,2,0)] = true := by decide +kernel

private theorem block_chunk_285 : checkExact blockCheck 6 4 [(2,1,0), (0,2,2)] [(2,2,1)] = true := by decide +kernel

private theorem block_chunk_286 : checkExact blockCheck 7 4 [(2,0,2), (0,2,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_287 : checkExact blockCheck 8 4 [(2,0,1), (0,2,2)] [(2,1,0), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem block_chunk_288 : checkExact blockCheck 9 4 [(2,0,0), (0,2,2)] [(2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_289 : checkExact blockCheck 10 4 [(1,2,1), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem block_chunk_290 : checkExact blockCheck 11 4 [(1,2,0), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_291 : checkExact blockCheck 12 4 [(1,1,2), (0,2,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_292 : checkExact blockCheck 13 4 [(1,1,1), (0,2,2)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_293 : checkExact blockCheck 14 4 [(1,1,0), (0,2,2)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_294 : checkExact blockCheck 15 4 [(1,0,2), (0,2,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_295 : checkExact blockCheck 16 4 [(1,0,1), (0,2,2)] [(1,1,0), (1,1,2), (1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_296 : checkExact blockCheck 17 4 [(1,0,0), (0,2,2)] [(1,1,1), (1,1,2), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_297 : checkExact blockCheck 5 4 [(2,1,2), (0,2,1)] [(2,2,0)] = true := by decide +kernel

private theorem block_chunk_298 : checkExact blockCheck 6 4 [(2,1,1), (0,2,1)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_299 : checkExact blockCheck 7 4 [(2,1,0), (0,2,1)] [(2,2,2)] = true := by decide +kernel

private theorem block_chunk_300 : checkExact blockCheck 8 4 [(2,0,2), (0,2,1)] [(2,1,0), (2,1,1), (2,2,0)] = true := by decide +kernel

private theorem block_chunk_301 : checkExact blockCheck 9 4 [(2,0,1), (0,2,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_302 : checkExact blockCheck 10 4 [(2,0,0), (0,2,1)] [(2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_303 : checkExact blockCheck 11 4 [(1,2,2), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0)] = true := by decide +kernel

private theorem block_chunk_304 : checkExact blockCheck 12 4 [(1,2,0), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_305 : checkExact blockCheck 13 4 [(1,1,2), (0,2,1)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_306 : checkExact blockCheck 14 4 [(1,1,1), (0,2,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_307 : checkExact blockCheck 15 4 [(1,1,0), (0,2,1)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_308 : checkExact blockCheck 16 4 [(1,0,2), (0,2,1)] [(1,1,0), (1,1,1), (1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_309 : checkExact blockCheck 17 4 [(1,0,1), (0,2,1)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_310 : checkExact blockCheck 18 4 [(1,0,0), (0,2,1)] [(1,1,1), (1,1,2), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_311 : checkExact blockCheck 6 4 [(2,1,2), (0,2,0)] [(2,2,1)] = true := by decide +kernel

private theorem block_chunk_312 : checkExact blockCheck 7 4 [(2,1,1), (0,2,0)] [(2,2,2)] = true := by decide +kernel

private theorem block_chunk_313 : checkExact blockCheck 8 4 [(2,1,0), (0,2,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_314 : checkExact blockCheck 9 4 [(2,0,2), (0,2,0)] [(2,1,0), (2,1,1), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_315 : checkExact blockCheck 10 4 [(2,0,1), (0,2,0)] [(2,1,0), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_316 : checkExact blockCheck 11 4 [(2,0,0), (0,2,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_317 : checkExact blockCheck 12 4 [(1,2,2), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_318 : checkExact blockCheck 13 4 [(1,2,1), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_319 : checkExact blockCheck 14 4 [(1,1,2), (0,2,0)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_320 : checkExact blockCheck 15 4 [(1,1,1), (0,2,0)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_321 : checkExact blockCheck 16 4 [(1,1,0), (0,2,0)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_322 : checkExact blockCheck 17 4 [(1,0,2), (0,2,0)] [(1,1,0), (1,1,1), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_323 : checkExact blockCheck 18 4 [(1,0,1), (0,2,0)] [(1,1,0), (1,1,2), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_324 : checkExact blockCheck 19 4 [(1,0,0), (0,2,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_325 : checkExact blockCheck 6 4 [(2,1,1), (0,1,2)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_326 : checkExact blockCheck 7 4 [(2,1,0), (0,1,2)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_327 : checkExact blockCheck 8 4 [(2,0,2), (0,1,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_328 : checkExact blockCheck 9 4 [(2,0,1), (0,1,2)] [(2,1,0), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_329 : checkExact blockCheck 10 4 [(2,0,0), (0,1,2)] [(2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_330 : checkExact blockCheck 11 4 [(1,2,2), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_331 : checkExact blockCheck 12 4 [(1,2,1), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_332 : checkExact blockCheck 13 4 [(1,2,0), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_333 : checkExact blockCheck 14 4 [(1,1,1), (0,1,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_334 : checkExact blockCheck 15 4 [(1,1,0), (0,1,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_335 : checkExact blockCheck 16 4 [(1,0,2), (0,1,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_336 : checkExact blockCheck 17 4 [(1,0,1), (0,1,2)] [(1,1,0), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_337 : checkExact blockCheck 18 4 [(1,0,0), (0,1,2)] [(1,1,1), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_338 : checkExact blockCheck 19 4 [(0,2,1), (0,1,2)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_339 : checkExact blockCheck 20 4 [(0,2,0), (0,1,2)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_340 : checkExact blockCheck 7 4 [(2,1,2), (0,1,1)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_341 : checkExact blockCheck 8 4 [(2,1,0), (0,1,1)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_342 : checkExact blockCheck 9 4 [(2,0,2), (0,1,1)] [(2,1,0), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_343 : checkExact blockCheck 10 4 [(2,0,1), (0,1,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_344 : checkExact blockCheck 11 4 [(2,0,0), (0,1,1)] [(2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_345 : checkExact blockCheck 12 4 [(1,2,2), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_346 : checkExact blockCheck 13 4 [(1,2,1), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_347 : checkExact blockCheck 14 4 [(1,2,0), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_348 : checkExact blockCheck 15 4 [(1,1,2), (0,1,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_349 : checkExact blockCheck 16 4 [(1,1,0), (0,1,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_350 : checkExact blockCheck 17 4 [(1,0,2), (0,1,1)] [(1,1,0), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_351 : checkExact blockCheck 18 4 [(1,0,1), (0,1,1)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_352 : checkExact blockCheck 19 4 [(1,0,0), (0,1,1)] [(1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_353 : checkExact blockCheck 20 4 [(0,2,2), (0,1,1)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_354 : checkExact blockCheck 21 4 [(0,2,0), (0,1,1)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_355 : checkExact blockCheck 8 4 [(2,1,2), (0,1,0)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_356 : checkExact blockCheck 9 4 [(2,1,1), (0,1,0)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_357 : checkExact blockCheck 10 4 [(2,0,2), (0,1,0)] [(2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_358 : checkExact blockCheck 11 4 [(2,0,1), (0,1,0)] [(2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_359 : checkExact blockCheck 12 4 [(2,0,0), (0,1,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_360 : checkExact blockCheck 13 4 [(1,2,2), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_361 : checkExact blockCheck 14 4 [(1,2,1), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_362 : checkExact blockCheck 15 4 [(1,2,0), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_363 : checkExact blockCheck 16 4 [(1,1,2), (0,1,0)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_364 : checkExact blockCheck 17 4 [(1,1,1), (0,1,0)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_365 : checkExact blockCheck 18 4 [(1,0,2), (0,1,0)] [(1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_366 : checkExact blockCheck 19 4 [(1,0,1), (0,1,0)] [(1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_367 : checkExact blockCheck 20 4 [(1,0,0), (0,1,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_368 : checkExact blockCheck 21 4 [(0,2,2), (0,1,0)] [(1,0,0), (1,0,1), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_369 : checkExact blockCheck 22 4 [(0,2,1), (0,1,0)] [(1,0,0), (1,0,1), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_370 : checkExact blockCheck 7 4 [(2,1,2), (0,0,2)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_371 : checkExact blockCheck 8 4 [(2,1,1), (0,0,2)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_372 : checkExact blockCheck 9 4 [(2,1,0), (0,0,2)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_373 : checkExact blockCheck 10 4 [(2,0,1), (0,0,2)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_374 : checkExact blockCheck 11 4 [(2,0,0), (0,0,2)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_375 : checkExact blockCheck 12 4 [(1,2,2), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_376 : checkExact blockCheck 13 4 [(1,2,1), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_377 : checkExact blockCheck 14 4 [(1,2,0), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_378 : checkExact blockCheck 15 4 [(1,1,2), (0,0,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_379 : checkExact blockCheck 16 4 [(1,1,1), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_380 : checkExact blockCheck 17 4 [(1,1,0), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_381 : checkExact blockCheck 18 4 [(1,0,1), (0,0,2)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_382 : checkExact blockCheck 19 4 [(1,0,0), (0,0,2)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_383 : checkExact blockCheck 20 4 [(0,2,1), (0,0,2)] [(1,0,0), (1,0,1), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_384 : checkExact blockCheck 21 4 [(0,2,0), (0,0,2)] [(1,0,0), (1,0,1), (1,1,0), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_385 : checkExact blockCheck 22 4 [(0,1,1), (0,0,2)] [(0,2,0), (1,0,0), (1,0,1), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_386 : checkExact blockCheck 23 4 [(0,1,0), (0,0,2)] [(0,2,1), (1,0,0), (1,0,1), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_387 : checkExact blockCheck 8 4 [(2,1,2), (0,0,1)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_388 : checkExact blockCheck 9 4 [(2,1,1), (0,0,1)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_389 : checkExact blockCheck 10 4 [(2,1,0), (0,0,1)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_390 : checkExact blockCheck 11 4 [(2,0,2), (0,0,1)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_391 : checkExact blockCheck 12 4 [(2,0,0), (0,0,1)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_392 : checkExact blockCheck 13 4 [(1,2,2), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_393 : checkExact blockCheck 14 4 [(1,2,1), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_394 : checkExact blockCheck 15 4 [(1,2,0), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_395 : checkExact blockCheck 16 4 [(1,1,2), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_396 : checkExact blockCheck 17 4 [(1,1,1), (0,0,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_397 : checkExact blockCheck 18 4 [(1,1,0), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_398 : checkExact blockCheck 19 4 [(1,0,2), (0,0,1)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_399 : checkExact blockCheck 20 4 [(1,0,0), (0,0,1)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_400 : checkExact blockCheck 21 4 [(0,2,2), (0,0,1)] [(1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_401 : checkExact blockCheck 22 4 [(0,2,0), (0,0,1)] [(1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_402 : checkExact blockCheck 23 4 [(0,1,2), (0,0,1)] [(0,2,0), (1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_403 : checkExact blockCheck 24 4 [(0,1,0), (0,0,1)] [(0,2,2), (1,0,0), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_404 : checkExact blockCheck 9 4 [(2,1,2), (0,0,0)] [(2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_405 : checkExact blockCheck 10 4 [(2,1,1), (0,0,0)] [(2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_406 : checkExact blockCheck 11 4 [(2,1,0), (0,0,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_407 : checkExact blockCheck 12 4 [(2,0,2), (0,0,0)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_408 : checkExact blockCheck 13 4 [(2,0,1), (0,0,0)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_409 : checkExact blockCheck 14 4 [(1,2,2), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_410 : checkExact blockCheck 15 4 [(1,2,1), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_411 : checkExact blockCheck 16 4 [(1,2,0), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_412 : checkExact blockCheck 17 4 [(1,1,2), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_413 : checkExact blockCheck 18 4 [(1,1,1), (0,0,0)] [(1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_414 : checkExact blockCheck 19 4 [(1,1,0), (0,0,0)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_415 : checkExact blockCheck 20 4 [(1,0,2), (0,0,0)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_416 : checkExact blockCheck 21 4 [(1,0,1), (0,0,0)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_417 : checkExact blockCheck 22 4 [(0,2,2), (0,0,0)] [(1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

private theorem block_chunk_418 : checkExact blockCheck 23 4 [(0,2,1), (0,0,0)] [(1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_419 : checkExact blockCheck 24 4 [(0,1,2), (0,0,0)] [(0,2,1), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_chunk_420 : checkExact blockCheck 25 4 [(0,1,1), (0,0,0)] [(0,2,2), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

private theorem block_exact_6 : checkExact blockCheck 27 6 [] triples = true :=
  (checkExact_step _ 26 5 _ _ _ (checkExact_step _ 25 5 _ _ _ (checkExact_step _ 24 5 _ _ _ (checkExact_step _ 23 5 _ _ _ (checkExact_step _ 22 5 _ _ _ (checkExact_step _ 21 5 _ _ _ (checkExact_step _ 20 5 _ _ _ (checkExact_step _ 19 5 _ _ _ (checkExact_step _ 18 5 _ _ _ (checkExact_step _ 17 5 _ _ _ (checkExact_step _ 16 5 _ _ _ (checkExact_step _ 15 5 _ _ _ (checkExact_step _ 14 5 _ _ _ (checkExact_step _ 13 5 _ _ _ (checkExact_step _ 12 5 _ _ _ (checkExact_step _ 11 5 _ _ _ (checkExact_step _ 10 5 _ _ _ (checkExact_step _ 9 5 _ _ _ (checkExact_step _ 8 5 _ _ _ (checkExact_step _ 7 5 _ _ _ (checkExact_step _ 6 5 _ _ _ (checkExact_step _ 5 5 _ _ _ (checkExact_step _ 4 5 _ _ _ (checkExact_step _ 3 5 _ _ _ (checkExact_step _ 2 5 _ _ _ (checkExact_step _ 1 5 _ _ _ (checkExact_step _ 0 5 _ _ _ rfl rfl) rfl) rfl) (checkExact_step _ 2 4 _ _ _ (checkExact_step _ 1 4 _ _ _ rfl rfl) rfl)) (checkExact_step _ 3 4 _ _ _ (checkExact_step _ 2 4 _ _ _ rfl rfl) rfl)) (checkExact_step _ 4 4 _ _ _ (checkExact_step _ 3 4 _ _ _ rfl rfl) rfl)) (checkExact_step _ 5 4 _ _ _ (checkExact_step _ 4 4 _ _ _ (checkExact_step _ 3 4 _ _ _ (checkExact_step _ 2 4 _ _ _ rfl rfl) rfl) block_chunk_211) block_chunk_212)) (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ (checkExact_step _ 4 4 _ _ _ (checkExact_step _ 3 4 _ _ _ rfl rfl) rfl) block_chunk_213) block_chunk_214)) (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ (checkExact_step _ 4 4 _ _ _ rfl rfl) rfl) block_chunk_215) block_chunk_216)) (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ (checkExact_step _ 4 4 _ _ _ (checkExact_step _ 3 4 _ _ _ (checkExact_step _ 2 4 _ _ _ (checkExact_step _ 1 4 _ _ _ rfl rfl) rfl) block_chunk_217) block_chunk_218) block_chunk_219) block_chunk_220) block_chunk_221) block_chunk_222)) (checkExact_step _ 9 4 _ _ _ (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ (checkExact_step _ 4 4 _ _ _ (checkExact_step _ 3 4 _ _ _ (checkExact_step _ 2 4 _ _ _ rfl rfl) rfl) block_chunk_223) block_chunk_224) block_chunk_225) block_chunk_226) block_chunk_227) block_chunk_228)) (checkExact_step _ 10 4 _ _ _ (checkExact_step _ 9 4 _ _ _ (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ (checkExact_step _ 4 4 _ _ _ (checkExact_step _ 3 4 _ _ _ rfl rfl) rfl) block_chunk_229) block_chunk_230) block_chunk_231) block_chunk_232) block_chunk_233) block_chunk_234)) (checkExact_step _ 11 4 _ _ _ (checkExact_step _ 10 4 _ _ _ (checkExact_step _ 9 4 _ _ _ (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ (checkExact_step _ 4 4 _ _ _ (checkExact_step _ 3 4 _ _ _ (checkExact_step _ 2 4 _ _ _ rfl rfl) rfl) rfl) block_chunk_235) block_chunk_236) block_chunk_237) block_chunk_238) block_chunk_239) block_chunk_240) block_chunk_241)) (checkExact_step _ 12 4 _ _ _ (checkExact_step _ 11 4 _ _ _ (checkExact_step _ 10 4 _ _ _ (checkExact_step _ 9 4 _ _ _ (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ (checkExact_step _ 4 4 _ _ _ (checkExact_step _ 3 4 _ _ _ rfl rfl) rfl) rfl) block_chunk_242) block_chunk_243) block_chunk_244) block_chunk_245) block_chunk_246) block_chunk_247) block_chunk_248)) (checkExact_step _ 13 4 _ _ _ (checkExact_step _ 12 4 _ _ _ (checkExact_step _ 11 4 _ _ _ (checkExact_step _ 10 4 _ _ _ (checkExact_step _ 9 4 _ _ _ (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ (checkExact_step _ 4 4 _ _ _ rfl rfl) rfl) rfl) block_chunk_249) block_chunk_250) block_chunk_251) block_chunk_252) block_chunk_253) block_chunk_254) block_chunk_255)) (checkExact_step _ 14 4 _ _ _ (checkExact_step _ 13 4 _ _ _ (checkExact_step _ 12 4 _ _ _ (checkExact_step _ 11 4 _ _ _ (checkExact_step _ 10 4 _ _ _ (checkExact_step _ 9 4 _ _ _ (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ (checkExact_step _ 4 4 _ _ _ (checkExact_step _ 3 4 _ _ _ rfl rfl) rfl) rfl) block_chunk_256) block_chunk_257) block_chunk_258) block_chunk_259) block_chunk_260) block_chunk_261) block_chunk_262) block_chunk_263) block_chunk_264)) (checkExact_step _ 15 4 _ _ _ (checkExact_step _ 14 4 _ _ _ (checkExact_step _ 13 4 _ _ _ (checkExact_step _ 12 4 _ _ _ (checkExact_step _ 11 4 _ _ _ (checkExact_step _ 10 4 _ _ _ (checkExact_step _ 9 4 _ _ _ (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ (checkExact_step _ 4 4 _ _ _ rfl rfl) rfl) rfl) block_chunk_265) block_chunk_266) block_chunk_267) block_chunk_268) block_chunk_269) block_chunk_270) block_chunk_271) block_chunk_272) block_chunk_273)) (checkExact_step _ 16 4 _ _ _ (checkExact_step _ 15 4 _ _ _ (checkExact_step _ 14 4 _ _ _ (checkExact_step _ 13 4 _ _ _ (checkExact_step _ 12 4 _ _ _ (checkExact_step _ 11 4 _ _ _ (checkExact_step _ 10 4 _ _ _ (checkExact_step _ 9 4 _ _ _ (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ rfl rfl) rfl) rfl) block_chunk_274) block_chunk_275) block_chunk_276) block_chunk_277) block_chunk_278) block_chunk_279) block_chunk_280) block_chunk_281) block_chunk_282)) (checkExact_step _ 17 4 _ _ _ (checkExact_step _ 16 4 _ _ _ (checkExact_step _ 15 4 _ _ _ (checkExact_step _ 14 4 _ _ _ (checkExact_step _ 13 4 _ _ _ (checkExact_step _ 12 4 _ _ _ (checkExact_step _ 11 4 _ _ _ (checkExact_step _ 10 4 _ _ _ (checkExact_step _ 9 4 _ _ _ (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ (checkExact_step _ 4 4 _ _ _ (checkExact_step _ 3 4 _ _ _ (checkExact_step _ 2 4 _ _ _ rfl rfl) rfl) block_chunk_283) block_chunk_284) block_chunk_285) block_chunk_286) block_chunk_287) block_chunk_288) block_chunk_289) block_chunk_290) block_chunk_291) block_chunk_292) block_chunk_293) block_chunk_294) block_chunk_295) block_chunk_296)) (checkExact_step _ 18 4 _ _ _ (checkExact_step _ 17 4 _ _ _ (checkExact_step _ 16 4 _ _ _ (checkExact_step _ 15 4 _ _ _ (checkExact_step _ 14 4 _ _ _ (checkExact_step _ 13 4 _ _ _ (checkExact_step _ 12 4 _ _ _ (checkExact_step _ 11 4 _ _ _ (checkExact_step _ 10 4 _ _ _ (checkExact_step _ 9 4 _ _ _ (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ (checkExact_step _ 4 4 _ _ _ (checkExact_step _ 3 4 _ _ _ rfl rfl) rfl) block_chunk_297) block_chunk_298) block_chunk_299) block_chunk_300) block_chunk_301) block_chunk_302) block_chunk_303) block_chunk_304) block_chunk_305) block_chunk_306) block_chunk_307) block_chunk_308) block_chunk_309) block_chunk_310)) (checkExact_step _ 19 4 _ _ _ (checkExact_step _ 18 4 _ _ _ (checkExact_step _ 17 4 _ _ _ (checkExact_step _ 16 4 _ _ _ (checkExact_step _ 15 4 _ _ _ (checkExact_step _ 14 4 _ _ _ (checkExact_step _ 13 4 _ _ _ (checkExact_step _ 12 4 _ _ _ (checkExact_step _ 11 4 _ _ _ (checkExact_step _ 10 4 _ _ _ (checkExact_step _ 9 4 _ _ _ (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ (checkExact_step _ 4 4 _ _ _ rfl rfl) rfl) block_chunk_311) block_chunk_312) block_chunk_313) block_chunk_314) block_chunk_315) block_chunk_316) block_chunk_317) block_chunk_318) block_chunk_319) block_chunk_320) block_chunk_321) block_chunk_322) block_chunk_323) block_chunk_324)) (checkExact_step _ 20 4 _ _ _ (checkExact_step _ 19 4 _ _ _ (checkExact_step _ 18 4 _ _ _ (checkExact_step _ 17 4 _ _ _ (checkExact_step _ 16 4 _ _ _ (checkExact_step _ 15 4 _ _ _ (checkExact_step _ 14 4 _ _ _ (checkExact_step _ 13 4 _ _ _ (checkExact_step _ 12 4 _ _ _ (checkExact_step _ 11 4 _ _ _ (checkExact_step _ 10 4 _ _ _ (checkExact_step _ 9 4 _ _ _ (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ (checkExact_step _ 4 4 _ _ _ (checkExact_step _ 3 4 _ _ _ rfl rfl) rfl) rfl) block_chunk_325) block_chunk_326) block_chunk_327) block_chunk_328) block_chunk_329) block_chunk_330) block_chunk_331) block_chunk_332) block_chunk_333) block_chunk_334) block_chunk_335) block_chunk_336) block_chunk_337) block_chunk_338) block_chunk_339)) (checkExact_step _ 21 4 _ _ _ (checkExact_step _ 20 4 _ _ _ (checkExact_step _ 19 4 _ _ _ (checkExact_step _ 18 4 _ _ _ (checkExact_step _ 17 4 _ _ _ (checkExact_step _ 16 4 _ _ _ (checkExact_step _ 15 4 _ _ _ (checkExact_step _ 14 4 _ _ _ (checkExact_step _ 13 4 _ _ _ (checkExact_step _ 12 4 _ _ _ (checkExact_step _ 11 4 _ _ _ (checkExact_step _ 10 4 _ _ _ (checkExact_step _ 9 4 _ _ _ (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ (checkExact_step _ 4 4 _ _ _ rfl rfl) rfl) rfl) block_chunk_340) block_chunk_341) block_chunk_342) block_chunk_343) block_chunk_344) block_chunk_345) block_chunk_346) block_chunk_347) block_chunk_348) block_chunk_349) block_chunk_350) block_chunk_351) block_chunk_352) block_chunk_353) block_chunk_354)) (checkExact_step _ 22 4 _ _ _ (checkExact_step _ 21 4 _ _ _ (checkExact_step _ 20 4 _ _ _ (checkExact_step _ 19 4 _ _ _ (checkExact_step _ 18 4 _ _ _ (checkExact_step _ 17 4 _ _ _ (checkExact_step _ 16 4 _ _ _ (checkExact_step _ 15 4 _ _ _ (checkExact_step _ 14 4 _ _ _ (checkExact_step _ 13 4 _ _ _ (checkExact_step _ 12 4 _ _ _ (checkExact_step _ 11 4 _ _ _ (checkExact_step _ 10 4 _ _ _ (checkExact_step _ 9 4 _ _ _ (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ rfl rfl) rfl) rfl) block_chunk_355) block_chunk_356) block_chunk_357) block_chunk_358) block_chunk_359) block_chunk_360) block_chunk_361) block_chunk_362) block_chunk_363) block_chunk_364) block_chunk_365) block_chunk_366) block_chunk_367) block_chunk_368) block_chunk_369)) (checkExact_step _ 23 4 _ _ _ (checkExact_step _ 22 4 _ _ _ (checkExact_step _ 21 4 _ _ _ (checkExact_step _ 20 4 _ _ _ (checkExact_step _ 19 4 _ _ _ (checkExact_step _ 18 4 _ _ _ (checkExact_step _ 17 4 _ _ _ (checkExact_step _ 16 4 _ _ _ (checkExact_step _ 15 4 _ _ _ (checkExact_step _ 14 4 _ _ _ (checkExact_step _ 13 4 _ _ _ (checkExact_step _ 12 4 _ _ _ (checkExact_step _ 11 4 _ _ _ (checkExact_step _ 10 4 _ _ _ (checkExact_step _ 9 4 _ _ _ (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ (checkExact_step _ 4 4 _ _ _ rfl rfl) rfl) rfl) block_chunk_370) block_chunk_371) block_chunk_372) block_chunk_373) block_chunk_374) block_chunk_375) block_chunk_376) block_chunk_377) block_chunk_378) block_chunk_379) block_chunk_380) block_chunk_381) block_chunk_382) block_chunk_383) block_chunk_384) block_chunk_385) block_chunk_386)) (checkExact_step _ 24 4 _ _ _ (checkExact_step _ 23 4 _ _ _ (checkExact_step _ 22 4 _ _ _ (checkExact_step _ 21 4 _ _ _ (checkExact_step _ 20 4 _ _ _ (checkExact_step _ 19 4 _ _ _ (checkExact_step _ 18 4 _ _ _ (checkExact_step _ 17 4 _ _ _ (checkExact_step _ 16 4 _ _ _ (checkExact_step _ 15 4 _ _ _ (checkExact_step _ 14 4 _ _ _ (checkExact_step _ 13 4 _ _ _ (checkExact_step _ 12 4 _ _ _ (checkExact_step _ 11 4 _ _ _ (checkExact_step _ 10 4 _ _ _ (checkExact_step _ 9 4 _ _ _ (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ (checkExact_step _ 5 4 _ _ _ rfl rfl) rfl) rfl) block_chunk_387) block_chunk_388) block_chunk_389) block_chunk_390) block_chunk_391) block_chunk_392) block_chunk_393) block_chunk_394) block_chunk_395) block_chunk_396) block_chunk_397) block_chunk_398) block_chunk_399) block_chunk_400) block_chunk_401) block_chunk_402) block_chunk_403)) (checkExact_step _ 25 4 _ _ _ (checkExact_step _ 24 4 _ _ _ (checkExact_step _ 23 4 _ _ _ (checkExact_step _ 22 4 _ _ _ (checkExact_step _ 21 4 _ _ _ (checkExact_step _ 20 4 _ _ _ (checkExact_step _ 19 4 _ _ _ (checkExact_step _ 18 4 _ _ _ (checkExact_step _ 17 4 _ _ _ (checkExact_step _ 16 4 _ _ _ (checkExact_step _ 15 4 _ _ _ (checkExact_step _ 14 4 _ _ _ (checkExact_step _ 13 4 _ _ _ (checkExact_step _ 12 4 _ _ _ (checkExact_step _ 11 4 _ _ _ (checkExact_step _ 10 4 _ _ _ (checkExact_step _ 9 4 _ _ _ (checkExact_step _ 8 4 _ _ _ (checkExact_step _ 7 4 _ _ _ (checkExact_step _ 6 4 _ _ _ rfl rfl) rfl) rfl) block_chunk_404) block_chunk_405) block_chunk_406) block_chunk_407) block_chunk_408) block_chunk_409) block_chunk_410) block_chunk_411) block_chunk_412) block_chunk_413) block_chunk_414) block_chunk_415) block_chunk_416) block_chunk_417) block_chunk_418) block_chunk_419) block_chunk_420))

end

private theorem block_short (ts : List Triple) (h : ts.length ≤ 4) : blockCheck ts = true := by
  rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, es⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · have he : ([a,b,c,d] : List Triple).erase a = [b,c,d] := by simp
    unfold blockCheck
    rw [Bool.or_eq_true]
    right
    apply List.any_eq_true.mpr
    refine ⟨a, by simp, ?_⟩
    rw [he]
    rfl
  · simp at h

/-- Every labelled small family splits into at most three independent pairs or
singletons, after removing at most one optional boosted vertex. -/
theorem small_family_blocks {ts : List Triple} (h : ts.Sublist triples)
    (hp : ts.Pairwise (fun a b => compatible a b = true)) (hk : ts.length ≤ 6) :
    (∃ p : List (List Triple), p.length ≤ 3 ∧ p.all blockOK = true ∧ p.flatten.Perm ts) ∨
    (∃ b ∈ ts, ∃ p : List (List Triple), p.length ≤ 3 ∧ p.all blockOK = true ∧
      p.flatten.Perm (ts.erase b)) := by
  have hcheck : blockCheck ts = true := by
    by_cases hl : ts.length ≤ 4
    · exact block_short ts hl
    · by_cases he : ts.length = 5
      · exact checkExact_sound blockCheck 27 5 [] triples ts (by decide +kernel) h he hp block_exact_5
      · have hf : ts.length = 6 := by omega
        exact checkExact_sound blockCheck 27 6 [] triples ts (by decide +kernel) h hf hp block_exact_6
  simp only [blockCheck, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.any_eq_true] at hcheck
  rcases hcheck with hn | ⟨b,hb,hn⟩
  · left
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hn
    exact ⟨p,blocks_sound _ _ _ _ hp⟩
  · right
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hn
    exact ⟨b,hb,p,blocks_sound _ _ _ _ hp⟩

end F3ViaB
