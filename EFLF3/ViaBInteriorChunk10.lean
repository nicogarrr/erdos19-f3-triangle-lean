module

public import EFLF3.ViaBInteriorData

public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace F3ViaB

theorem interior_chunk_1414 : checkExact interiorCertified 21 3 [(1,0,1), (0,2,1), (0,0,0)] [(1,1,2), (1,2,0), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1096 : checkExact interiorCertified 17 3 [(0,1,0), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1363 : checkExact interiorCertified 18 3 [(1,0,2), (0,2,2), (0,0,1)] [(1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1011 : checkExact interiorCertified 17 2 [(1,0,1), (0,2,2), (0,1,1)] [(1,1,2), (1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1216 : checkExact interiorCertified 20 2 [(1,1,2), (0,1,1), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1089 : checkExact interiorCertified 19 2 [(1,0,0), (0,1,1), (0,0,2)] [(1,2,1), (1,2,2), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1001 : checkExact interiorCertified 16 3 [(1,0,1), (0,1,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_781 : checkExact interiorCertified 15 2 [(0,1,1), (0,0,2)] [(1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_628 : checkExact interiorCertified 14 2 [(1,1,2), (0,2,0)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1266 : checkExact interiorCertified 15 3 [(1,0,2), (0,2,1), (0,1,2)] [(1,1,1), (1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1084 : checkExact interiorCertified 17 2 [(1,1,2), (0,1,1), (0,0,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_813 : checkExact interiorCertified 17 2 [(1,0,0), (0,0,1)] [(1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_686 : checkExact interiorCertified 15 2 [(1,1,0), (0,1,1)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_526 : checkExact interiorCertified 22 1 [(0,2,2), (0,0,0)] [(1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1435 : checkExact interiorCertified 20 3 [(0,2,2), (0,1,1), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1311 : checkExact interiorCertified 20 3 [(1,0,0), (0,2,1), (0,1,0)] [(1,1,2), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1328 : checkExact interiorCertified 18 3 [(1,0,1), (0,2,0), (0,0,2)] [(1,1,2), (1,2,2), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1063 : checkExact interiorCertified 18 2 [(1,1,1), (1,0,0), (0,0,2)] [(1,2,2), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_838 : checkExact interiorCertified 22 1 [(0,2,0), (0,1,2), (0,0,1)] [(1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1243 : checkExact interiorCertified 16 4 [(1,0,1), (0,2,2)] [(1,1,0), (1,1,2), (1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_851 : checkExact interiorCertified 15 2 [(1,2,1), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_559 : checkExact interiorCertified 12 2 [(1,2,2), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_886 : checkExact interiorCertified 21 1 [(1,0,2), (0,1,2), (0,0,0)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_772 : checkExact interiorCertified 18 1 [(1,0,1), (0,2,1), (0,0,2)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_410 : checkExact interiorCertified 16 1 [(1,0,2), (0,2,1)] [(1,1,0), (1,1,1), (1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1269 : checkExact interiorCertified 16 2 [(1,1,0), (1,0,1), (0,2,1), (0,1,2)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_469 : checkExact interiorCertified 16 1 [(1,1,2), (0,1,0)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1346 : checkExact interiorCertified 19 2 [(1,1,2), (1,0,1), (0,1,0), (0,0,2)] [(1,2,0), (2,0,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_793 : checkExact interiorCertified 19 1 [(1,1,1), (0,1,0), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_700 : checkExact interiorCertified 15 1 [(1,1,2), (0,2,2), (0,1,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1404 : checkExact interiorCertified 19 3 [(1,1,0), (0,2,2), (0,0,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1095 : checkExact interiorCertified 20 1 [(1,0,0), (0,2,0), (0,1,1), (0,0,2)] [(1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_742 : checkExact interiorCertified 17 1 [(1,1,2), (0,2,1), (0,1,0)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_637 : checkExact interiorCertified 17 1 [(1,1,0), (1,0,1), (0,2,0)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_467 : checkExact interiorCertified 14 1 [(1,2,1), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_352 : checkExact interiorCertified 13 1 [(1,2,1), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_868 : checkExact interiorCertified 16 1 [(1,2,0), (0,2,2), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_825 : checkExact interiorCertified 16 1 [(1,2,1), (0,2,0), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_730 : checkExact interiorCertified 17 1 [(1,2,1), (1,0,0), (0,1,0)] [(2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_636 : checkExact interiorCertified 16 1 [(1,1,2), (1,0,1), (0,2,0)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1219 : checkExact interiorCertified 21 1 [(1,1,0), (1,0,2), (0,1,1), (0,0,0)] [(1,2,1), (2,0,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1129 : checkExact interiorCertified 18 1 [(1,1,0), (1,0,2), (0,2,2), (0,0,1)] [(1,2,1), (2,0,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1019 : checkExact interiorCertified 18 1 [(1,1,0), (1,0,1), (0,2,0), (0,1,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_320 : checkExact interiorCertified 8 1 [(2,0,1), (1,2,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_908 : checkExact interiorCertified 11 3 [(1,2,1), (1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_404 : checkExact interiorCertified 10 1 [(2,0,0), (0,2,1)] [(2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1261 : checkExact interiorCertified 15 4 [(1,1,0), (0,1,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_799 : checkExact interiorCertified 12 2 [(2,0,0), (0,0,1)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_551 : checkExact interiorCertified 9 2 [(2,0,1), (1,1,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_416 : checkExact interiorCertified 8 1 [(2,1,0), (0,2,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_309 : checkExact interiorCertified 3 1 [(2,1,2), (1,2,2)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_99 : checkExact interiorCertified 13 0 [(1,2,1), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_9 : checkExact interiorCertified 9 0 [(1,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_714 : checkExact interiorCertified 11 2 [(2,0,1), (0,1,0)] [(2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_605 : checkExact interiorCertified 10 2 [(2,0,0), (0,2,1)] [(2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_538 : checkExact interiorCertified 9 2 [(2,0,0), (1,2,1)] [(2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_401 : checkExact interiorCertified 7 1 [(2,1,0), (0,2,1)] [(2,2,2)] = true := by decide +kernel

theorem interior_chunk_31 : checkExact interiorCertified 3 0 [(2,2,0), (2,1,1)] [] = true := by decide +kernel

theorem interior_chunk_287 : checkExact interiorCertified 15 0 [(1,2,1), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_268 : checkExact interiorCertified 15 0 [(1,2,0), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_25 : checkExact interiorCertified 25 0 [(0,0,1)] [(0,1,0), (0,1,2), (0,2,0), (0,2,2), (1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_231 : checkExact interiorCertified 16 0 [(1,1,2), (0,1,0)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_213 : checkExact interiorCertified 15 0 [(1,1,2), (0,1,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_196 : checkExact interiorCertified 15 0 [(1,1,0), (0,1,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_178 : checkExact interiorCertified 14 0 [(1,1,2), (0,2,0)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_16 : checkExact interiorCertified 16 0 [(1,0,1)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_141 : checkExact interiorCertified 7 0 [(2,0,2), (0,2,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_123 : checkExact interiorCertified 15 0 [(1,1,0), (1,0,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_105 : checkExact interiorCertified 8 0 [(2,1,0), (1,0,2)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_897 : checkExact interiorCertified 12 5 [] [(1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_512 : checkExact interiorCertified 9 2 [(0,0,0)] [(2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_299 : checkExact interiorCertified 4 2 [(2,0,2)] [(2,2,0), (2,2,1)] = true := by decide +kernel

end F3ViaB
