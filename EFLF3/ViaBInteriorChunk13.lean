module

public import EFLF3.ViaBInteriorData

public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace F3ViaB

theorem interior_chunk_1375 : checkExact interiorCertified 19 3 [(1,0,2), (0,1,2), (0,0,1)] [(1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1046 : checkExact interiorCertified 19 2 [(1,0,2), (0,2,1), (0,1,0)] [(1,1,1), (1,2,0), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1342 : checkExact interiorCertified 20 2 [(1,0,0), (0,2,0), (0,1,1), (0,0,2)] [(1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_985 : checkExact interiorCertified 15 3 [(0,2,0), (0,1,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1343 : checkExact interiorCertified 19 4 [(0,1,0), (0,0,2)] [(1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1193 : checkExact interiorCertified 19 2 [(1,1,1), (0,2,1), (0,0,0)] [(1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1076 : checkExact interiorCertified 18 2 [(1,1,0), (0,2,0), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_987 : checkExact interiorCertified 16 2 [(1,1,0), (0,2,0), (0,1,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_757 : checkExact interiorCertified 16 2 [(1,1,0), (0,0,2)] [(1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_611 : checkExact interiorCertified 15 2 [(1,1,0), (0,2,1)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1204 : checkExact interiorCertified 19 2 [(1,0,2), (0,1,2), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1061 : checkExact interiorCertified 17 3 [(1,0,0), (0,0,2)] [(1,2,1), (1,2,2), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_651 : checkExact interiorCertified 14 2 [(1,1,0), (0,1,2)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_491 : checkExact interiorCertified 21 1 [(0,2,0), (0,0,2)] [(1,0,0), (1,0,1), (1,1,0), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1423 : checkExact interiorCertified 19 3 [(0,2,1), (0,1,2), (0,0,0)] [(1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1192 : checkExact interiorCertified 18 2 [(1,1,2), (0,2,1), (0,0,0)] [(1,2,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1320 : checkExact interiorCertified 16 3 [(1,1,1), (0,2,1), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1037 : checkExact interiorCertified 17 2 [(1,1,1), (0,2,2), (0,1,0)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1432 : checkExact interiorCertified 21 3 [(1,0,1), (0,1,1), (0,0,0)] [(1,2,0), (1,2,2), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1122 : checkExact interiorCertified 19 2 [(1,1,1), (1,0,0), (0,0,1)] [(1,2,2), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_800 : checkExact interiorCertified 13 2 [(1,2,2), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_548 : checkExact interiorCertified 11 2 [(1,2,0), (1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_852 : checkExact interiorCertified 16 2 [(1,2,0), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_682 : checkExact interiorCertified 13 2 [(1,2,1), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1437 : checkExact interiorCertified 21 2 [(1,1,0), (0,2,2), (0,1,1), (0,0,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_933 : checkExact interiorCertified 15 2 [(1,1,0), (1,0,1), (0,2,2)] [(2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_710 : checkExact interiorCertified 19 1 [(1,0,1), (0,2,0), (0,1,1)] [(1,1,0), (1,1,2), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_438 : checkExact interiorCertified 15 1 [(1,1,0), (0,1,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1312 : checkExact interiorCertified 20 2 [(1,1,1), (1,0,0), (0,2,1), (0,1,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_669 : checkExact interiorCertified 18 1 [(1,0,0), (0,2,1), (0,1,2)] [(1,1,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1362 : checkExact interiorCertified 18 3 [(1,1,0), (0,2,2), (0,0,1)] [(1,2,1), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_876 : checkExact interiorCertified 18 1 [(1,1,2), (0,2,1), (0,0,0)] [(1,2,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_861 : checkExact interiorCertified 18 1 [(1,1,1), (1,0,2), (0,0,0)] [(1,2,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_731 : checkExact interiorCertified 18 1 [(1,1,2), (1,0,0), (0,1,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_618 : checkExact interiorCertified 16 1 [(1,1,0), (1,0,1), (0,2,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_451 : checkExact interiorCertified 13 1 [(1,2,1), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_343 : checkExact interiorCertified 11 1 [(1,2,2), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_810 : checkExact interiorCertified 16 1 [(1,2,0), (1,0,2), (0,0,1)] [(2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_722 : checkExact interiorCertified 16 1 [(1,2,0), (1,1,1), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_620 : checkExact interiorCertified 16 1 [(1,1,2), (1,0,0), (0,2,1)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1206 : checkExact interiorCertified 20 1 [(1,1,0), (1,0,2), (0,1,2), (0,0,0)] [(1,2,1), (2,0,1), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1104 : checkExact interiorCertified 20 1 [(1,1,1), (1,0,0), (0,1,0), (0,0,2)] [(1,2,2), (2,0,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1196 : checkExact interiorCertified 20 1 [(1,1,0), (1,0,2), (0,2,1), (0,0,0)] [(2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_419 : checkExact interiorCertified 11 1 [(2,0,0), (0,2,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1355 : checkExact interiorCertified 16 4 [(1,1,2), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_388 : checkExact interiorCertified 8 1 [(2,0,1), (0,2,2)] [(2,1,0), (2,1,2), (2,2,0)] = true := by decide +kernel

theorem interior_chunk_1170 : checkExact interiorCertified 14 3 [(1,2,2), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_748 : checkExact interiorCertified 10 2 [(2,0,1), (0,0,2)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_537 : checkExact interiorCertified 8 2 [(2,0,1), (1,2,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_376 : checkExact interiorCertified 10 1 [(2,1,0), (1,0,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1253 : checkExact interiorCertified 14 4 [(1,1,2), (0,2,0)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_96 : checkExact interiorCertified 10 0 [(2,0,1), (1,1,0)] [(2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_87 : checkExact interiorCertified 10 0 [(2,0,0), (1,1,1)] [(2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_70 : checkExact interiorCertified 2 0 [(2,2,2), (1,1,2)] [] = true := by decide +kernel

theorem interior_chunk_6 : checkExact interiorCertified 6 0 [(2,0,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_533 : checkExact interiorCertified 7 2 [(2,0,1), (1,2,2)] [(2,1,0), (2,1,2), (2,2,0)] = true := by decide +kernel

theorem interior_chunk_399 : checkExact interiorCertified 5 1 [(2,1,2), (0,2,1)] [(2,2,0)] = true := by decide +kernel

theorem interior_chunk_304 : checkExact interiorCertified 6 1 [(2,1,0), (2,0,1)] [(2,2,2)] = true := by decide +kernel

theorem interior_chunk_284 : checkExact interiorCertified 12 0 [(2,0,2), (0,0,0)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_265 : checkExact interiorCertified 12 0 [(2,0,0), (0,0,1)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_247 : checkExact interiorCertified 13 0 [(1,2,1), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_229 : checkExact interiorCertified 14 0 [(1,2,1), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_210 : checkExact interiorCertified 12 0 [(1,2,2), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_193 : checkExact interiorCertified 12 0 [(1,2,1), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_175 : checkExact interiorCertified 11 0 [(2,0,0), (0,2,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_157 : checkExact interiorCertified 8 0 [(2,0,2), (0,2,1)] [(2,1,0), (2,1,1), (2,2,0)] = true := by decide +kernel

theorem interior_chunk_139 : checkExact interiorCertified 5 0 [(2,1,1), (0,2,2)] [(2,2,0)] = true := by decide +kernel

theorem interior_chunk_120 : checkExact interiorCertified 12 0 [(1,2,2), (1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_102 : checkExact interiorCertified 5 0 [(2,2,0), (1,0,2)] [] = true := by decide +kernel

theorem interior_chunk_747 : checkExact interiorCertified 10 3 [(0,0,2)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_460 : checkExact interiorCertified 8 2 [(0,1,0)] [(2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1396 : checkExact interiorCertified 17 5 [(0,0,0)] [(1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

end F3ViaB
