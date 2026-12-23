module

public import EFLF3.ViaBInteriorData

public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace F3ViaB

theorem interior_chunk_973 : checkExact interiorCertified 16 3 [(1,0,1), (0,1,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1200 : checkExact interiorCertified 18 3 [(0,1,2), (0,0,0)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1426 : checkExact interiorCertified 21 2 [(1,0,2), (0,2,1), (0,1,2), (0,0,0)] [(1,1,0), (1,1,1), (1,2,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1141 : checkExact interiorCertified 17 3 [(0,1,2), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1270 : checkExact interiorCertified 18 3 [(1,0,0), (0,2,1), (0,1,2)] [(1,1,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1132 : checkExact interiorCertified 17 3 [(0,2,0), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1032 : checkExact interiorCertified 18 3 [(1,0,0), (0,1,0)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_831 : checkExact interiorCertified 16 2 [(0,1,2), (0,0,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_663 : checkExact interiorCertified 13 2 [(0,2,1), (0,1,2)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_566 : checkExact interiorCertified 13 2 [(1,1,1), (1,0,2)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1127 : checkExact interiorCertified 17 2 [(1,0,2), (0,2,2), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_941 : checkExact interiorCertified 14 3 [(1,1,1), (0,2,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_759 : checkExact interiorCertified 15 2 [(1,0,1), (0,0,2)] [(1,2,2), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_528 : checkExact interiorCertified 24 1 [(0,1,2), (0,0,0)] [(0,2,1), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1351 : checkExact interiorCertified 19 2 [(1,1,1), (0,2,1), (0,1,0), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_974 : checkExact interiorCertified 16 2 [(1,1,0), (1,0,1), (0,1,2)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_932 : checkExact interiorCertified 14 2 [(1,1,2), (1,0,1), (0,2,2)] [(1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1134 : checkExact interiorCertified 18 2 [(1,1,1), (0,2,0), (0,0,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_915 : checkExact interiorCertified 14 3 [(1,1,2), (1,0,1)] [(1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1263 : checkExact interiorCertified 17 4 [(1,0,1), (0,1,2)] [(1,1,0), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_942 : checkExact interiorCertified 15 3 [(1,1,0), (0,2,1)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_578 : checkExact interiorCertified 13 2 [(1,2,2), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_427 : checkExact interiorCertified 19 1 [(1,0,0), (0,2,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_455 : checkExact interiorCertified 17 1 [(1,0,2), (0,1,1)] [(1,1,0), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1323 : checkExact interiorCertified 17 2 [(1,1,0), (1,0,1), (0,2,1), (0,0,2)] [(1,2,2), (2,0,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_779 : checkExact interiorCertified 19 1 [(1,0,1), (0,2,0), (0,0,2)] [(1,1,0), (1,1,2), (1,2,2), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_504 : checkExact interiorCertified 17 1 [(1,1,1), (0,0,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1389 : checkExact interiorCertified 20 2 [(1,1,2), (1,0,0), (0,1,0), (0,0,1)] [(1,2,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_843 : checkExact interiorCertified 20 1 [(1,1,1), (0,1,0), (0,0,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_743 : checkExact interiorCertified 18 1 [(1,1,1), (0,2,1), (0,1,0)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_371 : checkExact interiorCertified 14 1 [(1,1,2), (1,0,1)] [(1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1156 : checkExact interiorCertified 18 2 [(1,2,0), (0,1,0), (0,0,1)] [(2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_771 : checkExact interiorCertified 17 1 [(1,1,0), (0,2,1), (0,0,2)] [(1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_662 : checkExact interiorCertified 17 1 [(1,1,1), (1,0,0), (0,1,2)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_501 : checkExact interiorCertified 14 1 [(1,2,1), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_380 : checkExact interiorCertified 14 1 [(1,2,1), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_983 : checkExact interiorCertified 16 1 [(1,1,0), (1,0,1), (0,2,1), (0,1,2)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_856 : checkExact interiorCertified 17 1 [(1,2,0), (1,1,1), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_760 : checkExact interiorCertified 15 1 [(1,2,0), (1,0,1), (0,0,2)] [(2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_661 : checkExact interiorCertified 16 1 [(1,2,1), (1,0,0), (0,1,2)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1306 : checkExact interiorCertified 19 2 [(1,1,1), (1,0,0), (0,2,2), (0,1,0)] [(2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1149 : checkExact interiorCertified 20 1 [(1,1,1), (1,0,0), (0,1,2), (0,0,1)] [(1,2,2), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1070 : checkExact interiorCertified 17 1 [(1,1,0), (1,0,1), (0,2,1), (0,0,2)] [(1,2,2), (2,0,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_358 : checkExact interiorCertified 10 1 [(2,0,0), (1,0,2)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_966 : checkExact interiorCertified 12 3 [(1,2,1), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_449 : checkExact interiorCertified 11 1 [(2,0,0), (0,1,1)] [(2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_314 : checkExact interiorCertified 8 1 [(2,0,0), (1,2,2)] [(2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_939 : checkExact interiorCertified 12 3 [(1,2,0), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_576 : checkExact interiorCertified 11 2 [(2,0,2), (1,0,0)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_462 : checkExact interiorCertified 9 1 [(2,1,1), (0,1,0)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_339 : checkExact interiorCertified 7 1 [(2,1,0), (1,1,1)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1231 : checkExact interiorCertified 14 4 [(1,1,0), (1,0,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_77 : checkExact interiorCertified 9 0 [(2,0,0), (1,1,2)] [(2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_64 : checkExact interiorCertified 5 0 [(2,1,2), (1,2,0)] [(2,2,1)] = true := by decide +kernel

theorem interior_chunk_55 : checkExact interiorCertified 3 0 [(2,2,0), (1,2,1)] [] = true := by decide +kernel

theorem interior_chunk_44 : checkExact interiorCertified 6 0 [(2,1,2), (2,0,0)] [(2,2,1)] = true := by decide +kernel

theorem interior_chunk_323 : checkExact interiorCertified 5 1 [(2,1,2), (1,2,0)] [(2,2,1)] = true := by decide +kernel

theorem interior_chunk_292 : checkExact interiorCertified 20 0 [(1,0,2), (0,0,0)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_274 : checkExact interiorCertified 21 0 [(0,2,2), (0,0,1)] [(1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_255 : checkExact interiorCertified 21 0 [(0,2,0), (0,0,2)] [(1,0,0), (1,0,1), (1,1,0), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_237 : checkExact interiorCertified 22 0 [(0,2,1), (0,1,0)] [(1,0,0), (1,0,1), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_219 : checkExact interiorCertified 21 0 [(0,2,0), (0,1,1)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_200 : checkExact interiorCertified 19 0 [(0,2,1), (0,1,2)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_183 : checkExact interiorCertified 19 0 [(1,0,0), (0,2,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_165 : checkExact interiorCertified 16 0 [(1,0,2), (0,2,1)] [(1,1,0), (1,1,1), (1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_147 : checkExact interiorCertified 13 0 [(1,1,1), (0,2,2)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_129 : checkExact interiorCertified 10 0 [(2,1,0), (1,0,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_110 : checkExact interiorCertified 13 0 [(1,1,1), (1,0,2)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_917 : checkExact interiorCertified 13 4 [(1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_549 : checkExact interiorCertified 8 3 [(1,1,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_329 : checkExact interiorCertified 5 2 [(1,1,2)] [(2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1229 : checkExact interiorCertified 13 5 [(1,0,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

end F3ViaB
