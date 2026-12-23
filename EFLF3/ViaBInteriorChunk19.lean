module

public import EFLF3.ViaBInteriorData

public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace F3ViaB

theorem interior_chunk_1289 : checkExact interiorCertified 18 4 [(0,2,0), (0,1,1)] [(1,1,0), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1004 : checkExact interiorCertified 18 3 [(1,0,0), (0,1,1)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1209 : checkExact interiorCertified 19 2 [(0,2,1), (0,1,2), (0,0,0)] [(1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1373 : checkExact interiorCertified 19 4 [(0,1,2), (0,0,1)] [(1,1,1), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1300 : checkExact interiorCertified 20 4 [(1,0,0), (0,1,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1157 : checkExact interiorCertified 19 2 [(1,1,2), (0,1,0), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1049 : checkExact interiorCertified 20 2 [(1,0,0), (0,2,1), (0,1,0)] [(1,1,2), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_874 : checkExact interiorCertified 17 2 [(0,2,1), (0,0,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_705 : checkExact interiorCertified 15 2 [(0,2,0), (0,1,1)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_581 : checkExact interiorCertified 16 2 [(1,1,1), (1,0,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1161 : checkExact interiorCertified 20 2 [(1,0,0), (0,1,0), (0,0,1)] [(1,2,1), (1,2,2), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1016 : checkExact interiorCertified 17 2 [(1,1,0), (0,2,0), (0,1,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_592 : checkExact interiorCertified 12 2 [(1,0,2), (0,2,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_443 : checkExact interiorCertified 20 1 [(0,2,0), (0,1,2)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1379 : checkExact interiorCertified 18 3 [(0,2,0), (0,1,2), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_986 : checkExact interiorCertified 15 2 [(1,1,1), (0,2,0), (0,1,2)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_947 : checkExact interiorCertified 15 2 [(1,1,2), (1,0,1), (0,2,1)] [(1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1185 : checkExact interiorCertified 19 2 [(1,1,0), (0,2,2), (0,0,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_971 : checkExact interiorCertified 14 2 [(1,1,1), (1,0,2), (0,1,2)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1298 : checkExact interiorCertified 18 4 [(1,0,2), (0,1,0)] [(1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1002 : checkExact interiorCertified 16 2 [(1,1,2), (1,0,1), (0,1,1)] [(1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_489 : checkExact interiorCertified 19 1 [(1,0,0), (0,0,2)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_795 : checkExact interiorCertified 21 1 [(1,0,0), (0,1,0), (0,0,2)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_587 : checkExact interiorCertified 11 2 [(1,2,0), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1350 : checkExact interiorCertified 18 2 [(1,1,2), (0,2,1), (0,1,0), (0,0,2)] [(1,2,0), (2,0,0), (2,0,1), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_837 : checkExact interiorCertified 21 1 [(1,0,0), (0,1,2), (0,0,1)] [(1,1,1), (1,2,1), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_667 : checkExact interiorCertified 16 1 [(1,0,2), (0,2,1), (0,1,2)] [(1,1,0), (1,1,1), (1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1431 : checkExact interiorCertified 21 2 [(1,1,0), (1,0,2), (0,1,1), (0,0,0)] [(1,2,1), (2,0,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_892 : checkExact interiorCertified 20 1 [(1,1,2), (0,1,1), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_785 : checkExact interiorCertified 18 1 [(1,1,0), (0,1,1), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_394 : checkExact interiorCertified 14 1 [(1,1,0), (0,2,2)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1213 : checkExact interiorCertified 22 1 [(1,0,1), (0,2,1), (0,1,2), (0,0,0)] [(1,1,0), (1,2,0), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_815 : checkExact interiorCertified 18 1 [(1,1,2), (1,0,0), (0,0,1)] [(1,2,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_694 : checkExact interiorCertified 17 1 [(1,1,0), (1,0,1), (0,1,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_594 : checkExact interiorCertified 13 1 [(1,1,1), (1,0,2), (0,2,2)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_420 : checkExact interiorCertified 12 1 [(1,2,2), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1152 : checkExact interiorCertified 19 1 [(1,1,0), (0,2,0), (0,1,2), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_783 : checkExact interiorCertified 16 1 [(1,2,0), (0,1,1), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_689 : checkExact interiorCertified 15 1 [(1,2,0), (1,0,2), (0,1,1)] [(2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_593 : checkExact interiorCertified 12 1 [(1,2,0), (1,0,2), (0,2,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1166 : checkExact interiorCertified 20 1 [(1,1,1), (0,2,2), (0,1,0), (0,0,1)] [(1,2,0), (2,0,0), (2,0,2), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1087 : checkExact interiorCertified 17 1 [(1,1,2), (1,0,1), (0,1,1), (0,0,2)] [(1,2,0), (2,0,0), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_516 : checkExact interiorCertified 12 1 [(2,0,2), (0,0,0)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_480 : checkExact interiorCertified 10 1 [(2,0,1), (0,0,2)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1398 : checkExact interiorCertified 18 4 [(1,1,1), (0,0,0)] [(1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_902 : checkExact interiorCertified 11 3 [(1,2,2), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_333 : checkExact interiorCertified 8 1 [(2,0,1), (1,1,2)] [(2,1,0), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1023 : checkExact interiorCertified 13 3 [(1,2,2), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_496 : checkExact interiorCertified 9 1 [(2,1,1), (0,0,1)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_356 : checkExact interiorCertified 8 1 [(2,1,0), (1,0,2)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1239 : checkExact interiorCertified 12 4 [(1,1,2), (0,2,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_90 : checkExact interiorCertified 4 0 [(2,2,2), (1,1,0)] [] = true := by decide +kernel

theorem interior_chunk_81 : checkExact interiorCertified 4 0 [(2,2,1), (1,1,1)] [] = true := by decide +kernel

theorem interior_chunk_67 : checkExact interiorCertified 8 0 [(2,0,2), (1,2,0)] [(2,1,0), (2,1,1), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_56 : checkExact interiorCertified 4 0 [(2,1,2), (1,2,1)] [(2,2,0)] = true := by decide +kernel

theorem interior_chunk_49 : checkExact interiorCertified 4 0 [(2,1,1), (1,2,2)] [(2,2,0)] = true := by decide +kernel

theorem interior_chunk_36 : checkExact interiorCertified 4 0 [(2,1,1), (2,0,2)] [(2,2,0)] = true := by decide +kernel

theorem interior_chunk_297 : checkExact interiorCertified 25 0 [(0,1,1), (0,0,0)] [(0,2,2), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_279 : checkExact interiorCertified 7 0 [(2,2,1), (0,0,0)] [] = true := by decide +kernel

theorem interior_chunk_26 : checkExact interiorCertified 26 0 [(0,0,0)] [(0,1,1), (0,1,2), (0,2,1), (0,2,2), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_241 : checkExact interiorCertified 7 0 [(2,1,2), (0,0,2)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_223 : checkExact interiorCertified 8 0 [(2,1,2), (0,1,0)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_205 : checkExact interiorCertified 7 0 [(2,1,2), (0,1,1)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_188 : checkExact interiorCertified 7 0 [(2,1,0), (0,1,2)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_17 : checkExact interiorCertified 17 0 [(1,0,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_151 : checkExact interiorCertified 17 0 [(1,0,0), (0,2,2)] [(1,1,1), (1,1,2), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_133 : checkExact interiorCertified 14 0 [(1,2,1), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_115 : checkExact interiorCertified 7 0 [(2,1,2), (1,0,1)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_993 : checkExact interiorCertified 12 4 [(0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_582 : checkExact interiorCertified 7 3 [(0,2,2)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_373 : checkExact interiorCertified 8 2 [(1,0,0)] [(2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1252 : checkExact interiorCertified 14 5 [(0,2,0)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

end F3ViaB
