module

public import EFLF3.ViaBInteriorData

public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace F3ViaB

theorem interior_chunk_1301 : checkExact interiorCertified 18 4 [(0,2,2), (0,1,0)] [(1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1013 : checkExact interiorCertified 19 2 [(1,0,0), (0,2,2), (0,1,1)] [(1,1,2), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1223 : checkExact interiorCertified 20 2 [(0,2,2), (0,1,1), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1400 : checkExact interiorCertified 20 4 [(1,0,2), (0,0,0)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1304 : checkExact interiorCertified 19 3 [(1,0,1), (0,2,2), (0,1,0)] [(1,1,2), (1,2,0), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1159 : checkExact interiorCertified 20 2 [(1,0,2), (0,1,0), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1055 : checkExact interiorCertified 15 3 [(1,1,2), (0,0,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_881 : checkExact interiorCertified 17 2 [(0,1,2), (0,0,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_723 : checkExact interiorCertified 16 2 [(1,0,2), (0,1,0)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_590 : checkExact interiorCertified 13 2 [(1,1,1), (0,2,2)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1176 : checkExact interiorCertified 18 3 [(1,0,2), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1026 : checkExact interiorCertified 16 3 [(1,1,2), (0,1,0)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_609 : checkExact interiorCertified 13 2 [(1,1,1), (0,2,1)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_458 : checkExact interiorCertified 20 1 [(0,2,2), (0,1,1)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1381 : checkExact interiorCertified 19 2 [(1,1,0), (0,2,0), (0,1,2), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1067 : checkExact interiorCertified 17 2 [(1,1,0), (0,2,1), (0,0,2)] [(1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1275 : checkExact interiorCertified 18 3 [(1,0,0), (0,2,0), (0,1,2)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1005 : checkExact interiorCertified 18 2 [(1,1,2), (1,0,0), (0,1,1)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1385 : checkExact interiorCertified 20 3 [(1,1,1), (0,1,0), (0,0,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1033 : checkExact interiorCertified 18 2 [(1,1,2), (1,0,0), (0,1,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_683 : checkExact interiorCertified 14 2 [(1,2,0), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_506 : checkExact interiorCertified 19 1 [(1,0,2), (0,0,1)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_801 : checkExact interiorCertified 14 2 [(1,2,1), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_606 : checkExact interiorCertified 11 2 [(1,2,2), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0)] = true := by decide +kernel

theorem interior_chunk_1364 : checkExact interiorCertified 18 2 [(1,1,0), (1,0,2), (0,2,2), (0,0,1)] [(1,2,1), (2,0,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_844 : checkExact interiorCertified 21 1 [(1,0,2), (0,1,0), (0,0,1)] [(1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_668 : checkExact interiorCertified 17 1 [(1,0,1), (0,2,1), (0,1,2)] [(1,1,0), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1433 : checkExact interiorCertified 21 2 [(1,1,2), (1,0,1), (0,1,1), (0,0,0)] [(1,2,0), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_893 : checkExact interiorCertified 21 1 [(1,1,0), (0,1,1), (0,0,0)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_792 : checkExact interiorCertified 18 1 [(1,1,2), (0,1,0), (0,0,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_407 : checkExact interiorCertified 13 1 [(1,1,2), (0,2,1)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1215 : checkExact interiorCertified 19 2 [(1,2,0), (0,1,1), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_816 : checkExact interiorCertified 19 1 [(1,1,1), (1,0,0), (0,0,1)] [(1,2,2), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_697 : checkExact interiorCertified 18 1 [(1,1,2), (1,0,0), (0,1,1)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_595 : checkExact interiorCertified 14 1 [(1,1,0), (1,0,2), (0,2,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_421 : checkExact interiorCertified 13 1 [(1,2,1), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1165 : checkExact interiorCertified 19 1 [(1,1,2), (0,2,2), (0,1,0), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_790 : checkExact interiorCertified 16 1 [(1,2,1), (0,1,0), (0,0,2)] [(2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_692 : checkExact interiorCertified 15 1 [(1,2,0), (1,0,1), (0,1,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_598 : checkExact interiorCertified 15 1 [(1,1,0), (1,0,1), (0,2,2)] [(2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1187 : checkExact interiorCertified 18 1 [(1,1,1), (1,0,2), (0,2,2), (0,0,0)] [(1,2,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1088 : checkExact interiorCertified 18 1 [(1,1,0), (1,0,1), (0,1,1), (0,0,2)] [(1,2,2), (2,0,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_517 : checkExact interiorCertified 13 1 [(2,0,1), (0,0,0)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_481 : checkExact interiorCertified 11 1 [(2,0,0), (0,0,2)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1399 : checkExact interiorCertified 19 4 [(1,1,0), (0,0,0)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_903 : checkExact interiorCertified 12 3 [(1,2,0), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_334 : checkExact interiorCertified 9 1 [(2,0,0), (1,1,2)] [(2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1024 : checkExact interiorCertified 14 3 [(1,2,1), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_497 : checkExact interiorCertified 10 1 [(2,1,0), (0,0,1)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_364 : checkExact interiorCertified 7 1 [(2,1,2), (1,0,1)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1240 : checkExact interiorCertified 13 4 [(1,1,1), (0,2,2)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_91 : checkExact interiorCertified 5 0 [(2,2,1), (1,1,0)] [] = true := by decide +kernel

theorem interior_chunk_82 : checkExact interiorCertified 5 0 [(2,2,0), (1,1,1)] [] = true := by decide +kernel

theorem interior_chunk_678 : checkExact interiorCertified 9 2 [(2,0,2), (0,1,1)] [(2,1,0), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_57 : checkExact interiorCertified 5 0 [(2,1,1), (1,2,1)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_5 : checkExact interiorCertified 5 0 [(2,1,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_37 : checkExact interiorCertified 5 0 [(2,1,0), (2,0,2)] [(2,2,1)] = true := by decide +kernel

theorem interior_chunk_3 : checkExact interiorCertified 3 0 [(2,1,2)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_28 : checkExact interiorCertified 1 0 [(2,2,1), (2,1,2)] [] = true := by decide +kernel

theorem interior_chunk_260 : checkExact interiorCertified 7 0 [(2,2,0), (0,0,1)] [] = true := by decide +kernel

theorem interior_chunk_242 : checkExact interiorCertified 8 0 [(2,1,1), (0,0,2)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_224 : checkExact interiorCertified 9 0 [(2,1,1), (0,1,0)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_206 : checkExact interiorCertified 8 0 [(2,1,0), (0,1,1)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_189 : checkExact interiorCertified 8 0 [(2,0,2), (0,1,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_170 : checkExact interiorCertified 6 0 [(2,1,2), (0,2,0)] [(2,2,1)] = true := by decide +kernel

theorem interior_chunk_152 : checkExact interiorCertified 3 0 [(2,2,2), (0,2,1)] [] = true := by decide +kernel

theorem interior_chunk_134 : checkExact interiorCertified 15 0 [(1,1,2), (1,0,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_116 : checkExact interiorCertified 8 0 [(2,1,1), (1,0,1)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_0 : checkExact interiorCertified 0 0 [(2,2,2)] [] = true := by decide +kernel

theorem interior_chunk_602 : checkExact interiorCertified 8 3 [(0,2,1)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_383 : checkExact interiorCertified 4 2 [(0,2,2)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1259 : checkExact interiorCertified 14 5 [(0,1,2)] [(1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

end F3ViaB
