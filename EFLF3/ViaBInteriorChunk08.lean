module

public import EFLF3.ViaBInteriorData

public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace F3ViaB

theorem interior_chunk_1428 : checkExact interiorCertified 21 4 [(0,1,1), (0,0,0)] [(1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1116 : checkExact interiorCertified 18 3 [(1,1,0), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1382 : checkExact interiorCertified 20 2 [(1,0,2), (0,2,0), (0,1,2), (0,0,1)] [(1,1,0), (1,1,1), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1082 : checkExact interiorCertified 16 3 [(0,1,1), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1242 : checkExact interiorCertified 15 4 [(1,0,2), (0,2,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1100 : checkExact interiorCertified 19 2 [(1,0,1), (0,1,0), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1009 : checkExact interiorCertified 16 2 [(1,0,2), (0,2,2), (0,1,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_803 : checkExact interiorCertified 15 2 [(1,1,2), (0,0,1)] [(1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_632 : checkExact interiorCertified 15 2 [(1,0,2), (0,2,0)] [(1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1305 : checkExact interiorCertified 19 3 [(1,0,0), (0,2,2), (0,1,0)] [(1,1,2), (1,2,1), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1098 : checkExact interiorCertified 18 2 [(1,1,2), (0,1,0), (0,0,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_859 : checkExact interiorCertified 17 2 [(1,0,2), (0,0,0)] [(1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_719 : checkExact interiorCertified 15 2 [(1,1,2), (0,1,0)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_492 : checkExact interiorCertified 22 1 [(0,1,1), (0,0,2)] [(0,2,0), (1,0,0), (1,0,1), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1340 : checkExact interiorCertified 18 2 [(1,1,0), (0,2,0), (0,1,1), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_958 : checkExact interiorCertified 16 2 [(1,1,0), (1,0,2), (0,2,0)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1369 : checkExact interiorCertified 19 3 [(1,0,2), (0,2,0), (0,0,1)] [(1,1,1), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1074 : checkExact interiorCertified 16 2 [(1,1,2), (0,2,0), (0,0,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_888 : checkExact interiorCertified 23 1 [(0,2,1), (0,1,2), (0,0,0)] [(1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1249 : checkExact interiorCertified 16 4 [(1,0,2), (0,2,1)] [(1,1,0), (1,1,1), (1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_927 : checkExact interiorCertified 14 3 [(1,1,0), (0,2,2)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_564 : checkExact interiorCertified 11 2 [(1,2,1), (1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1319 : checkExact interiorCertified 16 4 [(0,2,1), (0,0,2)] [(1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_425 : checkExact interiorCertified 17 1 [(1,0,2), (0,2,0)] [(1,1,0), (1,1,1), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1285 : checkExact interiorCertified 16 2 [(1,1,0), (1,0,2), (0,2,2), (0,1,1)] [(1,2,1), (2,0,0), (2,0,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_739 : checkExact interiorCertified 20 1 [(1,0,0), (0,2,2), (0,1,0)] [(1,1,1), (1,1,2), (1,2,1), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_485 : checkExact interiorCertified 15 1 [(1,1,2), (0,0,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1372 : checkExact interiorCertified 20 2 [(1,1,1), (1,0,0), (0,2,0), (0,0,1)] [(1,2,2), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_828 : checkExact interiorCertified 19 1 [(1,1,0), (0,2,0), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_708 : checkExact interiorCertified 17 1 [(1,1,0), (0,2,0), (0,1,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1420 : checkExact interiorCertified 20 2 [(1,1,0), (1,0,2), (0,1,2), (0,0,0)] [(1,2,1), (2,0,1), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1108 : checkExact interiorCertified 20 1 [(1,0,1), (0,2,1), (0,1,0), (0,0,2)] [(1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_762 : checkExact interiorCertified 17 1 [(1,1,0), (1,0,1), (0,0,2)] [(1,2,2), (2,0,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_641 : checkExact interiorCertified 18 1 [(1,1,1), (1,0,0), (0,2,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_482 : checkExact interiorCertified 12 1 [(1,2,2), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_360 : checkExact interiorCertified 12 1 [(1,2,0), (1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_882 : checkExact interiorCertified 17 1 [(1,2,1), (0,1,2), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_833 : checkExact interiorCertified 17 1 [(1,2,0), (0,1,2), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_741 : checkExact interiorCertified 16 1 [(1,2,0), (0,2,1), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_650 : checkExact interiorCertified 13 1 [(1,2,0), (1,1,1), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1222 : checkExact interiorCertified 22 1 [(1,1,0), (1,0,1), (0,1,1), (0,0,0)] [(1,2,2), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1139 : checkExact interiorCertified 19 1 [(1,1,2), (1,0,0), (0,2,0), (0,0,1)] [(1,2,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1039 : checkExact interiorCertified 17 1 [(1,1,1), (1,0,2), (0,2,2), (0,1,0)] [(1,2,0), (2,0,0), (2,0,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_332 : checkExact interiorCertified 7 1 [(2,0,2), (1,1,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_913 : checkExact interiorCertified 12 3 [(1,2,2), (1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_418 : checkExact interiorCertified 10 1 [(2,0,1), (0,2,0)] [(2,1,0), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1279 : checkExact interiorCertified 16 4 [(1,1,0), (0,1,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_849 : checkExact interiorCertified 13 2 [(2,0,1), (0,0,0)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_562 : checkExact interiorCertified 9 2 [(2,0,1), (1,0,2)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_430 : checkExact interiorCertified 7 1 [(2,1,0), (0,1,2)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_325 : checkExact interiorCertified 7 1 [(2,1,0), (1,2,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1052 : checkExact interiorCertified 12 3 [(1,2,2), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_73 : checkExact interiorCertified 5 0 [(2,1,1), (1,1,2)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_62 : checkExact interiorCertified 3 0 [(2,2,2), (1,2,0)] [] = true := by decide +kernel

theorem interior_chunk_540 : checkExact interiorCertified 8 2 [(2,0,2), (1,2,0)] [(2,1,0), (2,1,1), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_414 : checkExact interiorCertified 6 1 [(2,1,2), (0,2,0)] [(2,2,1)] = true := by decide +kernel

theorem interior_chunk_311 : checkExact interiorCertified 5 1 [(2,1,0), (1,2,2)] [(2,2,1)] = true := by decide +kernel

theorem interior_chunk_289 : checkExact interiorCertified 17 0 [(1,1,2), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_270 : checkExact interiorCertified 17 0 [(1,1,1), (0,0,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_251 : checkExact interiorCertified 17 0 [(1,1,0), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_233 : checkExact interiorCertified 18 0 [(1,0,2), (0,1,0)] [(1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_215 : checkExact interiorCertified 17 0 [(1,0,2), (0,1,1)] [(1,1,0), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_198 : checkExact interiorCertified 17 0 [(1,0,1), (0,1,2)] [(1,1,0), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_18 : checkExact interiorCertified 18 0 [(0,2,2)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_161 : checkExact interiorCertified 12 0 [(1,2,0), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_143 : checkExact interiorCertified 9 0 [(2,0,0), (0,2,2)] [(2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_125 : checkExact interiorCertified 6 0 [(2,2,1), (1,0,0)] [] = true := by decide +kernel

theorem interior_chunk_107 : checkExact interiorCertified 10 0 [(2,0,0), (1,0,2)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_901 : checkExact interiorCertified 11 4 [(1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_531 : checkExact interiorCertified 6 3 [(1,2,2)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_305 : checkExact interiorCertified 6 2 [(2,0,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1051 : checkExact interiorCertified 12 4 [(0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

end F3ViaB
