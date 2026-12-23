module

public import EFLF3.ViaBInteriorData

public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace F3ViaB

theorem interior_chunk_990 : checkExact interiorCertified 18 2 [(1,0,1), (0,2,0), (0,1,2)] [(1,1,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1271 : checkExact interiorCertified 17 4 [(0,2,0), (0,1,2)] [(1,1,0), (1,1,1), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1439 : checkExact interiorCertified 23 2 [(1,0,1), (0,2,2), (0,1,1), (0,0,0)] [(1,1,0), (1,1,2), (1,2,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1189 : checkExact interiorCertified 20 2 [(1,0,1), (0,2,2), (0,0,0)] [(1,1,2), (1,2,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1288 : checkExact interiorCertified 19 3 [(1,0,0), (0,2,2), (0,1,1)] [(1,1,2), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1144 : checkExact interiorCertified 19 2 [(1,1,0), (0,1,2), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1043 : checkExact interiorCertified 17 3 [(0,2,1), (0,1,0)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_855 : checkExact interiorCertified 17 2 [(1,1,1), (0,0,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_695 : checkExact interiorCertified 17 2 [(1,0,0), (0,1,1)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_574 : checkExact interiorCertified 15 2 [(1,1,0), (1,0,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1145 : checkExact interiorCertified 18 2 [(1,0,2), (0,1,2), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_961 : checkExact interiorCertified 17 3 [(1,0,0), (0,2,0)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_809 : checkExact interiorCertified 16 2 [(1,0,2), (0,0,1)] [(1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1402 : checkExact interiorCertified 18 4 [(0,2,2), (0,0,0)] [(1,1,2), (1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1338 : checkExact interiorCertified 17 3 [(0,2,0), (0,1,1), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_950 : checkExact interiorCertified 17 2 [(1,1,1), (1,0,0), (0,2,1)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1268 : checkExact interiorCertified 16 3 [(1,0,1), (0,2,1), (0,1,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1000 : checkExact interiorCertified 16 2 [(1,1,0), (1,0,2), (0,1,1)] [(1,2,1), (2,0,0), (2,0,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1299 : checkExact interiorCertified 19 4 [(1,0,1), (0,1,0)] [(1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1003 : checkExact interiorCertified 17 2 [(1,1,0), (1,0,1), (0,1,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_681 : checkExact interiorCertified 12 2 [(1,2,2), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_488 : checkExact interiorCertified 18 1 [(1,0,1), (0,0,2)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_786 : checkExact interiorCertified 19 1 [(1,0,1), (0,1,1), (0,0,2)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_472 : checkExact interiorCertified 19 1 [(1,0,1), (0,1,0)] [(1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1331 : checkExact interiorCertified 19 2 [(1,1,1), (1,0,0), (0,2,0), (0,0,2)] [(1,2,2), (2,0,1), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_823 : checkExact interiorCertified 20 1 [(1,0,0), (0,2,2), (0,0,1)] [(1,1,1), (1,1,2), (1,2,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_522 : checkExact interiorCertified 18 1 [(1,1,1), (0,0,0)] [(1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1419 : checkExact interiorCertified 19 2 [(1,1,1), (1,0,2), (0,1,2), (0,0,0)] [(1,2,0), (2,0,1), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_884 : checkExact interiorCertified 19 1 [(1,1,1), (0,1,2), (0,0,0)] [(1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_778 : checkExact interiorCertified 18 1 [(1,1,0), (0,2,0), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_382 : checkExact interiorCertified 16 1 [(1,1,1), (1,0,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1201 : checkExact interiorCertified 18 2 [(1,2,0), (0,1,2), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_811 : checkExact interiorCertified 17 1 [(1,1,1), (1,0,2), (0,0,1)] [(1,2,0), (2,0,0), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_690 : checkExact interiorCertified 16 1 [(1,1,0), (1,0,2), (0,1,1)] [(1,2,1), (2,0,0), (2,0,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_519 : checkExact interiorCertified 15 1 [(1,2,1), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_405 : checkExact interiorCertified 11 1 [(1,2,2), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0)] = true := by decide +kernel

theorem interior_chunk_1093 : checkExact interiorCertified 18 1 [(1,1,0), (0,2,0), (0,1,1), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_775 : checkExact interiorCertified 15 1 [(1,2,1), (0,2,0), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_685 : checkExact interiorCertified 14 1 [(1,2,0), (1,1,2), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1413 : checkExact interiorCertified 20 2 [(1,1,0), (1,0,2), (0,2,1), (0,0,0)] [(2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1162 : checkExact interiorCertified 20 1 [(1,1,2), (1,0,0), (0,1,0), (0,0,1)] [(1,2,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1080 : checkExact interiorCertified 18 1 [(1,1,2), (1,0,0), (0,2,0), (0,0,2)] [(1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_498 : checkExact interiorCertified 11 1 [(2,0,2), (0,0,1)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_448 : checkExact interiorCertified 10 1 [(2,0,1), (0,1,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1357 : checkExact interiorCertified 18 4 [(1,1,0), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_899 : checkExact interiorCertified 10 3 [(1,2,1), (1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_326 : checkExact interiorCertified 8 1 [(2,0,2), (1,2,0)] [(2,1,0), (2,1,1), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_965 : checkExact interiorCertified 11 3 [(1,2,2), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_604 : checkExact interiorCertified 9 2 [(2,0,1), (0,2,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_479 : checkExact interiorCertified 9 1 [(2,1,0), (0,0,2)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_354 : checkExact interiorCertified 6 1 [(2,1,2), (1,0,2)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1236 : checkExact interiorCertified 15 4 [(1,1,2), (1,0,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_8 : checkExact interiorCertified 8 0 [(2,0,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_65 : checkExact interiorCertified 6 0 [(2,1,1), (1,2,0)] [(2,2,2)] = true := by decide +kernel

theorem interior_chunk_556 : checkExact interiorCertified 9 2 [(2,0,2), (1,1,0)] [(2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_47 : checkExact interiorCertified 2 0 [(2,2,0), (1,2,2)] [] = true := by decide +kernel

theorem interior_chunk_34 : checkExact interiorCertified 2 0 [(2,2,1), (2,0,2)] [] = true := by decide +kernel

theorem interior_chunk_295 : checkExact interiorCertified 23 0 [(0,2,1), (0,0,0)] [(1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_277 : checkExact interiorCertified 24 0 [(0,1,0), (0,0,1)] [(0,2,2), (1,0,0), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_258 : checkExact interiorCertified 5 0 [(2,2,2), (0,0,1)] [] = true := by decide +kernel

theorem interior_chunk_24 : checkExact interiorCertified 24 0 [(0,0,2)] [(0,1,0), (0,1,1), (0,2,0), (0,2,1), (1,0,0), (1,0,1), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_221 : checkExact interiorCertified 6 0 [(2,2,1), (0,1,0)] [] = true := by decide +kernel

theorem interior_chunk_203 : checkExact interiorCertified 5 0 [(2,2,1), (0,1,1)] [] = true := by decide +kernel

theorem interior_chunk_186 : checkExact interiorCertified 5 0 [(2,2,0), (0,1,2)] [] = true := by decide +kernel

theorem interior_chunk_168 : checkExact interiorCertified 4 0 [(2,2,2), (0,2,0)] [] = true := by decide +kernel

theorem interior_chunk_15 : checkExact interiorCertified 15 0 [(1,0,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_131 : checkExact interiorCertified 12 0 [(2,0,1), (1,0,0)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_113 : checkExact interiorCertified 5 0 [(2,2,1), (1,0,1)] [] = true := by decide +kernel

theorem interior_chunk_951 : checkExact interiorCertified 12 4 [(0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_568 : checkExact interiorCertified 10 3 [(1,0,1)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_353 : checkExact interiorCertified 6 2 [(1,0,2)] [(2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1238 : checkExact interiorCertified 12 5 [(0,2,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

end F3ViaB
