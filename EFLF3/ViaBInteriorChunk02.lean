module

public import EFLF3.ViaBInteriorData

public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace F3ViaB

theorem interior_chunk_984 : checkExact interiorCertified 18 2 [(1,0,0), (0,2,1), (0,1,2)] [(1,1,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1265 : checkExact interiorCertified 16 4 [(0,2,1), (0,1,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1438 : checkExact interiorCertified 22 2 [(1,0,2), (0,2,2), (0,1,1), (0,0,0)] [(1,1,0), (1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1164 : checkExact interiorCertified 19 2 [(0,2,2), (0,1,0), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1281 : checkExact interiorCertified 18 4 [(1,0,1), (0,1,1)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1136 : checkExact interiorCertified 19 2 [(1,0,2), (0,2,0), (0,0,1)] [(1,1,1), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1038 : checkExact interiorCertified 17 2 [(1,0,2), (0,2,2), (0,1,0)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_853 : checkExact interiorCertified 16 2 [(1,1,2), (0,0,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_688 : checkExact interiorCertified 15 2 [(1,0,2), (0,1,1)] [(1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_573 : checkExact interiorCertified 14 2 [(1,1,2), (1,0,1)] [(1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1143 : checkExact interiorCertified 18 2 [(1,1,1), (0,1,2), (0,0,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_956 : checkExact interiorCertified 16 3 [(1,1,0), (0,2,0)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_805 : checkExact interiorCertified 16 2 [(1,1,1), (0,0,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1360 : checkExact interiorCertified 17 4 [(0,2,2), (0,0,1)] [(1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1336 : checkExact interiorCertified 19 3 [(1,0,0), (0,1,1), (0,0,2)] [(1,2,1), (1,2,2), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_948 : checkExact interiorCertified 16 2 [(1,1,0), (1,0,1), (0,2,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1194 : checkExact interiorCertified 20 2 [(1,1,0), (0,2,1), (0,0,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_972 : checkExact interiorCertified 15 2 [(1,1,0), (1,0,2), (0,1,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_920 : checkExact interiorCertified 15 3 [(1,1,2), (1,0,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1280 : checkExact interiorCertified 17 4 [(1,0,2), (0,1,1)] [(1,1,0), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_954 : checkExact interiorCertified 14 3 [(1,1,2), (0,2,0)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_647 : checkExact interiorCertified 12 2 [(1,2,1), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_456 : checkExact interiorCertified 18 1 [(1,0,1), (0,1,1)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_471 : checkExact interiorCertified 18 1 [(1,0,2), (0,1,0)] [(1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1329 : checkExact interiorCertified 18 2 [(1,1,0), (1,0,1), (0,2,0), (0,0,2)] [(1,2,2), (2,0,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_794 : checkExact interiorCertified 20 1 [(1,0,1), (0,1,0), (0,0,2)] [(1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_521 : checkExact interiorCertified 17 1 [(1,1,2), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1415 : checkExact interiorCertified 21 2 [(1,1,0), (1,0,1), (0,2,1), (0,0,0)] [(1,2,2), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_877 : checkExact interiorCertified 19 1 [(1,1,1), (0,2,1), (0,0,0)] [(1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_770 : checkExact interiorCertified 16 1 [(1,1,1), (0,2,1), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_381 : checkExact interiorCertified 15 1 [(1,1,2), (1,0,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1168 : checkExact interiorCertified 22 1 [(1,0,0), (0,2,2), (0,1,0), (0,0,1)] [(1,1,1), (1,1,2), (1,2,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_777 : checkExact interiorCertified 17 1 [(1,1,1), (0,2,0), (0,0,2)] [(1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_672 : checkExact interiorCertified 15 1 [(1,1,1), (0,2,0), (0,1,2)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_518 : checkExact interiorCertified 14 1 [(1,2,2), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_391 : checkExact interiorCertified 11 1 [(1,2,0), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_992 : checkExact interiorCertified 18 1 [(1,1,1), (1,0,0), (0,2,0), (0,1,2)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_860 : checkExact interiorCertified 17 1 [(1,2,0), (1,0,2), (0,0,0)] [(2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_768 : checkExact interiorCertified 14 1 [(1,2,0), (0,2,1), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_671 : checkExact interiorCertified 14 1 [(1,2,1), (0,2,0), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1408 : checkExact interiorCertified 20 2 [(1,1,0), (1,0,1), (0,2,2), (0,0,0)] [(2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1160 : checkExact interiorCertified 20 1 [(1,1,1), (1,0,2), (0,1,0), (0,0,1)] [(1,2,0), (2,0,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1078 : checkExact interiorCertified 18 1 [(1,1,0), (1,0,1), (0,2,0), (0,0,2)] [(1,2,2), (2,0,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_368 : checkExact interiorCertified 11 1 [(2,0,0), (1,0,1)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_994 : checkExact interiorCertified 12 3 [(1,2,2), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_464 : checkExact interiorCertified 11 1 [(2,0,1), (0,1,0)] [(2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_321 : checkExact interiorCertified 9 1 [(2,0,0), (1,2,1)] [(2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_953 : checkExact interiorCertified 13 3 [(1,2,1), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_583 : checkExact interiorCertified 7 2 [(2,0,2), (0,2,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_478 : checkExact interiorCertified 8 1 [(2,1,1), (0,0,2)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_347 : checkExact interiorCertified 8 1 [(2,1,1), (1,1,0)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1234 : checkExact interiorCertified 15 4 [(1,1,0), (1,0,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_79 : checkExact interiorCertified 11 0 [(1,2,0), (1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_645 : checkExact interiorCertified 10 2 [(2,0,0), (0,1,2)] [(2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_552 : checkExact interiorCertified 10 2 [(2,0,0), (1,1,1)] [(2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_46 : checkExact interiorCertified 1 0 [(2,2,1), (1,2,2)] [] = true := by decide +kernel

theorem interior_chunk_33 : checkExact interiorCertified 4 0 [(2,2,1), (2,1,0)] [] = true := by decide +kernel

theorem interior_chunk_294 : checkExact interiorCertified 22 0 [(0,2,2), (0,0,0)] [(1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_276 : checkExact interiorCertified 23 0 [(0,1,2), (0,0,1)] [(0,2,0), (1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_257 : checkExact interiorCertified 23 0 [(0,1,0), (0,0,2)] [(0,2,1), (1,0,0), (1,0,1), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_239 : checkExact interiorCertified 5 0 [(2,2,1), (0,0,2)] [] = true := by decide +kernel

theorem interior_chunk_220 : checkExact interiorCertified 5 0 [(2,2,2), (0,1,0)] [] = true := by decide +kernel

theorem interior_chunk_202 : checkExact interiorCertified 4 0 [(2,2,2), (0,1,1)] [] = true := by decide +kernel

theorem interior_chunk_185 : checkExact interiorCertified 4 0 [(2,2,1), (0,1,2)] [] = true := by decide +kernel

theorem interior_chunk_167 : checkExact interiorCertified 18 0 [(1,0,0), (0,2,1)] [(1,1,1), (1,1,2), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_149 : checkExact interiorCertified 15 0 [(1,0,2), (0,2,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_130 : checkExact interiorCertified 11 0 [(2,0,2), (1,0,0)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_112 : checkExact interiorCertified 4 0 [(2,2,2), (1,0,1)] [] = true := by decide +kernel

theorem interior_chunk_937 : checkExact interiorCertified 11 4 [(0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_561 : checkExact interiorCertified 9 3 [(1,0,2)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_345 : checkExact interiorCertified 7 2 [(1,1,0)] [(2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1235 : checkExact interiorCertified 15 5 [(1,0,0)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

end F3ViaB
