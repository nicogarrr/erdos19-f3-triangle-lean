module

public import EFLF3.ViaBInteriorData

public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace F3ViaB

theorem interior_chunk_959 : checkExact interiorCertified 17 3 [(1,0,1), (0,2,0)] [(1,1,2), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1174 : checkExact interiorCertified 18 3 [(1,1,1), (0,0,0)] [(1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1395 : checkExact interiorCertified 22 2 [(1,0,0), (0,2,2), (0,1,0), (0,0,1)] [(1,1,1), (1,1,2), (1,2,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1130 : checkExact interiorCertified 19 2 [(1,0,0), (0,2,2), (0,0,1)] [(1,1,2), (1,2,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1262 : checkExact interiorCertified 16 4 [(1,0,2), (0,1,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1124 : checkExact interiorCertified 16 2 [(1,1,2), (0,2,2), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1020 : checkExact interiorCertified 19 2 [(1,0,0), (0,2,0), (0,1,1)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_824 : checkExact interiorCertified 16 2 [(0,2,0), (0,0,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_660 : checkExact interiorCertified 16 2 [(1,0,0), (0,1,2)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1412 : checkExact interiorCertified 20 3 [(1,0,2), (0,2,1), (0,0,0)] [(1,1,1), (1,2,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1120 : checkExact interiorCertified 18 3 [(1,0,0), (0,0,1)] [(1,2,1), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_928 : checkExact interiorCertified 13 3 [(1,0,2), (0,2,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_753 : checkExact interiorCertified 14 2 [(1,1,2), (0,0,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_511 : checkExact interiorCertified 24 1 [(0,1,0), (0,0,1)] [(0,2,2), (1,0,0), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1349 : checkExact interiorCertified 18 3 [(0,2,1), (0,1,0), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_963 : checkExact interiorCertified 18 2 [(1,1,1), (1,0,0), (0,2,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_930 : checkExact interiorCertified 14 2 [(1,1,0), (1,0,2), (0,2,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1125 : checkExact interiorCertified 17 2 [(1,1,1), (0,2,2), (0,0,1)] [(1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_911 : checkExact interiorCertified 14 3 [(1,1,0), (1,0,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1257 : checkExact interiorCertified 18 4 [(1,0,1), (0,2,0)] [(1,1,0), (1,1,2), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_940 : checkExact interiorCertified 13 3 [(1,1,2), (0,2,1)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_572 : checkExact interiorCertified 13 2 [(1,2,0), (1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_411 : checkExact interiorCertified 17 1 [(1,0,1), (0,2,1)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_441 : checkExact interiorCertified 18 1 [(1,0,0), (0,1,2)] [(1,1,1), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1310 : checkExact interiorCertified 19 2 [(1,1,2), (1,0,1), (0,2,1), (0,1,0)] [(1,2,0), (2,0,0), (2,0,2), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_773 : checkExact interiorCertified 19 1 [(1,0,0), (0,2,1), (0,0,2)] [(1,1,1), (1,1,2), (1,2,2), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_503 : checkExact interiorCertified 16 1 [(1,1,2), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1387 : checkExact interiorCertified 20 2 [(1,1,1), (1,0,2), (0,1,0), (0,0,1)] [(1,2,0), (2,0,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_842 : checkExact interiorCertified 19 1 [(1,1,2), (0,1,0), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_738 : checkExact interiorCertified 19 1 [(1,0,1), (0,2,2), (0,1,0)] [(1,1,2), (1,2,0), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_362 : checkExact interiorCertified 14 1 [(1,1,0), (1,0,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1154 : checkExact interiorCertified 21 1 [(1,0,0), (0,2,0), (0,1,2), (0,0,1)] [(1,1,1), (1,2,1), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_769 : checkExact interiorCertified 15 1 [(1,1,2), (0,2,1), (0,0,2)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_659 : checkExact interiorCertified 16 1 [(1,1,0), (1,0,1), (0,1,2)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_500 : checkExact interiorCertified 13 1 [(1,2,2), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_379 : checkExact interiorCertified 13 1 [(1,2,2), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_891 : checkExact interiorCertified 19 1 [(1,2,0), (0,1,1), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_854 : checkExact interiorCertified 16 1 [(1,2,0), (1,1,2), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_758 : checkExact interiorCertified 16 1 [(1,2,1), (1,1,0), (0,0,2)] [(2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_658 : checkExact interiorCertified 15 1 [(1,2,0), (1,0,1), (0,1,2)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1287 : checkExact interiorCertified 17 2 [(1,1,0), (1,0,1), (0,2,2), (0,1,1)] [(2,0,0), (2,0,2), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1147 : checkExact interiorCertified 19 1 [(1,1,0), (1,0,2), (0,1,2), (0,0,1)] [(1,2,1), (2,0,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1069 : checkExact interiorCertified 16 1 [(1,1,2), (1,0,1), (0,2,1), (0,0,2)] [(1,2,0), (2,0,0), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_357 : checkExact interiorCertified 9 1 [(2,0,1), (1,0,2)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_919 : checkExact interiorCertified 14 3 [(1,2,1), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_447 : checkExact interiorCertified 9 1 [(2,0,2), (0,1,1)] [(2,1,0), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_313 : checkExact interiorCertified 7 1 [(2,0,1), (1,2,2)] [(2,1,0), (2,1,2), (2,2,0)] = true := by decide +kernel

theorem interior_chunk_938 : checkExact interiorCertified 11 3 [(1,2,2), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0)] = true := by decide +kernel

theorem interior_chunk_570 : checkExact interiorCertified 11 2 [(2,0,0), (1,0,1)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_461 : checkExact interiorCertified 8 1 [(2,1,2), (0,1,0)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_338 : checkExact interiorCertified 6 1 [(2,1,2), (1,1,1)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1230 : checkExact interiorCertified 13 4 [(1,1,1), (1,0,2)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_76 : checkExact interiorCertified 8 0 [(2,0,1), (1,1,2)] [(2,1,0), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_63 : checkExact interiorCertified 4 0 [(2,2,1), (1,2,0)] [] = true := by decide +kernel

theorem interior_chunk_546 : checkExact interiorCertified 9 2 [(2,0,0), (1,1,2)] [(2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_43 : checkExact interiorCertified 5 0 [(2,2,1), (2,0,0)] [] = true := by decide +kernel

theorem interior_chunk_32 : checkExact interiorCertified 3 0 [(2,2,2), (2,1,0)] [] = true := by decide +kernel

theorem interior_chunk_291 : checkExact interiorCertified 19 0 [(1,1,0), (0,0,0)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_273 : checkExact interiorCertified 20 0 [(1,0,0), (0,0,1)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_254 : checkExact interiorCertified 20 0 [(0,2,1), (0,0,2)] [(1,0,0), (1,0,1), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_236 : checkExact interiorCertified 21 0 [(0,2,2), (0,1,0)] [(1,0,0), (1,0,1), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_218 : checkExact interiorCertified 20 0 [(0,2,2), (0,1,1)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_20 : checkExact interiorCertified 20 0 [(0,2,0)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_182 : checkExact interiorCertified 18 0 [(1,0,1), (0,2,0)] [(1,1,0), (1,1,2), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_164 : checkExact interiorCertified 15 0 [(1,1,0), (0,2,1)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_146 : checkExact interiorCertified 12 0 [(1,1,2), (0,2,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_128 : checkExact interiorCertified 9 0 [(2,1,1), (1,0,0)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_11 : checkExact interiorCertified 11 0 [(1,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_912 : checkExact interiorCertified 12 4 [(1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_543 : checkExact interiorCertified 7 3 [(1,1,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_322 : checkExact interiorCertified 5 2 [(1,2,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1228 : checkExact interiorCertified 15 6 [] [(1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

end F3ViaB
