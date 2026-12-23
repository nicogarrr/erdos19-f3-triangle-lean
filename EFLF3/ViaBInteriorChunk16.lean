module

public import EFLF3.ViaBInteriorData

public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace F3ViaB

theorem interior_chunk_1334 : checkExact interiorCertified 18 3 [(1,0,1), (0,1,1), (0,0,2)] [(1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1028 : checkExact interiorCertified 17 3 [(1,0,2), (0,1,0)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1326 : checkExact interiorCertified 18 4 [(0,2,0), (0,0,2)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_970 : checkExact interiorCertified 14 3 [(1,0,2), (0,1,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1317 : checkExact interiorCertified 18 4 [(1,0,1), (0,0,2)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1182 : checkExact interiorCertified 17 3 [(0,2,2), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1066 : checkExact interiorCertified 16 2 [(1,1,1), (0,2,1), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_968 : checkExact interiorCertified 14 3 [(1,1,1), (0,1,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_733 : checkExact interiorCertified 15 2 [(0,2,2), (0,1,0)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_596 : checkExact interiorCertified 14 2 [(1,0,1), (0,2,2)] [(1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1186 : checkExact interiorCertified 18 2 [(1,0,2), (0,2,2), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1036 : checkExact interiorCertified 16 2 [(1,1,2), (0,2,2), (0,1,0)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_630 : checkExact interiorCertified 15 2 [(1,1,0), (0,2,0)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_474 : checkExact interiorCertified 21 1 [(0,2,2), (0,1,0)] [(1,0,0), (1,0,1), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1391 : checkExact interiorCertified 19 3 [(0,2,2), (0,1,0), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1126 : checkExact interiorCertified 18 2 [(1,1,0), (0,2,2), (0,0,1)] [(1,2,1), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1293 : checkExact interiorCertified 19 3 [(1,0,0), (0,2,0), (0,1,1)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1015 : checkExact interiorCertified 16 2 [(1,1,2), (0,2,0), (0,1,1)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1417 : checkExact interiorCertified 20 3 [(1,1,0), (0,1,2), (0,0,0)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1059 : checkExact interiorCertified 16 2 [(1,1,2), (1,0,1), (0,0,2)] [(1,2,0), (2,0,0), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_717 : checkExact interiorCertified 14 2 [(1,2,1), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_524 : checkExact interiorCertified 20 1 [(1,0,2), (0,0,0)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_830 : checkExact interiorCertified 21 1 [(1,0,0), (0,2,0), (0,0,1)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_626 : checkExact interiorCertified 12 2 [(1,2,2), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1380 : checkExact interiorCertified 18 2 [(1,1,1), (0,2,0), (0,1,2), (0,0,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_879 : checkExact interiorCertified 21 1 [(1,0,2), (0,2,1), (0,0,0)] [(1,1,0), (1,1,1), (1,2,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_676 : checkExact interiorCertified 19 1 [(1,0,0), (0,2,0), (0,1,2)] [(1,1,1), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_408 : checkExact interiorCertified 14 1 [(1,1,1), (0,2,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1142 : checkExact interiorCertified 17 2 [(1,2,0), (0,1,2), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_422 : checkExact interiorCertified 14 1 [(1,1,2), (0,2,0)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1227 : checkExact interiorCertified 23 1 [(1,0,1), (0,2,2), (0,1,1), (0,0,0)] [(1,1,0), (1,1,2), (1,2,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_866 : checkExact interiorCertified 20 1 [(1,1,0), (1,0,1), (0,0,0)] [(1,2,2), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_821 : checkExact interiorCertified 18 1 [(1,1,0), (0,2,2), (0,0,1)] [(1,2,1), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_707 : checkExact interiorCertified 16 1 [(1,1,2), (0,2,0), (0,1,1)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_600 : checkExact interiorCertified 15 1 [(1,1,2), (1,0,0), (0,2,2)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_435 : checkExact interiorCertified 12 1 [(1,2,1), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1224 : checkExact interiorCertified 20 1 [(1,1,2), (0,2,2), (0,1,1), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_804 : checkExact interiorCertified 15 1 [(1,2,0), (1,1,2), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_699 : checkExact interiorCertified 14 1 [(1,2,0), (0,2,2), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_610 : checkExact interiorCertified 13 1 [(1,2,0), (1,1,1), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1198 : checkExact interiorCertified 20 1 [(1,1,2), (1,0,1), (0,2,1), (0,0,0)] [(1,2,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1092 : checkExact interiorCertified 17 1 [(1,1,2), (0,2,0), (0,1,1), (0,0,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1042 : checkExact interiorCertified 19 1 [(1,1,1), (1,0,0), (0,2,2), (0,1,0)] [(2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_378 : checkExact interiorCertified 12 1 [(2,0,1), (1,0,0)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1314 : checkExact interiorCertified 15 4 [(1,1,2), (0,0,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_342 : checkExact interiorCertified 10 1 [(2,0,0), (1,1,1)] [(2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1054 : checkExact interiorCertified 14 3 [(1,2,0), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_643 : checkExact interiorCertified 8 2 [(2,0,2), (0,1,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_514 : checkExact interiorCertified 10 1 [(2,1,1), (0,0,0)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_366 : checkExact interiorCertified 9 1 [(2,1,0), (1,0,1)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1246 : checkExact interiorCertified 13 4 [(1,1,2), (0,2,1)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_93 : checkExact interiorCertified 7 0 [(2,1,2), (1,1,0)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_84 : checkExact interiorCertified 7 0 [(2,1,0), (1,1,1)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_680 : checkExact interiorCertified 11 2 [(2,0,0), (0,1,1)] [(2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_584 : checkExact interiorCertified 8 2 [(2,0,1), (0,2,2)] [(2,1,0), (2,1,2), (2,2,0)] = true := by decide +kernel

theorem interior_chunk_51 : checkExact interiorCertified 6 0 [(2,0,2), (1,2,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_385 : checkExact interiorCertified 5 1 [(2,1,1), (0,2,2)] [(2,2,0)] = true := by decide +kernel

theorem interior_chunk_300 : checkExact interiorCertified 4 1 [(2,1,1), (2,0,2)] [(2,2,0)] = true := by decide +kernel

theorem interior_chunk_281 : checkExact interiorCertified 9 0 [(2,1,2), (0,0,0)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_262 : checkExact interiorCertified 9 0 [(2,1,1), (0,0,1)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_244 : checkExact interiorCertified 10 0 [(2,0,1), (0,0,2)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_226 : checkExact interiorCertified 11 0 [(2,0,1), (0,1,0)] [(2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_208 : checkExact interiorCertified 10 0 [(2,0,1), (0,1,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_190 : checkExact interiorCertified 9 0 [(2,0,1), (0,1,2)] [(2,1,0), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_172 : checkExact interiorCertified 8 0 [(2,1,0), (0,2,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_154 : checkExact interiorCertified 5 0 [(2,1,2), (0,2,1)] [(2,2,0)] = true := by decide +kernel

theorem interior_chunk_136 : checkExact interiorCertified 2 0 [(2,2,1), (0,2,2)] [] = true := by decide +kernel

theorem interior_chunk_118 : checkExact interiorCertified 10 0 [(2,0,2), (1,0,1)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_10 : checkExact interiorCertified 10 0 [(1,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_642 : checkExact interiorCertified 8 3 [(0,1,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_413 : checkExact interiorCertified 6 2 [(0,2,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1295 : checkExact interiorCertified 16 5 [(0,1,0)] [(1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

end F3ViaB
