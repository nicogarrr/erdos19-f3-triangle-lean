module

public import EFLF3.ViaBInteriorData

public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace F3ViaB

theorem interior_chunk_957 : checkExact interiorCertified 16 3 [(1,0,2), (0,2,0)] [(1,1,1), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1173 : checkExact interiorCertified 17 3 [(1,1,2), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1394 : checkExact interiorCertified 21 2 [(1,0,2), (0,2,2), (0,1,0), (0,0,1)] [(1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1105 : checkExact interiorCertified 18 2 [(0,2,1), (0,1,0), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1258 : checkExact interiorCertified 19 4 [(1,0,0), (0,2,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1123 : checkExact interiorCertified 16 3 [(0,2,2), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1018 : checkExact interiorCertified 18 2 [(1,0,1), (0,2,0), (0,1,1)] [(1,1,2), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_817 : checkExact interiorCertified 15 2 [(0,2,2), (0,0,1)] [(1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_657 : checkExact interiorCertified 15 2 [(1,0,1), (0,1,2)] [(1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1407 : checkExact interiorCertified 20 3 [(1,0,1), (0,2,2), (0,0,0)] [(1,1,2), (1,2,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1117 : checkExact interiorCertified 17 3 [(1,0,2), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_925 : checkExact interiorCertified 12 3 [(1,1,2), (0,2,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_729 : checkExact interiorCertified 17 2 [(1,0,0), (0,1,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_510 : checkExact interiorCertified 23 1 [(0,1,2), (0,0,1)] [(0,2,0), (1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1345 : checkExact interiorCertified 19 3 [(1,0,1), (0,1,0), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_962 : checkExact interiorCertified 17 2 [(1,1,2), (1,0,0), (0,2,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_929 : checkExact interiorCertified 13 2 [(1,1,1), (1,0,2), (0,2,2)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1121 : checkExact interiorCertified 18 2 [(1,1,2), (1,0,0), (0,0,1)] [(1,2,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_910 : checkExact interiorCertified 13 3 [(1,1,1), (1,0,2)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1256 : checkExact interiorCertified 17 4 [(1,0,2), (0,2,0)] [(1,1,0), (1,1,1), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_934 : checkExact interiorCertified 15 3 [(1,0,0), (0,2,2)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_571 : checkExact interiorCertified 12 2 [(1,2,2), (1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_395 : checkExact interiorCertified 15 1 [(1,0,2), (0,2,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_440 : checkExact interiorCertified 17 1 [(1,0,1), (0,1,2)] [(1,1,0), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1303 : checkExact interiorCertified 17 2 [(1,1,1), (1,0,2), (0,2,2), (0,1,0)] [(1,2,0), (2,0,0), (2,0,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_746 : checkExact interiorCertified 21 1 [(1,0,0), (0,2,1), (0,1,0)] [(1,1,1), (1,1,2), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_487 : checkExact interiorCertified 17 1 [(1,1,0), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1378 : checkExact interiorCertified 20 2 [(1,1,1), (1,0,0), (0,1,2), (0,0,1)] [(1,2,2), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_835 : checkExact interiorCertified 19 1 [(1,1,0), (0,1,2), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_735 : checkExact interiorCertified 16 1 [(1,1,2), (0,2,2), (0,1,0)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_361 : checkExact interiorCertified 13 1 [(1,1,1), (1,0,2)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1153 : checkExact interiorCertified 20 1 [(1,0,2), (0,2,0), (0,1,2), (0,0,1)] [(1,1,0), (1,1,1), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_766 : checkExact interiorCertified 18 1 [(1,1,1), (1,0,0), (0,0,2)] [(1,2,2), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_656 : checkExact interiorCertified 15 1 [(1,1,0), (1,0,2), (0,1,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_484 : checkExact interiorCertified 14 1 [(1,2,0), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_370 : checkExact interiorCertified 13 1 [(1,2,0), (1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_890 : checkExact interiorCertified 18 1 [(1,2,1), (0,1,1), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_841 : checkExact interiorCertified 18 1 [(1,2,0), (0,1,0), (0,0,1)] [(2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_756 : checkExact interiorCertified 15 1 [(1,2,0), (1,1,1), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_654 : checkExact interiorCertified 13 1 [(1,2,0), (1,0,2), (0,1,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1267 : checkExact interiorCertified 15 2 [(1,1,0), (1,0,2), (0,2,1), (0,1,2)] [(2,0,0), (2,0,1), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1146 : checkExact interiorCertified 18 1 [(1,1,1), (1,0,2), (0,1,2), (0,0,1)] [(1,2,0), (2,0,0), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1050 : checkExact interiorCertified 20 1 [(1,1,1), (1,0,0), (0,2,1), (0,1,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_350 : checkExact interiorCertified 11 1 [(2,0,0), (1,1,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_918 : checkExact interiorCertified 13 3 [(1,2,2), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_433 : checkExact interiorCertified 10 1 [(2,0,0), (0,1,2)] [(2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1297 : checkExact interiorCertified 17 4 [(1,1,1), (0,1,0)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_924 : checkExact interiorCertified 11 3 [(1,2,0), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_569 : checkExact interiorCertified 10 2 [(2,0,2), (1,0,1)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_446 : checkExact interiorCertified 8 1 [(2,1,0), (0,1,1)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_331 : checkExact interiorCertified 6 1 [(2,1,0), (1,1,2)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1172 : checkExact interiorCertified 16 3 [(1,2,0), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_75 : checkExact interiorCertified 7 0 [(2,0,2), (1,1,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_624 : checkExact interiorCertified 10 2 [(2,0,1), (0,2,0)] [(2,1,0), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_545 : checkExact interiorCertified 8 2 [(2,0,1), (1,1,2)] [(2,1,0), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_42 : checkExact interiorCertified 4 0 [(2,2,2), (2,0,0)] [] = true := by decide +kernel

theorem interior_chunk_318 : checkExact interiorCertified 6 1 [(2,1,0), (1,2,1)] [(2,2,2)] = true := by decide +kernel

theorem interior_chunk_290 : checkExact interiorCertified 18 0 [(1,1,1), (0,0,0)] [(1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_272 : checkExact interiorCertified 19 0 [(1,0,2), (0,0,1)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_253 : checkExact interiorCertified 19 0 [(1,0,0), (0,0,2)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_235 : checkExact interiorCertified 20 0 [(1,0,0), (0,1,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_217 : checkExact interiorCertified 19 0 [(1,0,0), (0,1,1)] [(1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_2 : checkExact interiorCertified 2 0 [(2,2,0)] [] = true := by decide +kernel

theorem interior_chunk_181 : checkExact interiorCertified 17 0 [(1,0,2), (0,2,0)] [(1,1,0), (1,1,1), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_163 : checkExact interiorCertified 14 0 [(1,1,1), (0,2,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_145 : checkExact interiorCertified 11 0 [(1,2,0), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_127 : checkExact interiorCertified 8 0 [(2,1,2), (1,0,0)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_109 : checkExact interiorCertified 12 0 [(1,2,0), (1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_907 : checkExact interiorCertified 11 4 [(1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_539 : checkExact interiorCertified 8 3 [(1,2,0)] [(2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_315 : checkExact interiorCertified 4 2 [(1,2,1)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1169 : checkExact interiorCertified 14 4 [(0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

end F3ViaB
