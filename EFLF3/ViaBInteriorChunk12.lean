module

public import EFLF3.ViaBInteriorData

public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace F3ViaB

theorem interior_chunk_1384 : checkExact interiorCertified 20 4 [(0,1,0), (0,0,1)] [(1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1056 : checkExact interiorCertified 16 3 [(1,1,1), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1352 : checkExact interiorCertified 20 2 [(1,0,1), (0,2,1), (0,1,0), (0,0,2)] [(1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_988 : checkExact interiorCertified 16 2 [(1,0,2), (0,2,0), (0,1,2)] [(1,1,1), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1358 : checkExact interiorCertified 19 4 [(1,0,2), (0,0,1)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1202 : checkExact interiorCertified 19 2 [(1,1,1), (0,1,2), (0,0,0)] [(1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1077 : checkExact interiorCertified 18 2 [(1,0,1), (0,2,0), (0,0,2)] [(1,1,2), (1,2,2), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_997 : checkExact interiorCertified 15 3 [(1,1,2), (0,1,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_767 : checkExact interiorCertified 14 2 [(0,2,1), (0,0,2)] [(1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_612 : checkExact interiorCertified 14 2 [(1,0,2), (0,2,1)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1217 : checkExact interiorCertified 21 2 [(1,1,0), (0,1,1), (0,0,0)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1068 : checkExact interiorCertified 16 2 [(1,0,1), (0,2,1), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_653 : checkExact interiorCertified 13 2 [(1,0,2), (0,1,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_508 : checkExact interiorCertified 21 1 [(0,2,2), (0,0,1)] [(1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1424 : checkExact interiorCertified 19 2 [(1,1,1), (0,2,1), (0,1,2), (0,0,0)] [(1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1272 : checkExact interiorCertified 16 3 [(1,0,2), (0,2,0), (0,1,2)] [(1,1,1), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1324 : checkExact interiorCertified 18 3 [(1,0,0), (0,2,1), (0,0,2)] [(1,1,2), (1,2,2), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1044 : checkExact interiorCertified 17 2 [(1,1,2), (0,2,1), (0,1,0)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_788 : checkExact interiorCertified 21 1 [(0,2,0), (0,1,1), (0,0,2)] [(1,0,0), (1,0,1), (1,1,0), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1178 : checkExact interiorCertified 19 2 [(1,1,0), (1,0,2), (0,0,0)] [(1,2,1), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_802 : checkExact interiorCertified 15 2 [(1,2,0), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_553 : checkExact interiorCertified 11 2 [(1,2,2), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_872 : checkExact interiorCertified 20 1 [(1,0,2), (0,2,2), (0,0,0)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_718 : checkExact interiorCertified 15 2 [(1,2,0), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_396 : checkExact interiorCertified 16 1 [(1,0,1), (0,2,2)] [(1,1,0), (1,1,2), (1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_936 : checkExact interiorCertified 16 2 [(1,1,1), (1,0,0), (0,2,2)] [(2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_711 : checkExact interiorCertified 20 1 [(1,0,0), (0,2,0), (0,1,1)] [(1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_453 : checkExact interiorCertified 15 1 [(1,1,2), (0,1,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1335 : checkExact interiorCertified 18 2 [(1,1,0), (1,0,1), (0,1,1), (0,0,2)] [(1,2,2), (2,0,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_673 : checkExact interiorCertified 16 1 [(1,1,0), (0,2,0), (0,1,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1390 : checkExact interiorCertified 21 2 [(1,1,1), (1,0,0), (0,1,0), (0,0,1)] [(1,2,2), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_878 : checkExact interiorCertified 20 1 [(1,1,0), (0,2,1), (0,0,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_862 : checkExact interiorCertified 19 1 [(1,1,0), (1,0,2), (0,0,0)] [(1,2,1), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_732 : checkExact interiorCertified 19 1 [(1,1,1), (1,0,0), (0,1,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_621 : checkExact interiorCertified 17 1 [(1,1,1), (1,0,0), (0,2,1)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_452 : checkExact interiorCertified 14 1 [(1,2,0), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_344 : checkExact interiorCertified 12 1 [(1,2,0), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_814 : checkExact interiorCertified 17 1 [(1,2,1), (1,0,0), (0,0,1)] [(2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_724 : checkExact interiorCertified 16 1 [(1,2,0), (1,0,2), (0,1,0)] [(2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_631 : checkExact interiorCertified 15 1 [(1,2,1), (1,1,0), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1208 : checkExact interiorCertified 21 1 [(1,1,0), (1,0,1), (0,1,2), (0,0,0)] [(1,2,2), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1106 : checkExact interiorCertified 18 1 [(1,1,2), (0,2,1), (0,1,0), (0,0,2)] [(1,2,0), (2,0,0), (2,0,1), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_981 : checkExact interiorCertified 15 1 [(1,1,0), (1,0,2), (0,2,1), (0,1,2)] [(2,0,0), (2,0,1), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_431 : checkExact interiorCertified 8 1 [(2,0,2), (0,1,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1356 : checkExact interiorCertified 17 4 [(1,1,1), (0,0,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_389 : checkExact interiorCertified 9 1 [(2,0,0), (0,2,2)] [(2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1171 : checkExact interiorCertified 15 3 [(1,2,1), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_749 : checkExact interiorCertified 11 2 [(2,0,0), (0,0,2)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_542 : checkExact interiorCertified 10 2 [(2,0,0), (1,2,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_384 : checkExact interiorCertified 4 1 [(2,1,2), (0,2,2)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1254 : checkExact interiorCertified 15 4 [(1,1,1), (0,2,0)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_97 : checkExact interiorCertified 11 0 [(2,0,0), (1,1,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_88 : checkExact interiorCertified 11 0 [(1,2,2), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_71 : checkExact interiorCertified 3 0 [(2,2,1), (1,1,2)] [] = true := by decide +kernel

theorem interior_chunk_60 : checkExact interiorCertified 8 0 [(2,0,1), (1,2,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_534 : checkExact interiorCertified 8 2 [(2,0,0), (1,2,2)] [(2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_4 : checkExact interiorCertified 4 0 [(2,1,1)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_306 : checkExact interiorCertified 6 1 [(2,1,2), (2,0,0)] [(2,2,1)] = true := by decide +kernel

theorem interior_chunk_285 : checkExact interiorCertified 13 0 [(2,0,1), (0,0,0)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_266 : checkExact interiorCertified 13 0 [(1,2,2), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_248 : checkExact interiorCertified 14 0 [(1,2,0), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_23 : checkExact interiorCertified 23 0 [(0,1,0)] [(0,2,1), (0,2,2), (1,0,0), (1,0,1), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_211 : checkExact interiorCertified 13 0 [(1,2,1), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_194 : checkExact interiorCertified 13 0 [(1,2,0), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_176 : checkExact interiorCertified 12 0 [(1,2,2), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_158 : checkExact interiorCertified 9 0 [(2,0,1), (0,2,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_14 : checkExact interiorCertified 14 0 [(1,1,0)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_121 : checkExact interiorCertified 13 0 [(1,2,0), (1,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_103 : checkExact interiorCertified 6 0 [(2,1,2), (1,0,2)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_797 : checkExact interiorCertified 11 3 [(0,0,1)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_476 : checkExact interiorCertified 7 2 [(0,0,2)] [(2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_27 : checkExact interiorCertified 3 2 [] [(2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

end F3ViaB
