module

public import EFLF3.ViaBInteriorData

public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace F3ViaB

theorem interior_chunk_1347 : checkExact interiorCertified 20 3 [(1,0,0), (0,1,0), (0,0,2)] [(1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1030 : checkExact interiorCertified 18 3 [(1,0,1), (0,1,0)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1330 : checkExact interiorCertified 19 3 [(1,0,0), (0,2,0), (0,0,2)] [(1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_977 : checkExact interiorCertified 14 3 [(0,2,1), (0,1,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1318 : checkExact interiorCertified 19 4 [(1,0,0), (0,0,2)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1183 : checkExact interiorCertified 17 2 [(1,1,2), (0,2,2), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1071 : checkExact interiorCertified 18 2 [(1,0,0), (0,2,1), (0,0,2)] [(1,1,2), (1,2,2), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_969 : checkExact interiorCertified 15 3 [(1,1,0), (0,1,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_740 : checkExact interiorCertified 16 2 [(0,2,1), (0,1,0)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_599 : checkExact interiorCertified 15 2 [(1,0,0), (0,2,2)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1197 : checkExact interiorCertified 20 2 [(1,0,1), (0,2,1), (0,0,0)] [(1,2,0), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1045 : checkExact interiorCertified 18 2 [(1,1,1), (0,2,1), (0,1,0)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_638 : checkExact interiorCertified 16 2 [(1,0,0), (0,2,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_475 : checkExact interiorCertified 22 1 [(0,2,1), (0,1,0)] [(1,0,0), (1,0,1), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1392 : checkExact interiorCertified 19 2 [(1,1,2), (0,2,2), (0,1,0), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1133 : checkExact interiorCertified 17 2 [(1,1,2), (0,2,0), (0,0,1)] [(1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1302 : checkExact interiorCertified 17 3 [(1,0,2), (0,2,2), (0,1,0)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1029 : checkExact interiorCertified 17 2 [(1,1,1), (1,0,2), (0,1,0)] [(1,2,0), (2,0,0), (2,0,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1418 : checkExact interiorCertified 19 3 [(1,0,2), (0,1,2), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1062 : checkExact interiorCertified 17 2 [(1,1,2), (1,0,0), (0,0,2)] [(1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_751 : checkExact interiorCertified 13 2 [(1,2,1), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_525 : checkExact interiorCertified 21 1 [(1,0,1), (0,0,0)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_836 : checkExact interiorCertified 20 1 [(1,0,2), (0,1,2), (0,0,1)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_627 : checkExact interiorCertified 13 2 [(1,2,1), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1393 : checkExact interiorCertified 20 2 [(1,1,1), (0,2,2), (0,1,0), (0,0,1)] [(1,2,0), (2,0,0), (2,0,2), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_887 : checkExact interiorCertified 22 1 [(1,0,1), (0,1,2), (0,0,0)] [(1,1,0), (1,2,0), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_702 : checkExact interiorCertified 17 1 [(1,0,2), (0,2,2), (0,1,1)] [(1,1,0), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_424 : checkExact interiorCertified 16 1 [(1,1,0), (0,2,0)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1273 : checkExact interiorCertified 16 2 [(1,1,0), (1,0,2), (0,2,0), (0,1,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_423 : checkExact interiorCertified 15 1 [(1,1,1), (0,2,0)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1321 : checkExact interiorCertified 17 3 [(1,1,0), (0,2,1), (0,0,2)] [(1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_870 : checkExact interiorCertified 18 1 [(1,1,1), (0,2,2), (0,0,0)] [(1,2,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_826 : checkExact interiorCertified 17 1 [(1,1,2), (0,2,0), (0,0,1)] [(1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_725 : checkExact interiorCertified 17 1 [(1,1,1), (1,0,2), (0,1,0)] [(1,2,0), (2,0,0), (2,0,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_613 : checkExact interiorCertified 14 1 [(1,1,1), (1,0,2), (0,2,1)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_436 : checkExact interiorCertified 13 1 [(1,2,0), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_335 : checkExact interiorCertified 10 1 [(1,2,1), (1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_806 : checkExact interiorCertified 16 1 [(1,2,0), (1,1,1), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_706 : checkExact interiorCertified 15 1 [(1,2,1), (0,2,0), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_614 : checkExact interiorCertified 15 1 [(1,1,0), (1,0,2), (0,2,1)] [(2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1199 : checkExact interiorCertified 21 1 [(1,1,0), (1,0,1), (0,2,1), (0,0,0)] [(1,2,2), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1101 : checkExact interiorCertified 19 1 [(1,1,2), (1,0,1), (0,1,0), (0,0,2)] [(1,2,0), (2,0,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1131 : checkExact interiorCertified 19 1 [(1,1,1), (1,0,0), (0,2,2), (0,0,1)] [(2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_387 : checkExact interiorCertified 7 1 [(2,0,2), (0,2,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1315 : checkExact interiorCertified 16 4 [(1,1,1), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_348 : checkExact interiorCertified 9 1 [(2,0,2), (1,1,0)] [(2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1111 : checkExact interiorCertified 13 3 [(1,2,2), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_679 : checkExact interiorCertified 10 2 [(2,0,1), (0,1,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_515 : checkExact interiorCertified 11 1 [(2,1,0), (0,0,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_374 : checkExact interiorCertified 8 1 [(2,1,2), (1,0,0)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1247 : checkExact interiorCertified 14 4 [(1,1,1), (0,2,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_94 : checkExact interiorCertified 8 0 [(2,1,1), (1,1,0)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_85 : checkExact interiorCertified 8 0 [(2,0,2), (1,1,1)] [(2,1,0), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_69 : checkExact interiorCertified 10 0 [(2,0,0), (1,2,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_585 : checkExact interiorCertified 9 2 [(2,0,0), (0,2,2)] [(2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_52 : checkExact interiorCertified 7 0 [(2,0,1), (1,2,2)] [(2,1,0), (2,1,2), (2,2,0)] = true := by decide +kernel

theorem interior_chunk_386 : checkExact interiorCertified 6 1 [(2,1,0), (0,2,2)] [(2,2,1)] = true := by decide +kernel

theorem interior_chunk_301 : checkExact interiorCertified 5 1 [(2,1,0), (2,0,2)] [(2,2,1)] = true := by decide +kernel

theorem interior_chunk_282 : checkExact interiorCertified 10 0 [(2,1,1), (0,0,0)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_263 : checkExact interiorCertified 10 0 [(2,1,0), (0,0,1)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_245 : checkExact interiorCertified 11 0 [(2,0,0), (0,0,2)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_227 : checkExact interiorCertified 12 0 [(2,0,0), (0,1,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_209 : checkExact interiorCertified 11 0 [(2,0,0), (0,1,1)] [(2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_191 : checkExact interiorCertified 10 0 [(2,0,0), (0,1,2)] [(2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_173 : checkExact interiorCertified 9 0 [(2,0,2), (0,2,0)] [(2,1,0), (2,1,1), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_155 : checkExact interiorCertified 6 0 [(2,1,1), (0,2,1)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_137 : checkExact interiorCertified 3 0 [(2,2,0), (0,2,2)] [] = true := by decide +kernel

theorem interior_chunk_119 : checkExact interiorCertified 11 0 [(2,0,0), (1,0,1)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_100 : checkExact interiorCertified 3 0 [(2,2,2), (1,0,2)] [] = true := by decide +kernel

theorem interior_chunk_677 : checkExact interiorCertified 9 3 [(0,1,1)] [(2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_428 : checkExact interiorCertified 6 2 [(0,1,2)] [(2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1313 : checkExact interiorCertified 15 5 [(0,0,2)] [(1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

end F3ViaB
