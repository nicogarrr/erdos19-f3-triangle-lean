module

public import EFLF3.ViaBInteriorData

public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace F3ViaB

theorem interior_chunk_975 : checkExact interiorCertified 17 3 [(1,0,0), (0,1,2)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1214 : checkExact interiorCertified 19 3 [(0,1,1), (0,0,0)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1427 : checkExact interiorCertified 22 2 [(1,0,1), (0,2,1), (0,1,2), (0,0,0)] [(1,1,0), (1,2,0), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1150 : checkExact interiorCertified 18 2 [(0,2,0), (0,1,2), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1274 : checkExact interiorCertified 18 3 [(1,0,1), (0,2,0), (0,1,2)] [(1,1,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1135 : checkExact interiorCertified 19 2 [(1,1,0), (0,2,0), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1035 : checkExact interiorCertified 16 3 [(0,2,2), (0,1,0)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_839 : checkExact interiorCertified 17 2 [(0,1,0), (0,0,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_670 : checkExact interiorCertified 14 2 [(0,2,0), (0,1,2)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_567 : checkExact interiorCertified 14 2 [(1,1,0), (1,0,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1138 : checkExact interiorCertified 19 2 [(1,0,0), (0,2,0), (0,0,1)] [(1,2,1), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_946 : checkExact interiorCertified 15 3 [(1,0,1), (0,2,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_763 : checkExact interiorCertified 16 2 [(1,0,0), (0,0,2)] [(1,2,2), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_529 : checkExact interiorCertified 25 1 [(0,1,1), (0,0,0)] [(0,2,2), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1374 : checkExact interiorCertified 19 3 [(1,1,0), (0,1,2), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_976 : checkExact interiorCertified 17 2 [(1,1,1), (1,0,0), (0,1,2)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_935 : checkExact interiorCertified 15 2 [(1,1,2), (1,0,0), (0,2,2)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1177 : checkExact interiorCertified 18 2 [(1,1,1), (1,0,2), (0,0,0)] [(1,2,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_916 : checkExact interiorCertified 15 3 [(1,1,0), (1,0,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1264 : checkExact interiorCertified 18 4 [(1,0,0), (0,1,2)] [(1,1,1), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_943 : checkExact interiorCertified 14 3 [(1,0,2), (0,2,1)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_579 : checkExact interiorCertified 14 2 [(1,2,1), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_439 : checkExact interiorCertified 16 1 [(1,0,2), (0,1,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_457 : checkExact interiorCertified 19 1 [(1,0,0), (0,1,1)] [(1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1325 : checkExact interiorCertified 18 2 [(1,1,1), (1,0,0), (0,2,1), (0,0,2)] [(1,2,2), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_787 : checkExact interiorCertified 20 1 [(1,0,0), (0,1,1), (0,0,2)] [(1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_505 : checkExact interiorCertified 18 1 [(1,1,0), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1406 : checkExact interiorCertified 19 2 [(1,1,0), (1,0,2), (0,2,2), (0,0,0)] [(1,2,1), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_869 : checkExact interiorCertified 17 1 [(1,1,2), (0,2,2), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_744 : checkExact interiorCertified 19 1 [(1,0,2), (0,2,1), (0,1,0)] [(1,1,1), (1,2,0), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_372 : checkExact interiorCertified 15 1 [(1,1,0), (1,0,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1167 : checkExact interiorCertified 21 1 [(1,0,2), (0,2,2), (0,1,0), (0,0,1)] [(1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_776 : checkExact interiorCertified 16 1 [(1,1,2), (0,2,0), (0,0,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_666 : checkExact interiorCertified 15 1 [(1,1,0), (0,2,1), (0,1,2)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_502 : checkExact interiorCertified 15 1 [(1,2,0), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_390 : checkExact interiorCertified 10 1 [(1,2,1), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0)] = true := by decide +kernel

theorem interior_chunk_989 : checkExact interiorCertified 16 1 [(1,1,0), (1,0,2), (0,2,0), (0,1,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_858 : checkExact interiorCertified 18 1 [(1,2,1), (1,1,0), (0,0,0)] [(2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_764 : checkExact interiorCertified 16 1 [(1,2,1), (1,0,0), (0,0,2)] [(2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_664 : checkExact interiorCertified 13 1 [(1,2,0), (0,2,1), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1366 : checkExact interiorCertified 19 2 [(1,1,1), (1,0,0), (0,2,2), (0,0,1)] [(2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1151 : checkExact interiorCertified 18 1 [(1,1,1), (0,2,0), (0,1,2), (0,0,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1072 : checkExact interiorCertified 18 1 [(1,1,1), (1,0,0), (0,2,1), (0,0,2)] [(1,2,2), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_367 : checkExact interiorCertified 10 1 [(2,0,2), (1,0,1)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_967 : checkExact interiorCertified 13 3 [(1,2,0), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_463 : checkExact interiorCertified 10 1 [(2,0,2), (0,1,0)] [(2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_319 : checkExact interiorCertified 7 1 [(2,0,2), (1,2,1)] [(2,1,0), (2,1,1), (2,2,0)] = true := by decide +kernel

theorem interior_chunk_952 : checkExact interiorCertified 12 3 [(1,2,2), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_577 : checkExact interiorCertified 12 2 [(2,0,1), (1,0,0)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_477 : checkExact interiorCertified 7 1 [(2,1,2), (0,0,2)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_346 : checkExact interiorCertified 7 1 [(2,1,2), (1,1,0)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1233 : checkExact interiorCertified 14 4 [(1,1,2), (1,0,1)] [(1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_78 : checkExact interiorCertified 10 0 [(1,2,1), (1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_644 : checkExact interiorCertified 9 2 [(2,0,1), (0,1,2)] [(2,1,0), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_550 : checkExact interiorCertified 8 2 [(2,0,2), (1,1,1)] [(2,1,0), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_45 : checkExact interiorCertified 7 0 [(2,1,1), (2,0,0)] [(2,2,2)] = true := by decide +kernel

theorem interior_chunk_324 : checkExact interiorCertified 6 1 [(2,1,1), (1,2,0)] [(2,2,2)] = true := by decide +kernel

theorem interior_chunk_293 : checkExact interiorCertified 21 0 [(1,0,1), (0,0,0)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_275 : checkExact interiorCertified 22 0 [(0,2,0), (0,0,1)] [(1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_256 : checkExact interiorCertified 22 0 [(0,1,1), (0,0,2)] [(0,2,0), (1,0,0), (1,0,1), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_238 : checkExact interiorCertified 4 0 [(2,2,2), (0,0,2)] [] = true := by decide +kernel

theorem interior_chunk_22 : checkExact interiorCertified 22 0 [(0,1,1)] [(0,2,0), (0,2,2), (1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_201 : checkExact interiorCertified 20 0 [(0,2,0), (0,1,2)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_184 : checkExact interiorCertified 3 0 [(2,2,2), (0,1,2)] [] = true := by decide +kernel

theorem interior_chunk_166 : checkExact interiorCertified 17 0 [(1,0,1), (0,2,1)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_148 : checkExact interiorCertified 14 0 [(1,1,0), (0,2,2)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_13 : checkExact interiorCertified 13 0 [(1,1,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_111 : checkExact interiorCertified 14 0 [(1,1,0), (1,0,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_922 : checkExact interiorCertified 10 4 [(0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_555 : checkExact interiorCertified 9 3 [(1,1,0)] [(2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_337 : checkExact interiorCertified 6 2 [(1,1,1)] [(2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1232 : checkExact interiorCertified 14 5 [(1,0,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

end F3ViaB
