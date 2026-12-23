module

public import EFLF3.ViaBInteriorData

public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace F3ViaB

theorem interior_chunk_999 : checkExact interiorCertified 16 3 [(1,0,2), (0,1,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1283 : checkExact interiorCertified 17 4 [(0,2,2), (0,1,1)] [(1,1,0), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_980 : checkExact interiorCertified 15 2 [(1,0,2), (0,2,1), (0,1,2)] [(1,1,1), (1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1195 : checkExact interiorCertified 20 2 [(1,0,2), (0,2,1), (0,0,0)] [(1,1,1), (1,2,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1290 : checkExact interiorCertified 18 3 [(1,0,2), (0,2,0), (0,1,1)] [(1,1,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1148 : checkExact interiorCertified 20 2 [(1,0,0), (0,1,2), (0,0,1)] [(1,2,1), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1047 : checkExact interiorCertified 19 2 [(1,0,1), (0,2,1), (0,1,0)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_867 : checkExact interiorCertified 16 2 [(0,2,2), (0,0,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_698 : checkExact interiorCertified 14 2 [(0,2,2), (0,1,1)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_580 : checkExact interiorCertified 15 2 [(1,1,2), (1,0,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1158 : checkExact interiorCertified 20 2 [(1,1,1), (0,1,0), (0,0,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1007 : checkExact interiorCertified 15 2 [(1,1,2), (0,2,2), (0,1,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_588 : checkExact interiorCertified 11 2 [(1,1,2), (0,2,2)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_442 : checkExact interiorCertified 19 1 [(0,2,1), (0,1,2)] [(1,0,0), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1377 : checkExact interiorCertified 20 3 [(1,0,0), (0,1,2), (0,0,1)] [(1,2,1), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_979 : checkExact interiorCertified 15 2 [(1,1,0), (0,2,1), (0,1,2)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_944 : checkExact interiorCertified 14 2 [(1,1,1), (1,0,2), (0,2,1)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1180 : checkExact interiorCertified 19 2 [(1,1,2), (1,0,1), (0,0,0)] [(1,2,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_921 : checkExact interiorCertified 16 3 [(1,1,1), (1,0,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1282 : checkExact interiorCertified 19 4 [(1,0,0), (0,1,1)] [(1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_955 : checkExact interiorCertified 15 3 [(1,1,1), (0,2,0)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_648 : checkExact interiorCertified 13 2 [(1,2,0), (0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_473 : checkExact interiorCertified 20 1 [(1,0,0), (0,1,0)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_586 : checkExact interiorCertified 10 2 [(1,2,1), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0)] = true := by decide +kernel

theorem interior_chunk_1339 : checkExact interiorCertified 17 2 [(1,1,2), (0,2,0), (0,1,1), (0,0,2)] [(1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_829 : checkExact interiorCertified 20 1 [(1,0,2), (0,2,0), (0,0,1)] [(1,1,0), (1,1,1), (1,2,1), (2,0,0), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_523 : checkExact interiorCertified 19 1 [(1,1,0), (0,0,0)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1422 : checkExact interiorCertified 21 2 [(1,1,0), (1,0,1), (0,1,2), (0,0,0)] [(1,2,2), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_885 : checkExact interiorCertified 20 1 [(1,1,0), (0,1,2), (0,0,0)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_784 : checkExact interiorCertified 17 1 [(1,1,2), (0,1,1), (0,0,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_393 : checkExact interiorCertified 13 1 [(1,1,1), (0,2,2)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1212 : checkExact interiorCertified 21 1 [(1,0,2), (0,2,1), (0,1,2), (0,0,0)] [(1,1,0), (1,1,1), (1,2,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_812 : checkExact interiorCertified 18 1 [(1,1,0), (1,0,2), (0,0,1)] [(1,2,1), (2,0,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_693 : checkExact interiorCertified 16 1 [(1,1,2), (1,0,1), (0,1,1)] [(1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_520 : checkExact interiorCertified 16 1 [(1,2,0), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_406 : checkExact interiorCertified 12 1 [(1,2,0), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1107 : checkExact interiorCertified 19 1 [(1,1,1), (0,2,1), (0,1,0), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_782 : checkExact interiorCertified 15 1 [(1,2,1), (0,1,1), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_687 : checkExact interiorCertified 15 1 [(1,2,1), (1,1,0), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_589 : checkExact interiorCertified 11 1 [(1,2,0), (1,1,2), (0,2,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1163 : checkExact interiorCertified 21 1 [(1,1,1), (1,0,0), (0,1,0), (0,0,1)] [(1,2,2), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1081 : checkExact interiorCertified 19 1 [(1,1,1), (1,0,0), (0,2,0), (0,0,2)] [(1,2,2), (2,0,1), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_499 : checkExact interiorCertified 12 1 [(2,0,0), (0,0,1)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_465 : checkExact interiorCertified 12 1 [(2,0,0), (0,1,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1397 : checkExact interiorCertified 17 4 [(1,1,2), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_900 : checkExact interiorCertified 11 3 [(1,2,0), (1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_327 : checkExact interiorCertified 9 1 [(2,0,1), (1,2,0)] [(2,1,0), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_995 : checkExact interiorCertified 13 3 [(1,2,1), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_625 : checkExact interiorCertified 11 2 [(2,0,0), (0,2,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_495 : checkExact interiorCertified 8 1 [(2,1,2), (0,0,1)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_355 : checkExact interiorCertified 7 1 [(2,1,1), (1,0,2)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1237 : checkExact interiorCertified 16 4 [(1,1,1), (1,0,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_80 : checkExact interiorCertified 3 0 [(2,2,2), (1,1,1)] [] = true := by decide +kernel

theorem interior_chunk_66 : checkExact interiorCertified 7 0 [(2,1,0), (1,2,0)] [(2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_557 : checkExact interiorCertified 10 2 [(2,0,1), (1,1,0)] [(2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_48 : checkExact interiorCertified 3 0 [(2,1,2), (1,2,2)] [(2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_35 : checkExact interiorCertified 3 0 [(2,2,0), (2,0,2)] [] = true := by decide +kernel

theorem interior_chunk_296 : checkExact interiorCertified 24 0 [(0,1,2), (0,0,0)] [(0,2,1), (1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_278 : checkExact interiorCertified 6 0 [(2,2,2), (0,0,0)] [] = true := by decide +kernel

theorem interior_chunk_259 : checkExact interiorCertified 6 0 [(2,2,1), (0,0,1)] [] = true := by decide +kernel

theorem interior_chunk_240 : checkExact interiorCertified 6 0 [(2,2,0), (0,0,2)] [] = true := by decide +kernel

theorem interior_chunk_222 : checkExact interiorCertified 7 0 [(2,2,0), (0,1,0)] [] = true := by decide +kernel

theorem interior_chunk_204 : checkExact interiorCertified 6 0 [(2,2,0), (0,1,1)] [] = true := by decide +kernel

theorem interior_chunk_187 : checkExact interiorCertified 6 0 [(2,1,1), (0,1,2)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_169 : checkExact interiorCertified 5 0 [(2,2,1), (0,2,0)] [] = true := by decide +kernel

theorem interior_chunk_150 : checkExact interiorCertified 16 0 [(1,0,1), (0,2,2)] [(1,1,0), (1,1,2), (1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_132 : checkExact interiorCertified 13 0 [(1,2,2), (1,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_114 : checkExact interiorCertified 6 0 [(2,2,0), (1,0,1)] [] = true := by decide +kernel

theorem interior_chunk_964 : checkExact interiorCertified 11 4 [(0,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_575 : checkExact interiorCertified 11 3 [(1,0,0)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_363 : checkExact interiorCertified 7 2 [(1,0,1)] [(2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1245 : checkExact interiorCertified 13 5 [(0,2,1)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

end F3ViaB
