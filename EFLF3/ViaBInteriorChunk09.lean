module

public import EFLF3.ViaBInteriorData

public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace F3ViaB

theorem interior_chunk_1416 : checkExact interiorCertified 20 4 [(0,1,2), (0,0,0)] [(1,1,1), (1,2,0), (1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1114 : checkExact interiorCertified 16 3 [(1,1,2), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1367 : checkExact interiorCertified 19 4 [(0,2,0), (0,0,1)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1041 : checkExact interiorCertified 19 2 [(1,0,0), (0,2,2), (0,1,0)] [(1,1,2), (1,2,1), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1218 : checkExact interiorCertified 21 2 [(1,0,2), (0,1,1), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1099 : checkExact interiorCertified 19 2 [(1,1,1), (0,1,0), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1006 : checkExact interiorCertified 15 3 [(0,2,2), (0,1,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_789 : checkExact interiorCertified 16 2 [(0,1,0), (0,0,2)] [(1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_629 : checkExact interiorCertified 15 2 [(1,1,1), (0,2,0)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1286 : checkExact interiorCertified 17 3 [(1,0,1), (0,2,2), (0,1,1)] [(1,1,2), (1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1086 : checkExact interiorCertified 17 2 [(1,0,1), (0,1,1), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_857 : checkExact interiorCertified 18 2 [(1,1,0), (0,0,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_691 : checkExact interiorCertified 15 2 [(1,0,1), (0,1,1)] [(1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_527 : checkExact interiorCertified 23 1 [(0,2,1), (0,0,0)] [(1,0,1), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1436 : checkExact interiorCertified 20 2 [(1,1,2), (0,2,2), (0,1,1), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1333 : checkExact interiorCertified 18 3 [(1,1,0), (0,1,1), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1368 : checkExact interiorCertified 19 3 [(1,1,0), (0,2,0), (0,0,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1065 : checkExact interiorCertified 15 2 [(1,1,2), (0,2,1), (0,0,2)] [(1,2,0), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_846 : checkExact interiorCertified 23 1 [(0,2,2), (0,1,0), (0,0,1)] [(1,0,0), (1,0,2), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1244 : checkExact interiorCertified 17 4 [(1,0,0), (0,2,2)] [(1,1,1), (1,1,2), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_926 : checkExact interiorCertified 13 3 [(1,1,1), (0,2,2)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_560 : checkExact interiorCertified 13 2 [(1,2,1), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_895 : checkExact interiorCertified 23 1 [(1,0,1), (0,1,1), (0,0,0)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_780 : checkExact interiorCertified 20 1 [(1,0,0), (0,2,0), (0,0,2)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_412 : checkExact interiorCertified 18 1 [(1,0,0), (0,2,1)] [(1,1,1), (1,1,2), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1276 : checkExact interiorCertified 18 2 [(1,1,1), (1,0,0), (0,2,0), (0,1,2)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_470 : checkExact interiorCertified 17 1 [(1,1,1), (0,1,0)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1348 : checkExact interiorCertified 20 2 [(1,1,1), (1,0,0), (0,1,0), (0,0,2)] [(1,2,2), (2,0,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_819 : checkExact interiorCertified 16 1 [(1,1,2), (0,2,2), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_704 : checkExact interiorCertified 19 1 [(1,0,0), (0,2,2), (0,1,1)] [(1,1,2), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1411 : checkExact interiorCertified 20 3 [(1,1,0), (0,2,1), (0,0,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1097 : checkExact interiorCertified 17 2 [(1,2,0), (0,1,0), (0,0,2)] [(2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_761 : checkExact interiorCertified 16 1 [(1,1,2), (1,0,1), (0,0,2)] [(1,2,0), (2,0,0), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_640 : checkExact interiorCertified 17 1 [(1,1,2), (1,0,0), (0,2,0)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_468 : checkExact interiorCertified 15 1 [(1,2,0), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_359 : checkExact interiorCertified 11 1 [(1,2,1), (1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_875 : checkExact interiorCertified 17 1 [(1,2,0), (0,2,1), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_832 : checkExact interiorCertified 16 1 [(1,2,1), (0,1,2), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_734 : checkExact interiorCertified 15 1 [(1,2,0), (0,2,2), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_639 : checkExact interiorCertified 16 1 [(1,2,1), (1,0,0), (0,2,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1221 : checkExact interiorCertified 21 1 [(1,1,2), (1,0,1), (0,1,1), (0,0,0)] [(1,2,0), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1137 : checkExact interiorCertified 19 1 [(1,1,0), (1,0,2), (0,2,0), (0,0,1)] [(1,2,1), (2,0,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1021 : checkExact interiorCertified 19 1 [(1,1,2), (1,0,0), (0,2,0), (0,1,1)] [(1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_328 : checkExact interiorCertified 10 1 [(2,0,0), (1,2,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_909 : checkExact interiorCertified 12 3 [(1,2,0), (1,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_417 : checkExact interiorCertified 9 1 [(2,0,2), (0,2,0)] [(2,1,0), (2,1,1), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1278 : checkExact interiorCertified 15 4 [(1,1,2), (0,1,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_848 : checkExact interiorCertified 12 2 [(2,0,2), (0,0,0)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_558 : checkExact interiorCertified 11 2 [(2,0,0), (1,1,0)] [(2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_429 : checkExact interiorCertified 6 1 [(2,1,1), (0,1,2)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_317 : checkExact interiorCertified 5 1 [(2,1,1), (1,2,1)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1025 : checkExact interiorCertified 15 3 [(1,2,0), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_72 : checkExact interiorCertified 4 0 [(2,2,0), (1,1,2)] [] = true := by decide +kernel

theorem interior_chunk_61 : checkExact interiorCertified 9 0 [(2,0,0), (1,2,1)] [(2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_54 : checkExact interiorCertified 2 0 [(2,2,2), (1,2,1)] [] = true := by decide +kernel

theorem interior_chunk_41 : checkExact interiorCertified 6 0 [(2,1,0), (2,0,1)] [(2,2,2)] = true := by decide +kernel

theorem interior_chunk_310 : checkExact interiorCertified 4 1 [(2,1,1), (1,2,2)] [(2,2,0)] = true := by decide +kernel

theorem interior_chunk_288 : checkExact interiorCertified 16 0 [(1,2,0), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_269 : checkExact interiorCertified 16 0 [(1,1,2), (0,0,1)] [(1,2,0), (1,2,1), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_250 : checkExact interiorCertified 16 0 [(1,1,1), (0,0,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_232 : checkExact interiorCertified 17 0 [(1,1,1), (0,1,0)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_214 : checkExact interiorCertified 16 0 [(1,1,0), (0,1,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_197 : checkExact interiorCertified 16 0 [(1,0,2), (0,1,2)] [(1,1,0), (1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_179 : checkExact interiorCertified 15 0 [(1,1,1), (0,2,0)] [(1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_160 : checkExact interiorCertified 11 0 [(1,2,2), (0,2,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0)] = true := by decide +kernel

theorem interior_chunk_142 : checkExact interiorCertified 8 0 [(2,0,1), (0,2,2)] [(2,1,0), (2,1,2), (2,2,0)] = true := by decide +kernel

theorem interior_chunk_124 : checkExact interiorCertified 5 0 [(2,2,2), (1,0,0)] [] = true := by decide +kernel

theorem interior_chunk_106 : checkExact interiorCertified 9 0 [(2,0,1), (1,0,2)] [(2,1,0), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_898 : checkExact interiorCertified 10 4 [(1,1,2)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_530 : checkExact interiorCertified 9 4 [] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_302 : checkExact interiorCertified 5 2 [(2,0,1)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1022 : checkExact interiorCertified 13 4 [(0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

end F3ViaB
