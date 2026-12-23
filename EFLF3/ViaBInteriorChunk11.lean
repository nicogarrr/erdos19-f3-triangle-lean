module

public import EFLF3.ViaBInteriorData

public section

set_option maxHeartbeats 0
set_option maxRecDepth 8192

namespace F3ViaB

theorem interior_chunk_1405 : checkExact interiorCertified 19 3 [(1,0,2), (0,2,2), (0,0,0)] [(1,1,1), (1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1057 : checkExact interiorCertified 17 3 [(1,1,0), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1353 : checkExact interiorCertified 21 2 [(1,0,0), (0,2,1), (0,1,0), (0,0,2)] [(1,1,1), (1,1,2), (1,2,2), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_991 : checkExact interiorCertified 18 2 [(1,0,0), (0,2,0), (0,1,2)] [(1,2,1), (1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1359 : checkExact interiorCertified 20 4 [(1,0,0), (0,0,1)] [(1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1207 : checkExact interiorCertified 21 2 [(1,0,1), (0,1,2), (0,0,0)] [(1,2,0), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1085 : checkExact interiorCertified 18 2 [(1,1,0), (0,1,1), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_998 : checkExact interiorCertified 16 3 [(1,1,0), (0,1,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_774 : checkExact interiorCertified 15 2 [(0,2,0), (0,0,2)] [(1,2,2), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_619 : checkExact interiorCertified 16 2 [(1,0,0), (0,2,1)] [(1,2,2), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1220 : checkExact interiorCertified 21 2 [(1,0,1), (0,1,1), (0,0,0)] [(1,2,0), (1,2,2), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1079 : checkExact interiorCertified 18 2 [(1,0,0), (0,2,0), (0,0,2)] [(1,2,1), (1,2,2), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_684 : checkExact interiorCertified 14 2 [(1,1,2), (0,1,1)] [(1,2,1), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_509 : checkExact interiorCertified 22 1 [(0,2,0), (0,0,1)] [(1,0,0), (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1430 : checkExact interiorCertified 21 3 [(1,0,2), (0,1,1), (0,0,0)] [(1,2,0), (1,2,1), (2,0,1), (2,1,0), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1291 : checkExact interiorCertified 18 3 [(1,0,1), (0,2,0), (0,1,1)] [(1,1,2), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1327 : checkExact interiorCertified 18 3 [(1,1,0), (0,2,0), (0,0,2)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1060 : checkExact interiorCertified 17 2 [(1,1,0), (1,0,1), (0,0,2)] [(1,2,2), (2,0,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_796 : checkExact interiorCertified 22 1 [(0,2,1), (0,1,0), (0,0,2)] [(1,0,0), (1,0,1), (1,1,1), (1,1,2), (1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1181 : checkExact interiorCertified 20 2 [(1,1,0), (1,0,1), (0,0,0)] [(1,2,2), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_850 : checkExact interiorCertified 14 2 [(1,2,2), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_554 : checkExact interiorCertified 12 2 [(1,2,0), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_880 : checkExact interiorCertified 22 1 [(1,0,1), (0,2,1), (0,0,0)] [(1,1,0), (1,1,2), (1,2,0), (1,2,2), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_750 : checkExact interiorCertified 12 2 [(1,2,2), (0,0,2)] [(2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_397 : checkExact interiorCertified 17 1 [(1,0,0), (0,2,2)] [(1,1,1), (1,1,2), (1,2,1), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_945 : checkExact interiorCertified 15 2 [(1,1,0), (1,0,2), (0,2,1)] [(2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_737 : checkExact interiorCertified 18 1 [(1,0,2), (0,2,2), (0,1,0)] [(1,1,1), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_454 : checkExact interiorCertified 16 1 [(1,1,0), (0,1,1)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1337 : checkExact interiorCertified 19 2 [(1,1,2), (1,0,0), (0,1,1), (0,0,2)] [(1,2,1), (2,0,1), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_675 : checkExact interiorCertified 18 1 [(1,0,1), (0,2,0), (0,1,2)] [(1,1,0), (1,2,2), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1403 : checkExact interiorCertified 18 3 [(1,1,1), (0,2,2), (0,0,0)] [(1,2,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1094 : checkExact interiorCertified 19 1 [(1,0,1), (0,2,0), (0,1,1), (0,0,2)] [(1,1,0), (1,1,2), (1,2,2), (2,0,0), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_736 : checkExact interiorCertified 17 1 [(1,1,1), (0,2,2), (0,1,0)] [(1,2,0), (2,0,0), (2,0,1), (2,0,2), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_634 : checkExact interiorCertified 16 1 [(1,1,0), (1,0,2), (0,2,0)] [(1,2,1), (2,0,0), (2,0,1), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_466 : checkExact interiorCertified 13 1 [(1,2,2), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_351 : checkExact interiorCertified 12 1 [(1,2,2), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_864 : checkExact interiorCertified 18 1 [(1,2,0), (1,0,1), (0,0,0)] [(2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_818 : checkExact interiorCertified 15 1 [(1,2,0), (0,2,2), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_727 : checkExact interiorCertified 17 1 [(1,2,0), (1,0,1), (0,1,0)] [(2,0,0), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_633 : checkExact interiorCertified 15 1 [(1,1,1), (1,0,2), (0,2,0)] [(2,0,0), (2,0,1), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1211 : checkExact interiorCertified 20 1 [(1,1,0), (0,2,1), (0,1,2), (0,0,0)] [(1,2,2), (2,0,1), (2,0,2), (2,1,1), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1128 : checkExact interiorCertified 17 1 [(1,1,1), (1,0,2), (0,2,2), (0,0,1)] [(1,2,0), (2,0,0), (2,1,0), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_1010 : checkExact interiorCertified 16 1 [(1,1,0), (1,0,2), (0,2,2), (0,1,1)] [(1,2,1), (2,0,0), (2,0,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_312 : checkExact interiorCertified 6 1 [(2,0,2), (1,2,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_906 : checkExact interiorCertified 13 3 [(1,2,1), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_402 : checkExact interiorCertified 8 1 [(2,0,2), (0,2,1)] [(2,1,0), (2,1,1), (2,2,0)] = true := by decide +kernel

theorem interior_chunk_1260 : checkExact interiorCertified 14 4 [(1,1,1), (0,1,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_798 : checkExact interiorCertified 11 2 [(2,0,2), (0,0,1)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_544 : checkExact interiorCertified 7 2 [(2,0,2), (1,1,2)] [(2,1,0), (2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_400 : checkExact interiorCertified 6 1 [(2,1,1), (0,2,1)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_1255 : checkExact interiorCertified 16 4 [(1,1,0), (0,2,0)] [(1,2,1), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_98 : checkExact interiorCertified 12 0 [(1,2,2), (1,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_89 : checkExact interiorCertified 12 0 [(1,2,0), (1,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_713 : checkExact interiorCertified 10 2 [(2,0,2), (0,1,0)] [(2,1,1), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_603 : checkExact interiorCertified 8 2 [(2,0,2), (0,2,1)] [(2,1,0), (2,1,1), (2,2,0)] = true := by decide +kernel

theorem interior_chunk_536 : checkExact interiorCertified 7 2 [(2,0,2), (1,2,1)] [(2,1,0), (2,1,1), (2,2,0)] = true := by decide +kernel

theorem interior_chunk_40 : checkExact interiorCertified 5 0 [(2,1,2), (2,0,1)] [(2,2,0)] = true := by decide +kernel

theorem interior_chunk_307 : checkExact interiorCertified 7 1 [(2,1,1), (2,0,0)] [(2,2,2)] = true := by decide +kernel

theorem interior_chunk_286 : checkExact interiorCertified 14 0 [(1,2,2), (0,0,0)] [(2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1)] = true := by decide +kernel

theorem interior_chunk_267 : checkExact interiorCertified 14 0 [(1,2,1), (0,0,1)] [(2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_249 : checkExact interiorCertified 15 0 [(1,1,2), (0,0,2)] [(1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_230 : checkExact interiorCertified 15 0 [(1,2,0), (0,1,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,1), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_212 : checkExact interiorCertified 14 0 [(1,2,0), (0,1,1)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_195 : checkExact interiorCertified 14 0 [(1,1,1), (0,1,2)] [(1,2,0), (1,2,2), (2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_177 : checkExact interiorCertified 13 0 [(1,2,1), (0,2,0)] [(2,0,0), (2,0,1), (2,0,2), (2,1,0), (2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_159 : checkExact interiorCertified 10 0 [(2,0,0), (0,2,1)] [(2,1,1), (2,1,2), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_140 : checkExact interiorCertified 6 0 [(2,1,0), (0,2,2)] [(2,2,1)] = true := by decide +kernel

theorem interior_chunk_122 : checkExact interiorCertified 14 0 [(1,1,2), (1,0,1)] [(1,2,0), (2,0,0), (2,0,2), (2,1,0), (2,1,1), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_104 : checkExact interiorCertified 7 0 [(2,1,1), (1,0,2)] [(2,2,0), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_847 : checkExact interiorCertified 12 3 [(0,0,0)] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_494 : checkExact interiorCertified 8 2 [(0,0,1)] [(2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

theorem interior_chunk_298 : checkExact interiorCertified 6 3 [] [(2,1,0), (2,1,1), (2,1,2), (2,2,0), (2,2,1), (2,2,2)] = true := by decide +kernel

end F3ViaB
