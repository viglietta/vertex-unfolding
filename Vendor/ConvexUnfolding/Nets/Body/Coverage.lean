module

public import ConvexUnfolding.Nets.Body.Defs
public import ConvexUnfolding.Nets.Exterior.ExteriorMesh

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Every vertex label `v < 901 + N` occurs in some face of `fullLabels N`

Module `ConvexUnfolding.Nets.Body.Coverage`.

* `cover_ok` (kernel check, `decide +kernel`, two-level chunk lookups only): for every fixed
  label `w < 901` the witness face `F0 (coverWit[w])` of the fixed face list
  `extFaces0 = referenceArray.toList.drop 1` carries `w`.
* `labels_cover`: the source rows `SourceRows.labels prev next n` carry `next + i`, `i < n`.
* `fullLabels_cover`: every `v < 901 + n` is a corner of some triple of `fullLabels n`.

The witness list was produced by `#eval` (a search); only the kernel check is relied on.
Nothing geometric is proved here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
  (zipAll zipAll_spec lk CF F0 lkF extFaces0 lengths_ok)

/-- For each fixed label `w < 901`, the index of a face of `extFaces0` carrying `w`. -/
def coverWit : List Nat := [
  0, 140, 281, 0, 1, 141, 142, 282, 282, 137, 1, 2, 9, 11, 3, 0, 4, 14, 15, 8, 23, 24, 25, 26, 37, 77, 24, 28,
  29, 79, 47, 49, 48, 12, 17, 52, 5, 6, 60, 57, 63, 62, 65, 56, 66, 19, 13, 68, 81, 74, 82, 30, 22, 84, 42,
  39, 43, 32, 21, 45, 94, 92, 95, 86, 76, 97, 34, 27, 106, 108, 103, 109, 105, 112, 111, 80, 88, 115, 137,
  141, 145, 146, 153, 155, 147, 144, 148, 158, 159, 152, 167, 168, 169, 170, 181, 221, 168, 172, 173, 223,
  191, 193, 192, 156, 161, 196, 149, 150, 204, 201, 207, 206, 209, 200, 210, 163, 157, 212, 225, 218, 226,
  174, 166, 228, 186, 183, 187, 176, 165, 189, 238, 236, 239, 230, 220, 241, 178, 171, 250, 252, 247, 253,
  249, 256, 255, 224, 232, 259, 283, 288, 289, 296, 298, 290, 287, 291, 301, 302, 295, 310, 311, 312, 313,
  324, 364, 311, 315, 316, 366, 334, 336, 335, 299, 304, 339, 292, 293, 347, 344, 350, 349, 352, 343, 353,
  306, 300, 355, 368, 361, 369, 317, 309, 371, 329, 326, 330, 319, 308, 332, 381, 379, 382, 373, 363, 384,
  321, 314, 393, 395, 390, 396, 392, 399, 398, 367, 375, 402, 425, 426, 433, 435, 427, 424, 428, 438, 439,
  432, 447, 448, 449, 450, 461, 501, 448, 452, 453, 503, 471, 473, 472, 436, 441, 476, 429, 430, 484, 481,
  487, 486, 489, 480, 490, 443, 437, 492, 505, 498, 506, 454, 446, 508, 466, 463, 467, 456, 445, 469, 518,
  516, 519, 510, 500, 521, 458, 451, 530, 532, 527, 533, 529, 536, 535, 504, 512, 539, 561, 561, 561, 699,
  563, 564, 571, 573, 565, 562, 566, 576, 577, 570, 585, 586, 587, 588, 599, 639, 586, 590, 591, 641, 609,
  611, 610, 574, 579, 614, 567, 568, 622, 619, 625, 624, 627, 618, 628, 581, 575, 630, 643, 636, 644, 592,
  584, 646, 604, 601, 605, 594, 583, 607, 656, 654, 657, 648, 638, 659, 596, 589, 668, 670, 665, 671, 667,
  674, 673, 642, 650, 677, 701, 702, 709, 711, 703, 700, 704, 714, 715, 708, 723, 724, 725, 726, 737, 777,
  724, 728, 729, 779, 747, 749, 748, 712, 717, 752, 705, 706, 760, 757, 763, 762, 765, 756, 766, 719, 713,
  768, 781, 774, 782, 730, 722, 784, 742, 739, 743, 732, 721, 745, 794, 792, 795, 786, 776, 797, 734, 727,
  806, 808, 803, 809, 805, 812, 811, 780, 788, 815, 838, 839, 846, 848, 840, 837, 841, 851, 852, 845, 860,
  861, 862, 863, 874, 914, 861, 865, 866, 916, 884, 886, 885, 849, 854, 889, 842, 843, 897, 894, 900, 899,
  902, 893, 903, 856, 850, 905, 918, 911, 919, 867, 859, 921, 879, 876, 880, 869, 858, 882, 931, 929, 932,
  923, 913, 934, 871, 864, 943, 945, 940, 946, 942, 949, 948, 917, 925, 952, 975, 976, 983, 985, 977, 974,
  978, 988, 989, 982, 997, 998, 999, 1000, 1011, 1051, 998, 1002, 1003, 1053, 1021, 1023, 1022, 986, 991,
  1026, 979, 980, 1034, 1031, 1037, 1036, 1039, 1030, 1040, 993, 987, 1042, 1055, 1048, 1056, 1004, 996, 1058,
  1016, 1013, 1017, 1006, 995, 1019, 1068, 1066, 1069, 1060, 1050, 1071, 1008, 1001, 1080, 1082, 1077, 1083,
  1079, 1086, 1085, 1054, 1062, 1089, 1112, 1113, 1120, 1122, 1114, 1111, 1115, 1125, 1126, 1119, 1134, 1135,
  1136, 1137, 1148, 1188, 1135, 1139, 1140, 1190, 1158, 1160, 1159, 1123, 1128, 1163, 1116, 1117, 1171, 1168,
  1174, 1173, 1176, 1167, 1177, 1130, 1124, 1179, 1192, 1185, 1193, 1141, 1133, 1195, 1153, 1150, 1154, 1143,
  1132, 1156, 1205, 1203, 1206, 1197, 1187, 1208, 1145, 1138, 1217, 1219, 1214, 1220, 1216, 1223, 1222, 1191,
  1199, 1226, 1249, 1250, 1257, 1259, 1251, 1248, 1252, 1262, 1263, 1256, 1271, 1272, 1273, 1274, 1285, 1325,
  1272, 1276, 1277, 1327, 1295, 1297, 1296, 1260, 1265, 1300, 1253, 1254, 1308, 1305, 1311, 1310, 1313, 1304,
  1314, 1267, 1261, 1316, 1329, 1322, 1330, 1278, 1270, 1332, 1290, 1287, 1291, 1280, 1269, 1293, 1342, 1340,
  1343, 1334, 1324, 1345, 1282, 1275, 1354, 1356, 1351, 1357, 1353, 1360, 1359, 1328, 1336, 1363, 1386, 1387,
  1394, 1396, 1388, 1385, 1389, 1399, 1400, 1393, 1408, 1409, 1410, 1411, 1422, 1462, 1409, 1413, 1414, 1464,
  1432, 1434, 1433, 1397, 1402, 1437, 1390, 1391, 1445, 1442, 1448, 1447, 1450, 1441, 1451, 1404, 1398, 1453,
  1466, 1459, 1467, 1415, 1407, 1469, 1427, 1424, 1428, 1417, 1406, 1430, 1479, 1477, 1480, 1471, 1461, 1482,
  1419, 1412, 1491, 1493, 1488, 1494, 1490, 1497, 1496, 1465, 1473, 1500, 1524, 1525, 1532, 1534, 1526, 1523,
  1527, 1537, 1538, 1531, 1546, 1547, 1548, 1549, 1560, 1600, 1547, 1551, 1552, 1602, 1570, 1572, 1571, 1535,
  1540, 1575, 1528, 1529, 1583, 1580, 1586, 1585, 1588, 1579, 1589, 1542, 1536, 1591, 1604, 1597, 1605, 1553,
  1545, 1607, 1565, 1562, 1566, 1555, 1544, 1568, 1617, 1615, 1618, 1609, 1599, 1620, 1557, 1550, 1629, 1631,
  1626, 1632, 1628, 1635, 1634, 1603, 1611, 1638, 1661, 1662, 1669, 1671, 1663, 1660, 1664, 1674, 1675, 1668,
  1683, 1684, 1685, 1686, 1697, 1737, 1684, 1688, 1689, 1739, 1707, 1709, 1708, 1672, 1677, 1712, 1665, 1666,
  1720, 1717, 1723, 1722, 1725, 1716, 1726, 1679, 1673, 1728, 1741, 1734, 1742, 1690, 1682, 1744, 1702, 1699,
  1703, 1692, 1681, 1705, 1754, 1752, 1755, 1746, 1736, 1757, 1694, 1687, 1766, 1768, 1763, 1769, 1765, 1772,
  1771, 1740, 1748, 1775
]

/-- `w` is a corner of the triple `t`. -/
def hitB (w : Nat) (t : Nat × Nat × Nat) : Bool := t.1==w || t.2.1==w || t.2.2==w

/-- Witness check at position `w`. -/
def coverOK (w q : Nat) (_ : Unit) : Bool := decide (q<1797) && hitB w (lk 64 CF (0,0,0) q)

theorem cover_ok : zipAll coverOK 0 coverWit (List.replicate 901 ())=true := by decide +kernel

theorem fixed_cover (w : Nat) (hw : w<901) : ∃ q, q<1797 ∧ hitB w (F0 q)=true := by
  obtain ⟨hl,h⟩ := zipAll_spec coverOK 0 () 0 coverWit (List.replicate 901 ()) cover_ok
  have hlen : coverWit.length=901 := by rw [hl,List.length_replicate]
  have hw' := h w (by rw [hlen]; exact hw)
  simp only [coverOK,Nat.zero_add,Bool.and_eq_true,decide_eq_true_eq,lkF] at hw'
  exact ⟨_,hw'.1,hw'.2⟩

theorem F0_mem (q : Nat) (hq : q<1797) :
    F0 q∈ConvexUnfolding.SectionC.ReferenceOrderData.referenceArray.toList.drop 1 := by
  have hl : extFaces0.length=1797 := lengths_ok.2.2.1
  unfold F0
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [hl]; exact hq)]
  exact List.getElem_mem _

theorem hitB_iff (w : Nat) (t : Nat × Nat × Nat) : hitB w t=true ↔ t.1=w ∨ t.2.1=w ∨ t.2.2=w := by
  simp [hitB,or_assoc]

theorem labels_cover : ∀ (n prev next i : Nat), i<n →
    ∃ q, q∈SectionD.SourceRows.labels prev next n ∧ q.2.2=next+i
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n+1, prev, next, i, h => by
    match i with
    | 0 => exact ⟨(prev,0,next),by simp [SectionD.SourceRows.labels],rfl⟩
    | k+1 =>
      obtain ⟨q,hq,he⟩ := labels_cover n next (next+1) k (by omega)
      exact ⟨q,by simp [SectionD.SourceRows.labels,hq],by omega⟩

theorem fixed_shift_cover (n w : Nat) (hw : w<901) :
    ∃ q, q∈SectionD.SourceReferenceSplice.fullLabels n ∧
      (q.1=SectionC.FixedGuardConstruction.sourceShift n w ∨
        q.2.1=SectionC.FixedGuardConstruction.sourceShift n w ∨
        q.2.2=SectionC.FixedGuardConstruction.sourceShift n w) := by
  obtain ⟨q0,hq0,hhit⟩ := fixed_cover w hw
  refine ⟨SectionC.HistoryPlan.mapLabels (SectionC.FixedGuardConstruction.sourceShift n) (F0 q0),?_,?_⟩
  · rw [SectionD.SourceReferenceSplice.fullLabels,SectionD.SourceReferenceSplice.splice_mem]
    refine Or.inr ?_
    rw [SectionD.SourceReferenceSplice.fixedLabels,←List.map_drop]
    exact List.mem_map.mpr ⟨_,F0_mem q0 hq0,rfl⟩
  · rcases (hitB_iff w _).mp hhit with h|h|h <;>
      simp only [SectionC.HistoryPlan.mapLabels,h] <;> simp

theorem fullLabels_cover (n v : Nat) (hv : v<901+n) :
    ∃ q, q∈SectionD.SourceReferenceSplice.fullLabels n ∧ (q.1=v ∨ q.2.1=v ∨ q.2.2=v) := by
  by_cases h1 : v<285
  · obtain ⟨q,hq,hc⟩ := fixed_shift_cover n v (by omega)
    have : SectionC.FixedGuardConstruction.sourceShift n v=v := by
      simp [SectionC.FixedGuardConstruction.sourceShift,h1]
    rw [this] at hc
    exact ⟨q,hq,hc⟩
  · by_cases h2 : v<285+n
    · obtain ⟨q,hq,he⟩ := labels_cover n 2 285 (v-285) (by omega)
      refine ⟨q,?_,Or.inr (Or.inr (by omega))⟩
      rw [SectionD.SourceReferenceSplice.fullLabels,SectionD.SourceReferenceSplice.splice_mem]
      exact Or.inl hq
    · obtain ⟨q,hq,hc⟩ := fixed_shift_cover n (v-n) (by omega)
      have : SectionC.FixedGuardConstruction.sourceShift n (v-n)=v := by
        have hn : ¬ v-n<285 := by omega
        simp only [SectionC.FixedGuardConstruction.sourceShift,hn,↓reduceIte]
        omega
      rw [this] at hc
      exact ⟨q,hq,hc⟩

end ConvexUnfolding.SectionI.Con
