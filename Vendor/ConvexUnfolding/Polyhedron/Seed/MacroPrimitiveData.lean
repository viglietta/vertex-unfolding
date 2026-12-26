module

public import ConvexUnfolding.Polyhedron.Seed.MacroPrimitivePatterns
public import ConvexUnfolding.Polyhedron.MacroCircuitData

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Untrusted pattern metadata is checked against the unchanged literal macro.
No geometric identity is accepted as a certificate field. -/

@[expose] public section
namespace ConvexUnfolding.SectionC.MacroPrimitiveData
open ConvexUnfolding.SectionC.CircuitPattern
open ConvexUnfolding.SectionC.MacroPrimitivePatterns
open ConvexUnfolding.SectionC.MacroCircuitData (program)
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem constant_1 : program[1]?=some (.constant 0) := rfl
theorem constant_8 : program[8]?=some (.constant 1) := rfl
theorem constant_14 : program[14]?=some (.constant (1 / 2)) := rfl
theorem constant_17 : program[17]?=some (.constant (664613997892457936451903530140172289 / 1329227995784915872903807060280344576)) := rfl
theorem constant_24 : program[24]?=some (.constant (181855033772007881667399427601533286507615722521269660031525206908436720194760454594174303136047789876909707858786710148435323716848575922471486852665 / 90927516886003940833699713800766643527566510269194291502442539045833027705398092851932812247479974043058811073464715545576993846852637124667114520576)) := rfl
theorem constant_26 : program[26]?=some (.constant 4) := rfl
theorem constant_36 : program[36]?=some (.constant ((-1361129467683753853853498429727072845823) / 1361129467683753853853498429727072846848)) := rfl
theorem constant_41 : program[41]?=some (.constant (294474510796397388263882916790486419304364303776830875202412262868385792 / 294474510796397388263882916790486419969194647371727762805504563688942251)) := rfl
theorem constant_51 : program[51]?=some (.constant ((-664613997892457936451903530140172289) / 1852673427797059126777135760139006525652319754650249024631321344126610074238976)) := rfl
theorem constant_53 : program[53]?=some (.constant (664613997892457936451903530140172289 / 1852673427797059126777135760139006525652319754650249024631321344126610074238976)) := rfl
theorem constant_64 : program[64]?=some (.constant (-1)) := rfl
theorem constant_72 : program[72]?=some (.constant ((-664613997892457936451903530140172289) / 1329227995784915872903807060280344576)) := rfl
theorem constant_128 : program[128]?=some (.constant 2) := rfl
theorem constant_258 : program[258]?=some (.constant ((-1) / 2)) := rfl
theorem constant_835 : program[835]?=some (.constant (883423532389192164791648750371459259907583942115183288416513691066826753 / 1766847064778384329583297500742918515827483896875618958121606201292619776)) := rfl
theorem constant_869 : program[869]?=some (.constant (1993841993677373809355710590420516865 / 1329227995784915872903807060280344576)) := rfl
theorem constant_1247 : program[1247]?=some (.constant (664613997892457936451903530140172287 / 1329227995784915872903807060280344576)) := rfl
theorem constant_1598 : program[1598]?=some (.constant (-2)) := rfl

def p0 : Registers := (3,5,6)
def p1 : Registers := (9,11,12)
def p2 : Registers := (15,18,19)
def p3 : Registers := (592,598,600)
def p4 : Registers := (822,828,830)
def p5 : Registers := (1230,1236,1238)
def p6 : Registers := (870,878,880)
def p7 : Registers := (1589,1595,1597)
def p8 : Registers := (231,239,241)
def p9 : Registers := (60,62,58)
def p10 : Registers := (3,5,1600)
def p11 : Registers := (9,11,1602)
def p12 : Registers := (15,18,1604)
def p13 : Registers := (60,62,1606)
def n0 : Registers := (20,21,23)
def n1 : Registers := (745,754,764)
def n2 : Registers := (387,396,406)
def n3 : Registers := (789,793,798)
def n4 : Registers := (1025,1034,1044)
def n5 : Registers := (1187,1196,1206)
def n6 : Registers := (858,862,867)
def n7 : Registers := (1384,1393,1403)
def n8 : Registers := (1546,1555,1565)
def n9 : Registers := (40,45,50)
def n10 : Registers := (210,219,229)
def n11 : Registers := (549,558,568)
def n12 : Registers := (20,21,1607)
def n13 : Registers := (745,754,1608)
def n14 : Registers := (387,396,1609)
def n15 : Registers := (789,793,1610)
def n16 : Registers := (1025,1034,1611)
def n17 : Registers := (1187,1196,1612)
def n18 : Registers := (858,862,1613)
def n19 : Registers := (1384,1393,1614)
def n20 : Registers := (1546,1555,1615)
def n21 : Registers := (40,45,1616)
def n22 : Registers := (210,219,1617)
def n23 : Registers := (549,558,1618)


def h0_gx : Pattern := (.atom 36)
def h0_gy : Pattern := (.atom 41)
def h0_q : Pattern := (.atom 24)
def h0_out : Registers := (40,45,50)

def h1_gx : Pattern := (.atom 768)
def h1_gy : Pattern := (.atom 772)
def h1_q : Pattern := (.atom 775)
def h1_out : Registers := (789,793,798)

def h2_gx : Pattern := (.atom 837)
def h2_gy : Pattern := (.atom 841)
def h2_q : Pattern := (.atom 844)
def h2_out : Registers := (858,862,867)

def c0_edge : Registers := (67,69,71)
def c0_seed : Registers := (40,45,50)
def c0_out : Registers := (144,153,163)
def c0_T : Nat := 132

def c1_edge : Registers := (67,69,71)
def c1_seed : Registers := (144,153,163)
def c1_out : Registers := (210,219,229)
def c1_T : Nat := 198

def c2_edge : Registers := (245,247,249)
def c2_seed : Registers := (40,45,50)
def c2_out : Registers := (321,330,340)
def c2_T : Nat := 309

def c3_edge : Registers := (245,247,249)
def c3_seed : Registers := (321,330,340)
def c3_out : Registers := (387,396,406)
def c3_T : Nat := 375

def c4_edge : Registers := (408,410,412)
def c4_seed : Registers := (210,219,229)
def c4_out : Registers := (483,492,502)
def c4_T : Nat := 471

def c5_edge : Registers := (408,410,412)
def c5_seed : Registers := (483,492,502)
def c5_out : Registers := (549,558,568)
def c5_T : Nat := 537

def c6_edge : Registers := (604,606,608)
def c6_seed : Registers := (387,396,406)
def c6_out : Registers := (679,688,698)
def c6_T : Nat := 667

def c7_edge : Registers := (604,606,608)
def c7_seed : Registers := (679,688,698)
def c7_out : Registers := (745,754,764)
def c7_T : Nat := 733

def c8_edge : Registers := (884,886,888)
def c8_seed : Registers := (858,862,867)
def c8_out : Registers := (959,968,978)
def c8_T : Nat := 947

def c9_edge : Registers := (884,886,888)
def c9_seed : Registers := (959,968,978)
def c9_out : Registers := (1025,1034,1044)
def c9_T : Nat := 1013

def c10_edge : Registers := (1046,1048,1050)
def c10_seed : Registers := (789,793,798)
def c10_out : Registers := (1121,1130,1140)
def c10_T : Nat := 1109

def c11_edge : Registers := (1046,1048,1050)
def c11_seed : Registers := (1121,1130,1140)
def c11_out : Registers := (1187,1196,1206)
def c11_T : Nat := 1175

def c12_edge : Registers := (1242,1244,1246)
def c12_seed : Registers := (210,219,229)
def c12_out : Registers := (1318,1327,1337)
def c12_T : Nat := 1306

def c13_edge : Registers := (1242,1244,1246)
def c13_seed : Registers := (1318,1327,1337)
def c13_out : Registers := (1384,1393,1403)
def c13_T : Nat := 1372

def c14_edge : Registers := (1405,1407,1409)
def c14_seed : Registers := (858,862,867)
def c14_out : Registers := (1480,1489,1499)
def c14_T : Nat := 1468

def c15_edge : Registers := (1405,1407,1409)
def c15_seed : Registers := (1480,1489,1499)
def c15_out : Registers := (1546,1555,1565)
def c15_T : Nat := 1534


end ConvexUnfolding.SectionC.MacroPrimitiveData
