import SphereWork.M730.Table00
import SphereWork.M730.Table01
import SphereWork.M730.Table02
import SphereWork.M730.Table03
import SphereWork.M730.Table04
import SphereWork.M730.Table05
import SphereWork.M730.Table06
import SphereWork.M730.Table07
import SphereWork.M730.Table08
import SphereWork.M730.Table09
import SphereWork.M730.Table10
import SphereWork.M730.Table11
import SphereWork.M730.Table12
import SphereWork.M730.Table13
import SphereWork.M730.Table14
import SphereWork.M730.Table15
import SphereWork.M730.Table16
import SphereWork.M730.Table17
import SphereWork.M730.Table18
import SphereWork.M730.Table19
import SphereWork.M730.Table20
import SphereWork.M730.Table21
import SphereWork.M730.Table22
import SphereWork.M730.Table23
import SphereWork.M730.Table24
import SphereWork.M730.Table25
import SphereWork.M730.Table26
import SphereWork.M730.Table27
import SphereWork.M730.Table28
import SphereWork.M730.Table29
import SphereWork.M730.Table30
import SphereWork.M730.Table31
import SphereWork.M730.Table32
import SphereWork.M730.Table33

namespace Sphere.Proofs.M730Work.MatrixBound

theorem runCovered : Covered .run ⟨26500,33334,5,0⟩ :=
  Covered.power 20
    (Covered.height 29917
       (Covered.height 28208
          (Covered.power 5
             (Covered.height 27354
                (Covered.height 26927
                   (Covered.height 26713 panel000 panel001)
                   (Covered.height 27140 panel002 panel003))
                (Covered.height 27781
                   (Covered.height 27567 panel004 panel005)
                   (Covered.height 27994 panel006
                      (Covered.height 28101 panel007 panel008))))
             (Covered.power 8
                (Covered.power 6 panel042 panel049)
                (Covered.power 13 panel059 panel068)))
          (Covered.power 5
             (Covered.height 29062
                (Covered.height 28635
                   (Covered.height 28421
                      (Covered.height 28314 panel009 panel010)
                      (Covered.height 28528 panel011 panel012))
                   (Covered.height 28848
                      (Covered.height 28741 panel013 panel014)
                      (Covered.height 28955 panel015 panel016)))
                (Covered.height 29489
                   (Covered.height 29275
                      (Covered.height 29168 panel017 panel018)
                      (Covered.height 29382 panel019 panel020))
                   (Covered.height 29703
                      (Covered.height 29596 panel021 panel022)
                      (Covered.height 29810 panel023 panel024))))
             (Covered.power 8
                (Covered.power 6
                   (Covered.height 29062 panel043 panel044)
                   (Covered.height 29062 panel050 panel051))
                (Covered.power 13
                   (Covered.height 29062 panel060 panel061) panel069))))
       (Covered.power 5
          (Covered.height 30771
             (Covered.height 30344
                (Covered.height 30130
                   (Covered.height 30023 panel025 panel026)
                   (Covered.height 30237 panel027 panel028))
                (Covered.height 30557
                   (Covered.height 30450 panel029 panel030)
                   (Covered.height 30664 panel031 panel032)))
             (Covered.height 31198
                (Covered.height 30984
                   (Covered.height 30877 panel033 panel034)
                   (Covered.height 31091 panel035 panel036))
                (Covered.height 31625
                   (Covered.height 31411 panel037 panel038)
                   (Covered.height 32052 panel039
                      (Covered.height 32479 panel040 panel041)))))
          (Covered.power 8
             (Covered.height 31625
                (Covered.power 6
                   (Covered.height 30771 panel045 panel046)
                   (Covered.height 30771 panel052
                      (Covered.height 31198 panel053 panel054)))
                (Covered.power 6
                   (Covered.height 32479 panel047 panel048)
                   (Covered.height 32906
                      (Covered.height 32479 panel055 panel056)
                      (Covered.power 7 panel057 panel058))))
             (Covered.power 11
                (Covered.height 30771 panel062
                   (Covered.height 31625 panel064 panel066))
                (Covered.power 13
                   (Covered.height 30771 panel063
                      (Covered.height 31625 panel065 panel067))
                   (Covered.height 30771 panel070
                      (Covered.height 31625 panel071 panel072)))))))
    (Covered.height 29800
       (Covered.power 100
          (Covered.power 39
             (Covered.height 28975
                (Covered.height 28150 panel073
                   (Covered.power 27 panel074 panel075))
                (Covered.power 27 panel076
                   (Covered.power 33 panel077 panel078)))
             (Covered.height 28800
                (Covered.height 28300
                   (Covered.height 27800
                      (Covered.height 27150 panel101
                         (Covered.power 73
                            (Covered.power 57 panel102 panel103)
                            (Covered.height 27475 panel104
                               (Covered.power 85 panel105
                                  (Covered.height 27637 panel106 panel107)))))
                      (Covered.power 73
                         (Covered.power 57 panel108
                            (Covered.height 28050 panel119 panel120))
                         (Covered.power 85
                            (Covered.height 28050 panel125 panel126)
                            (Covered.height 28050
                               (Covered.power 92 panel127 panel128) panel129))))
                   (Covered.power 65
                      (Covered.power 57
                         (Covered.power 47 panel109 panel110)
                         (Covered.height 28550 panel121 panel122))
                      (Covered.height 28550
                         (Covered.power 73 panel123
                            (Covered.power 85 panel130 panel132))
                         (Covered.power 73 panel124
                            (Covered.power 85 panel131 panel133)))))
                (Covered.power 57
                   (Covered.height 29300
                      (Covered.power 47 panel111
                         (Covered.height 29050 panel114
                            (Covered.power 52 panel115 panel116)))
                      (Covered.power 47
                         (Covered.power 43 panel112 panel113)
                         (Covered.power 52 panel117 panel118)))
                   (Covered.power 65
                      (Covered.height 29050 panel134
                         (Covered.height 29300 panel135 panel138))
                      (Covered.power 73
                         (Covered.height 29050 panel136
                            (Covered.height 29300 panel137 panel139))
                         (Covered.height 29300
                            (Covered.power 85 panel140 panel141) panel142))))))
          (Covered.height 27200
             (Covered.power 202
                (Covered.power 135
                   (Covered.height 26850 panel143 panel145)
                   (Covered.height 27025
                      (Covered.height 26850 panel144
                         (Covered.power 163 panel146 panel147))
                      (Covered.power 163 panel148
                         (Covered.power 181 panel149 panel150))))
                (Covered.power 271
                   (Covered.height 26850
                      (Covered.height 26675 panel151
                         (Covered.power 232 panel152 panel153))
                      (Covered.power 232
                         (Covered.height 27025 panel158
                            (Covered.height 27112 panel160 panel161))
                         (Covered.height 27025 panel159 panel162)))
                   (Covered.power 406
                      (Covered.height 26675
                         (Covered.power 326 panel154 panel155)
                         (Covered.height 26850
                            (Covered.power 326 panel156 panel157) panel163)) panel164)))
             (Covered.height 28000
                (Covered.power 135
                   (Covered.power 116
                      (Covered.height 27600
                         (Covered.height 27400 panel165 panel167)
                         (Covered.power 108
                            (Covered.height 27800 panel170 panel172)
                            (Covered.height 27800 panel171 panel173)))
                      (Covered.height 27600
                         (Covered.height 27400 panel166
                            (Covered.height 27500 panel168 panel169))
                         (Covered.height 27800
                            (Covered.power 125 panel174 panel175) panel176)))
                   (Covered.power 163
                      (Covered.height 27400
                         (Covered.power 148 panel177
                            (Covered.height 27300 panel178 panel179))
                         (Covered.height 27600
                            (Covered.power 148
                               (Covered.height 27500 panel180 panel181) panel182)
                            (Covered.height 27800
                               (Covered.power 148 panel187 panel188) panel189)))
                      (Covered.power 202
                         (Covered.height 27400
                            (Covered.power 181
                               (Covered.height 27300 panel183 panel184) panel185)
                            (Covered.height 27600 panel186 panel190)) panel191)))
                (Covered.power 202
                   (Covered.height 28900
                      (Covered.power 135
                         (Covered.height 28450
                            (Covered.power 116 panel192 panel193) panel194) panel195) panel196) panel197))))
       (Covered.power 42
          (Covered.height 30683
             (Covered.power 28
                (Covered.power 24 panel079 panel080)
                (Covered.power 34
                   (Covered.height 30241 panel082 panel083)
                   (Covered.height 30241 panel084 panel085)))
             (Covered.height 31567
                (Covered.power 28 panel081 panel086) panel087))
          (Covered.power 86
             (Covered.height 30683
                (Covered.power 49
                   (Covered.height 30241
                      (Covered.power 46 panel088 panel089) panel090)
                   (Covered.power 57
                      (Covered.height 30241
                         (Covered.power 53 panel091 panel092) panel093)
                      (Covered.power 69
                         (Covered.height 30241 panel095 panel096) panel097)))
                (Covered.height 31567
                   (Covered.power 57 panel094 panel098) panel099)) panel100)))

theorem floorCovered : Covered .floor ⟨26500,26500,5,50⟩ :=
  Covered.power 8
    (Covered.power 5 panel212
       (Covered.power 6 panel213 panel214))
    (Covered.power 20
       (Covered.power 12 panel215 panel216)
       (Covered.power 40 panel217 panel218))

theorem coldCovered : Covered .cold ⟨26500,26500,5,50⟩ :=
  Covered.power 8
    (Covered.power 5 panel198
       (Covered.power 6 panel199 panel200))
    (Covered.power 20
       (Covered.power 12 panel201 panel202)
       (Covered.power 40 panel203 panel204))

theorem nearCovered : Covered .near ⟨26500,26500,5,50⟩ :=
  Covered.power 8
    (Covered.power 5 panel205
       (Covered.power 6 panel206 panel207))
    (Covered.power 20
       (Covered.power 12 panel208 panel209)
       (Covered.power 40 panel210 panel211))

theorem highCovered : Covered .high ⟨33333,33334,5,0⟩ :=
  Covered.power 12
    (Covered.power 6
       (Covered.power 5 panel219 panel220)
       (Covered.power 8 panel221 panel222))
    (Covered.power 40
       (Covered.power 20 panel223 panel224)
       (Covered.power 50 panel225 panel226))

theorem farCovered : Covered .far ⟨33333,33334,5,0⟩ :=
  Covered.power 12
    (Covered.power 6
       (Covered.power 5 panel227 panel228)
       (Covered.power 8 panel229 panel230))
    (Covered.power 40
       (Covered.power 20 panel231 panel232)
       (Covered.power 50 panel233 panel234))

theorem startCovered : Covered .start ⟨26500,26500,50,50⟩ :=
  panel236

theorem lowerCovered : Covered .lower ⟨26500,26500,50,50⟩ :=
  panel235

end Sphere.Proofs.M730Work.MatrixBound
