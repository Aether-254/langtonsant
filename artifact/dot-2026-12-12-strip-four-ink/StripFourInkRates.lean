import StripFourRates

/-!
# Potentials for initial colors in four columns

Each word has two prices. Index zero charges black cells and index
one charges white cells. Horizontal reflection interchanges them.
-/

namespace LangtonsAnt.StripFour.Tariff.Ink

private def f1 : Price := fun i => match i with
  | 0 => 42 | _ => 42
private def f2 : Price := fun i => match i with
  | 0 => 41 | _ => 42
private def f3 : Price := fun i => match i with
  | 0 => 40 | _ => 66
private def f4 : Price := fun i => match i with
  | 0 => 40 | _ => 49
private def f5 : Price := fun i => match i with
  | 0 => 148 | _ => 126
private def f6 : Price := fun i => match i with
  | 0 => 144 | _ => 126
private def t1 : Rate := .node f6 .dead .dead
private def f7 : Price := fun i => match i with
  | 0 => 147 | _ => 121
private def f8 : Price := fun i => match i with
  | 0 => 176 | _ => 120
private def f9 : Price := fun i => match i with
  | 0 => 175 | _ => 120
private def f10 : Price := fun i => match i with
  | 0 => 174 | _ => 166
private def t2 : Rate := .node f10 .dead .dead
private def f11 : Price := fun i => match i with
  | 0 => 173 | _ => 161
private def f12 : Price := fun i => match i with
  | 0 => 172 | _ => 160
private def f13 : Price := fun i => match i with
  | 0 => 171 | _ => 158
private def f14 : Price := fun i => match i with
  | 0 => 170 | _ => 192
private def f15 : Price := fun i => match i with
  | 0 => 154 | _ => 187
private def f16 : Price := fun i => match i with
  | 0 => 178 | _ => 186
private def f17 : Price := fun i => match i with
  | 0 => 168 | _ => 184
private def t3 : Rate := .node f17 .dead .dead
private def t4 : Rate := .node f16 .dead t3
private def t5 : Rate := .node f15 .dead t4
private def t6 : Rate := .node f14 .dead t5
private def t7 : Rate := .node f13 t6 .dead
private def t8 : Rate := .node f12 .dead t7
private def t9 : Rate := .node f11 .dead t8
private def t10 : Rate := .node f10 t2 t9
private def t11 : Rate := .node f9 t10 .dead
private def f18 : Price := fun i => match i with
  | 0 => 174 | _ => 110
private def f19 : Price := fun i => match i with
  | 0 => 174 | _ => 162
private def f20 : Price := fun i => match i with
  | 0 => 170 | _ => 160
private def t12 : Rate := .node f20 .dead .dead
private def t13 : Rate := .node f19 .dead t12
private def t14 : Rate := .node f18 .dead t13
private def t15 : Rate := .node f8 t11 t14
private def f21 : Price := fun i => match i with
  | 0 => 146 | _ => 194
private def f22 : Price := fun i => match i with
  | 0 => 145 | _ => 192
private def f23 : Price := fun i => match i with
  | 0 => 144 | _ => 226
private def f24 : Price := fun i => match i with
  | 0 => 143 | _ => 225
private def f25 : Price := fun i => match i with
  | 0 => 142 | _ => 224
private def t16 : Rate := .node f25 .dead .dead
private def t17 : Rate := .node f25 t16 .dead
private def t18 : Rate := .node f24 t17 .dead
private def f26 : Price := fun i => match i with
  | 0 => 128 | _ => 221
private def f27 : Price := fun i => match i with
  | 0 => 152 | _ => 220
private def f28 : Price := fun i => match i with
  | 0 => 142 | _ => 218
private def t19 : Rate := .node f28 .dead .dead
private def t20 : Rate := .node f27 .dead t19
private def t21 : Rate := .node f26 .dead t20
private def t22 : Rate := .node f23 t18 t21
private def t23 : Rate := .node f22 t22 .dead
private def t24 : Rate := .node f21 .dead t23
private def t25 : Rate := .node f7 t15 t24
private def t26 : Rate := .node f5 t1 t25
private def f29 : Price := fun i => match i with
  | 0 => 150 | _ => 48
private def f30 : Price := fun i => match i with
  | 0 => 214 | _ => 160
private def f31 : Price := fun i => match i with
  | 0 => 214 | _ => 154
private def t27 : Rate := .node f31 .dead .dead
private def t28 : Rate := .node f30 t27 .dead
private def t29 : Rate := .node f29 t28 .dead
private def f32 : Price := fun i => match i with
  | 0 => 148 | _ => 46
private def f33 : Price := fun i => match i with
  | 0 => 164 | _ => 80
private def f34 : Price := fun i => match i with
  | 0 => 220 | _ => 154
private def f35 : Price := fun i => match i with
  | 0 => 220 | _ => 146
private def t30 : Rate := .node f35 .dead .dead
private def t31 : Rate := .node f34 t30 .dead
private def t32 : Rate := .node f33 t31 .dead
private def f36 : Price := fun i => match i with
  | 0 => 162 | _ => 78
private def t33 : Rate := .node f36 .dead .dead
private def t34 : Rate := .node f33 t32 t33
private def t35 : Rate := .node f32 .dead t34
private def t36 : Rate := .node f29 t29 t35
private def t37 : Rate := .node f4 t26 t36
private def f37 : Price := fun i => match i with
  | 0 => 39 | _ => 65
private def f38 : Price := fun i => match i with
  | 0 => 68 | _ => 64
private def f39 : Price := fun i => match i with
  | 0 => 68 | _ => 63
private def f40 : Price := fun i => match i with
  | 0 => 118 | _ => 62
private def t38 : Rate := .node f40 .dead .dead
private def f41 : Price := fun i => match i with
  | 0 => 117 | _ => 57
private def f42 : Price := fun i => match i with
  | 0 => 116 | _ => 56
private def f43 : Price := fun i => match i with
  | 0 => 115 | _ => 54
private def f44 : Price := fun i => match i with
  | 0 => 114 | _ => 88
private def f45 : Price := fun i => match i with
  | 0 => 112 | _ => 83
private def f46 : Price := fun i => match i with
  | 0 => 186 | _ => 156
private def f47 : Price := fun i => match i with
  | 0 => 182 | _ => 152
private def f48 : Price := fun i => match i with
  | 0 => 200 | _ => 214
private def f49 : Price := fun i => match i with
  | 0 => 199 | _ => 213
private def f50 : Price := fun i => match i with
  | 0 => 198 | _ => 212
private def t39 : Rate := .node f50 .dead .dead
private def t40 : Rate := .node f49 t39 .dead
private def t41 : Rate := .node f48 .dead t40
private def t42 : Rate := .node f47 t41 .dead
private def t43 : Rate := .node f46 t42 .dead
private def f51 : Price := fun i => match i with
  | 0 => 134 | _ => 82
private def f52 : Price := fun i => match i with
  | 0 => 116 | _ => 80
private def f53 : Price := fun i => match i with
  | 0 => 140 | _ => 208
private def f54 : Price := fun i => match i with
  | 0 => 131 | _ => 204
private def f55 : Price := fun i => match i with
  | 0 => 130 | _ => 256
private def f56 : Price := fun i => match i with
  | 0 => 129 | _ => 255
private def f57 : Price := fun i => match i with
  | 0 => 128 | _ => 254
private def f58 : Price := fun i => match i with
  | 0 => 127 | _ => 253
private def f59 : Price := fun i => match i with
  | 0 => 126 | _ => 252
private def t44 : Rate := .node f59 .dead .dead
private def t45 : Rate := .node f58 t44 .dead
private def t46 : Rate := .node f57 t45 .dead
private def t47 : Rate := .node f56 t46 .dead
private def t48 : Rate := .node f55 .dead t47
private def t49 : Rate := .node f54 t48 .dead
private def t50 : Rate := .node f53 t49 .dead
private def f60 : Price := fun i => match i with
  | 0 => 186 | _ => 186
private def t51 : Rate := .node f60 .dead .dead
private def t52 : Rate := .node f52 t50 t51
private def t53 : Rate := .node f51 .dead t52
private def t54 : Rate := .node f45 t43 t53
private def t55 : Rate := .node f44 .dead t54
private def f61 : Price := fun i => match i with
  | 0 => 220 | _ => 160
private def t56 : Rate := .node f61 .dead .dead
private def t57 : Rate := .node f43 t55 t56
private def t58 : Rate := .node f42 .dead t57
private def t59 : Rate := .node f41 .dead t58
private def t60 : Rate := .node f40 t38 t59
private def t61 : Rate := .node f39 t60 .dead
private def f62 : Price := fun i => match i with
  | 0 => 67 | _ => 59
private def f63 : Price := fun i => match i with
  | 0 => 136 | _ => 148
private def f64 : Price := fun i => match i with
  | 0 => 132 | _ => 144
private def f65 : Price := fun i => match i with
  | 0 => 164 | _ => 158
private def t62 : Rate := .node f65 .dead .dead
private def t63 : Rate := .node f64 t62 .dead
private def f66 : Price := fun i => match i with
  | 0 => 135 | _ => 147
private def f67 : Price := fun i => match i with
  | 0 => 134 | _ => 146
private def f68 : Price := fun i => match i with
  | 0 => 133 | _ => 145
private def t64 : Rate := .node f64 .dead .dead
private def t65 : Rate := .node f68 t64 .dead
private def t66 : Rate := .node f67 t65 .dead
private def t67 : Rate := .node f66 t66 .dead
private def t68 : Rate := .node f63 t63 t67
private def f69 : Price := fun i => match i with
  | 0 => 66 | _ => 58
private def f70 : Price := fun i => match i with
  | 0 => 61 | _ => 56
private def f71 : Price := fun i => match i with
  | 0 => 60 | _ => 82
private def f72 : Price := fun i => match i with
  | 0 => 60 | _ => 81
private def f73 : Price := fun i => match i with
  | 0 => 124 | _ => 80
private def f74 : Price := fun i => match i with
  | 0 => 123 | _ => 79
private def f75 : Price := fun i => match i with
  | 0 => 122 | _ => 78
private def f76 : Price := fun i => match i with
  | 0 => 121 | _ => 78
private def f77 : Price := fun i => match i with
  | 0 => 120 | _ => 204
private def t69 : Rate := .node f77 .dead .dead
private def t70 : Rate := .node f76 t69 .dead
private def t71 : Rate := .node f75 t70 .dead
private def t72 : Rate := .node f74 t71 .dead
private def t73 : Rate := .node f73 .dead t72
private def t74 : Rate := .node f72 t73 .dead
private def f78 : Price := fun i => match i with
  | 0 => 48 | _ => 72
private def f79 : Price := fun i => match i with
  | 0 => 94 | _ => 124
private def f80 : Price := fun i => match i with
  | 0 => 93 | _ => 123
private def f81 : Price := fun i => match i with
  | 0 => 92 | _ => 122
private def f82 : Price := fun i => match i with
  | 0 => 91 | _ => 121
private def f83 : Price := fun i => match i with
  | 0 => 92 | _ => 120
private def t75 : Rate := .node f83 .dead .dead
private def f84 : Price := fun i => match i with
  | 0 => 90 | _ => 192
private def t76 : Rate := .node f84 .dead .dead
private def t77 : Rate := .node f82 t75 t76
private def t78 : Rate := .node f81 .dead t77
private def t79 : Rate := .node f80 t78 .dead
private def t80 : Rate := .node f79 t79 .dead
private def t81 : Rate := .node f78 t80 .dead
private def t82 : Rate := .node f71 t74 t81
private def t83 : Rate := .node f19 .dead .dead
private def t84 : Rate := .node f70 t82 t83
private def t85 : Rate := .node f69 .dead t84
private def t86 : Rate := .node f62 t68 t85
private def t87 : Rate := .node f38 t61 t86
private def f85 : Price := fun i => match i with
  | 0 => 38 | _ => 90
private def f86 : Price := fun i => match i with
  | 0 => 37 | _ => 88
private def f87 : Price := fun i => match i with
  | 0 => 36 | _ => 122
private def f88 : Price := fun i => match i with
  | 0 => 36 | _ => 121
private def f89 : Price := fun i => match i with
  | 0 => 86 | _ => 120
private def t88 : Rate := .node f89 .dead .dead
private def f90 : Price := fun i => match i with
  | 0 => 84 | _ => 115
private def f91 : Price := fun i => match i with
  | 0 => 106 | _ => 114
private def t89 : Rate := .node f91 .dead .dead
private def t90 : Rate := .node f90 .dead t89
private def t91 : Rate := .node f89 t88 t90
private def t92 : Rate := .node f88 t91 .dead
private def f92 : Price := fun i => match i with
  | 0 => 34 | _ => 117
private def f93 : Price := fun i => match i with
  | 0 => 74 | _ => 206
private def f94 : Price := fun i => match i with
  | 0 => 70 | _ => 202
private def f95 : Price := fun i => match i with
  | 0 => 102 | _ => 216
private def f96 : Price := fun i => match i with
  | 0 => 101 | _ => 215
private def f97 : Price := fun i => match i with
  | 0 => 100 | _ => 214
private def f98 : Price := fun i => match i with
  | 0 => 99 | _ => 213
private def f99 : Price := fun i => match i with
  | 0 => 98 | _ => 212
private def f100 : Price := fun i => match i with
  | 0 => 94 | _ => 208
private def t93 : Rate := .node f100 .dead .dead
private def t94 : Rate := .node f99 .dead t93
private def t95 : Rate := .node f98 .dead t94
private def t96 : Rate := .node f97 .dead t95
private def t97 : Rate := .node f96 t96 .dead
private def t98 : Rate := .node f95 .dead t97
private def t99 : Rate := .node f94 t98 .dead
private def t100 : Rate := .node f93 t99 .dead
private def f101 : Price := fun i => match i with
  | 0 => 56 | _ => 116
private def f102 : Price := fun i => match i with
  | 0 => 35 | _ => 114
private def f103 : Price := fun i => match i with
  | 0 => 34 | _ => 256
private def f104 : Price := fun i => match i with
  | 0 => 30 | _ => 252
private def f105 : Price := fun i => match i with
  | 0 => 62 | _ => 266
private def f106 : Price := fun i => match i with
  | 0 => 61 | _ => 265
private def f107 : Price := fun i => match i with
  | 0 => 60 | _ => 264
private def f108 : Price := fun i => match i with
  | 0 => 59 | _ => 263
private def f109 : Price := fun i => match i with
  | 0 => 58 | _ => 262
private def t101 : Rate := .node f109 .dead .dead
private def t102 : Rate := .node f108 t101 .dead
private def t103 : Rate := .node f107 t102 .dead
private def t104 : Rate := .node f106 t103 .dead
private def t105 : Rate := .node f105 .dead t104
private def t106 : Rate := .node f104 t105 .dead
private def t107 : Rate := .node f103 t106 .dead
private def f110 : Price := fun i => match i with
  | 0 => 112 | _ => 220
private def t108 : Rate := .node f110 .dead .dead
private def t109 : Rate := .node f102 t107 t108
private def t110 : Rate := .node f101 .dead t109
private def t111 : Rate := .node f92 t100 t110
private def t112 : Rate := .node f87 t92 t111
private def t113 : Rate := .node f21 .dead .dead
private def t114 : Rate := .node f86 t112 t113
private def t115 : Rate := .node f85 .dead t114
private def t116 : Rate := .node f37 t87 t115
private def t117 : Rate := .node f3 t37 t116
private def f111 : Price := fun i => match i with
  | 0 => 96 | _ => 84
private def f112 : Price := fun i => match i with
  | 0 => 108 | _ => 112
private def t118 : Rate := .node f112 .dead .dead
private def t119 : Rate := .node f112 t118 .dead
private def t120 : Rate := .node f111 t119 .dead
private def f113 : Price := fun i => match i with
  | 0 => 94 | _ => 82
private def f114 : Price := fun i => match i with
  | 0 => 110 | _ => 116
private def f115 : Price := fun i => match i with
  | 0 => 109 | _ => 116
private def f116 : Price := fun i => match i with
  | 0 => 108 | _ => 166
private def t121 : Rate := .node f116 .dead .dead
private def t122 : Rate := .node f116 t121 .dead
private def t123 : Rate := .node f115 t122 .dead
private def f117 : Price := fun i => match i with
  | 0 => 108 | _ => 114
private def t124 : Rate := .node f117 .dead .dead
private def t125 : Rate := .node f114 t123 t124
private def t126 : Rate := .node f113 .dead t125
private def t127 : Rate := .node f111 t120 t126
private def t128 : Rate := .node f2 t117 t127
private def f118 : Price := fun i => match i with
  | 0 => 41 | _ => 41
private def f119 : Price := fun i => match i with
  | 0 => 66 | _ => 40
private def f120 : Price := fun i => match i with
  | 0 => 65 | _ => 40
private def f121 : Price := fun i => match i with
  | 0 => 64 | _ => 68
private def t129 : Rate := .node f121 .dead .dead
private def f122 : Price := fun i => match i with
  | 0 => 63 | _ => 63
private def f123 : Price := fun i => match i with
  | 0 => 62 | _ => 94
private def f124 : Price := fun i => match i with
  | 0 => 163 | _ => 157
private def f125 : Price := fun i => match i with
  | 0 => 162 | _ => 156
private def f126 : Price := fun i => match i with
  | 0 => 161 | _ => 155
private def f127 : Price := fun i => match i with
  | 0 => 160 | _ => 154
private def f128 : Price := fun i => match i with
  | 0 => 158 | _ => 149
private def f129 : Price := fun i => match i with
  | 0 => 206 | _ => 148
private def f130 : Price := fun i => match i with
  | 0 => 204 | _ => 146
private def t130 : Rate := .node f130 .dead .dead
private def t131 : Rate := .node f129 .dead t130
private def t132 : Rate := .node f128 .dead t131
private def t133 : Rate := .node f127 .dead t132
private def t134 : Rate := .node f126 t133 .dead
private def t135 : Rate := .node f125 .dead t134
private def t136 : Rate := .node f124 .dead t135
private def t137 : Rate := .node f65 t62 t136
private def t138 : Rate := .node f123 t137 .dead
private def f131 : Price := fun i => match i with
  | 0 => 61 | _ => 93
private def f132 : Price := fun i => match i with
  | 0 => 60 | _ => 92
private def f133 : Price := fun i => match i with
  | 0 => 48 | _ => 87
private def f134 : Price := fun i => match i with
  | 0 => 96 | _ => 86
private def f135 : Price := fun i => match i with
  | 0 => 95 | _ => 86
private def f136 : Price := fun i => match i with
  | 0 => 94 | _ => 204
private def f137 : Price := fun i => match i with
  | 0 => 93 | _ => 203
private def f138 : Price := fun i => match i with
  | 0 => 92 | _ => 202
private def t139 : Rate := .node f138 .dead .dead
private def t140 : Rate := .node f138 t139 .dead
private def t141 : Rate := .node f137 t140 .dead
private def t142 : Rate := .node f136 .dead t141
private def t143 : Rate := .node f135 t142 .dead
private def f139 : Price := fun i => match i with
  | 0 => 91 | _ => 76
private def f140 : Price := fun i => match i with
  | 0 => 90 | _ => 178
private def f141 : Price := fun i => match i with
  | 0 => 89 | _ => 178
private def f142 : Price := fun i => match i with
  | 0 => 88 | _ => 198
private def f143 : Price := fun i => match i with
  | 0 => 87 | _ => 197
private def f144 : Price := fun i => match i with
  | 0 => 86 | _ => 196
private def t144 : Rate := .node f144 .dead .dead
private def t145 : Rate := .node f143 t144 .dead
private def t146 : Rate := .node f142 .dead t145
private def t147 : Rate := .node f141 t146 .dead
private def t148 : Rate := .node f140 t147 .dead
private def t149 : Rate := .node f139 t148 .dead
private def t150 : Rate := .node f134 t143 t149
private def t151 : Rate := .node f133 t150 .dead
private def t152 : Rate := .node f132 .dead t151
private def t153 : Rate := .node f131 .dead t152
private def t154 : Rate := .node f123 t138 t153
private def f145 : Price := fun i => match i with
  | 0 => 96 | _ => 62
private def f146 : Price := fun i => match i with
  | 0 => 95 | _ => 60
private def f147 : Price := fun i => match i with
  | 0 => 94 | _ => 94
private def t155 : Rate := .node f147 .dead .dead
private def f148 : Price := fun i => match i with
  | 0 => 92 | _ => 89
private def f149 : Price := fun i => match i with
  | 0 => 128 | _ => 140
private def f150 : Price := fun i => match i with
  | 0 => 159 | _ => 153
private def f151 : Price := fun i => match i with
  | 0 => 158 | _ => 152
private def t156 : Rate := .node f151 .dead .dead
private def t157 : Rate := .node f150 t156 .dead
private def t158 : Rate := .node f127 .dead t157
private def t159 : Rate := .node f149 t158 .dead
private def t160 : Rate := .node f64 t159 .dead
private def f152 : Price := fun i => match i with
  | 0 => 93 | _ => 86
private def f153 : Price := fun i => match i with
  | 0 => 92 | _ => 194
private def f154 : Price := fun i => match i with
  | 0 => 88 | _ => 190
private def f155 : Price := fun i => match i with
  | 0 => 119 | _ => 203
private def f156 : Price := fun i => match i with
  | 0 => 118 | _ => 202
private def f157 : Price := fun i => match i with
  | 0 => 117 | _ => 201
private def f158 : Price := fun i => match i with
  | 0 => 116 | _ => 200
private def t161 : Rate := .node f158 .dead .dead
private def t162 : Rate := .node f157 t161 .dead
private def t163 : Rate := .node f156 t162 .dead
private def t164 : Rate := .node f155 t163 .dead
private def t165 : Rate := .node f77 .dead t164
private def t166 : Rate := .node f154 t165 .dead
private def t167 : Rate := .node f153 t166 .dead
private def t168 : Rate := .node f14 .dead .dead
private def t169 : Rate := .node f152 t167 t168
private def t170 : Rate := .node f44 .dead t169
private def t171 : Rate := .node f148 t160 t170
private def t172 : Rate := .node f147 t155 t171
private def f159 : Price := fun i => match i with
  | 0 => 204 | _ => 166
private def t173 : Rate := .node f159 .dead .dead
private def t174 : Rate := .node f146 t172 t173
private def t175 : Rate := .node f145 .dead t174
private def t176 : Rate := .node f122 t154 t175
private def t177 : Rate := .node f121 t129 t176
private def t178 : Rate := .node f120 t177 .dead
private def f160 : Price := fun i => match i with
  | 0 => 58 | _ => 35
private def f161 : Price := fun i => match i with
  | 0 => 112 | _ => 90
private def f162 : Price := fun i => match i with
  | 0 => 111 | _ => 86
private def f163 : Price := fun i => match i with
  | 0 => 110 | _ => 90
private def t179 : Rate := .node f163 .dead .dead
private def f164 : Price := fun i => match i with
  | 0 => 109 | _ => 89
private def f165 : Price := fun i => match i with
  | 0 => 108 | _ => 88
private def f166 : Price := fun i => match i with
  | 0 => 107 | _ => 87
private def f167 : Price := fun i => match i with
  | 0 => 106 | _ => 86
private def f168 : Price := fun i => match i with
  | 0 => 98 | _ => 76
private def f169 : Price := fun i => match i with
  | 0 => 100 | _ => 140
private def t180 : Rate := .node f169 .dead .dead
private def f170 : Price := fun i => match i with
  | 0 => 90 | _ => 130
private def t181 : Rate := .node f170 .dead .dead
private def t182 : Rate := .node f169 t180 t181
private def t183 : Rate := .node f168 t182 .dead
private def t184 : Rate := .node f167 .dead t183
private def t185 : Rate := .node f166 .dead t184
private def t186 : Rate := .node f165 .dead t185
private def f171 : Price := fun i => match i with
  | 0 => 130 | _ => 142
private def f172 : Price := fun i => match i with
  | 0 => 156 | _ => 152
private def f173 : Price := fun i => match i with
  | 0 => 154 | _ => 150
private def t187 : Rate := .node f173 .dead .dead
private def t188 : Rate := .node f172 .dead t187
private def t189 : Rate := .node f171 .dead t188
private def t190 : Rate := .node f64 .dead t189
private def t191 : Rate := .node f68 t190 .dead
private def t192 : Rate := .node f67 .dead t191
private def t193 : Rate := .node f164 t186 t192
private def t194 : Rate := .node f163 t179 t193
private def t195 : Rate := .node f162 t194 .dead
private def f174 : Price := fun i => match i with
  | 0 => 104 | _ => 84
private def f175 : Price := fun i => match i with
  | 0 => 106 | _ => 88
private def f176 : Price := fun i => match i with
  | 0 => 105 | _ => 87
private def f177 : Price := fun i => match i with
  | 0 => 104 | _ => 86
private def t196 : Rate := .node f177 .dead .dead
private def t197 : Rate := .node f176 t196 .dead
private def f178 : Price := fun i => match i with
  | 0 => 102 | _ => 87
private def f179 : Price := fun i => match i with
  | 0 => 194 | _ => 86
private def f180 : Price := fun i => match i with
  | 0 => 190 | _ => 82
private def t198 : Rate := .node f180 .dead .dead
private def t199 : Rate := .node f179 .dead t198
private def t200 : Rate := .node f178 .dead t199
private def t201 : Rate := .node f175 t197 t200
private def t202 : Rate := .node f63 .dead t64
private def t203 : Rate := .node f174 t201 t202
private def t204 : Rate := .node f161 t195 t203
private def f181 : Price := fun i => match i with
  | 0 => 98 | _ => 34
private def f182 : Price := fun i => match i with
  | 0 => 93 | _ => 32
private def f183 : Price := fun i => match i with
  | 0 => 92 | _ => 88
private def f184 : Price := fun i => match i with
  | 0 => 91 | _ => 88
private def f185 : Price := fun i => match i with
  | 0 => 90 | _ => 92
private def t205 : Rate := .node f185 .dead .dead
private def f186 : Price := fun i => match i with
  | 0 => 89 | _ => 91
private def f187 : Price := fun i => match i with
  | 0 => 88 | _ => 90
private def f188 : Price := fun i => match i with
  | 0 => 182 | _ => 146
private def t206 : Rate := .node f188 .dead .dead
private def f189 : Price := fun i => match i with
  | 0 => 181 | _ => 145
private def f190 : Price := fun i => match i with
  | 0 => 180 | _ => 144
private def f191 : Price := fun i => match i with
  | 0 => 179 | _ => 143
private def f192 : Price := fun i => match i with
  | 0 => 178 | _ => 142
private def f193 : Price := fun i => match i with
  | 0 => 176 | _ => 140
private def f194 : Price := fun i => match i with
  | 0 => 248 | _ => 194
private def f195 : Price := fun i => match i with
  | 0 => 238 | _ => 192
private def t207 : Rate := .node f195 .dead .dead
private def t208 : Rate := .node f194 .dead t207
private def t209 : Rate := .node f193 .dead t208
private def t210 : Rate := .node f192 .dead t209
private def t211 : Rate := .node f191 t210 .dead
private def t212 : Rate := .node f190 .dead t211
private def t213 : Rate := .node f189 .dead t212
private def t214 : Rate := .node f188 t206 t213
private def t215 : Rate := .node f187 t214 .dead
private def f196 : Price := fun i => match i with
  | 0 => 86 | _ => 89
private def f197 : Price := fun i => match i with
  | 0 => 112 | _ => 88
private def f198 : Price := fun i => match i with
  | 0 => 110 | _ => 83
private def f199 : Price := fun i => match i with
  | 0 => 212 | _ => 82
private def f200 : Price := fun i => match i with
  | 0 => 196 | _ => 72
private def t216 : Rate := .node f200 .dead .dead
private def t217 : Rate := .node f199 .dead t216
private def t218 : Rate := .node f198 t217 .dead
private def t219 : Rate := .node f197 .dead t218
private def t220 : Rate := .node f196 .dead t219
private def t221 : Rate := .node f187 t215 t220
private def t222 : Rate := .node f186 t221 .dead
private def t223 : Rate := .node f185 t205 t222
private def t224 : Rate := .node f184 t223 .dead
private def f201 : Price := fun i => match i with
  | 0 => 84 | _ => 78
private def f202 : Price := fun i => match i with
  | 0 => 138 | _ => 88
private def f203 : Price := fun i => match i with
  | 0 => 137 | _ => 87
private def f204 : Price := fun i => match i with
  | 0 => 136 | _ => 86
private def f205 : Price := fun i => match i with
  | 0 => 135 | _ => 85
private def f206 : Price := fun i => match i with
  | 0 => 134 | _ => 84
private def f207 : Price := fun i => match i with
  | 0 => 128 | _ => 83
private def f208 : Price := fun i => match i with
  | 0 => 130 | _ => 82
private def f209 : Price := fun i => match i with
  | 0 => 128 | _ => 72
private def f210 : Price := fun i => match i with
  | 0 => 146 | _ => 136
private def f211 : Price := fun i => match i with
  | 0 => 130 | _ => 126
private def t225 : Rate := .node f211 .dead .dead
private def t226 : Rate := .node f210 .dead t225
private def t227 : Rate := .node f209 t226 .dead
private def t228 : Rate := .node f208 .dead t227
private def t229 : Rate := .node f207 .dead t228
private def t230 : Rate := .node f206 .dead t229
private def f212 : Price := fun i => match i with
  | 0 => 152 | _ => 134
private def f213 : Price := fun i => match i with
  | 0 => 151 | _ => 133
private def f214 : Price := fun i => match i with
  | 0 => 150 | _ => 132
private def f215 : Price := fun i => match i with
  | 0 => 148 | _ => 130
private def f216 : Price := fun i => match i with
  | 0 => 258 | _ => 192
private def t231 : Rate := .node f216 .dead .dead
private def t232 : Rate := .node f215 .dead t231
private def t233 : Rate := .node f214 .dead t232
private def t234 : Rate := .node f213 t233 .dead
private def t235 : Rate := .node f212 .dead t234
private def t236 : Rate := .node f205 t230 t235
private def t237 : Rate := .node f204 .dead t236
private def t238 : Rate := .node f203 t237 .dead
private def t239 : Rate := .node f202 t238 .dead
private def t240 : Rate := .node f201 t239 .dead
private def t241 : Rate := .node f183 t224 t240
private def f217 : Price := fun i => match i with
  | 0 => 130 | _ => 138
private def t242 : Rate := .node f217 .dead .dead
private def t243 : Rate := .node f182 t241 t242
private def t244 : Rate := .node f181 .dead t243
private def t245 : Rate := .node f160 t204 t244
private def t246 : Rate := .node f119 t178 t245
private def f218 : Price := fun i => match i with
  | 0 => 39 | _ => 66
private def f219 : Price := fun i => match i with
  | 0 => 38 | _ => 74
private def f220 : Price := fun i => match i with
  | 0 => 146 | _ => 146
private def t247 : Rate := .node f220 .dead .dead
private def f221 : Price := fun i => match i with
  | 0 => 168 | _ => 100
private def f222 : Price := fun i => match i with
  | 0 => 166 | _ => 95
private def f223 : Price := fun i => match i with
  | 0 => 220 | _ => 94
private def t248 : Rate := .node f223 .dead .dead
private def t249 : Rate := .node f222 .dead t248
private def t250 : Rate := .node f221 .dead t249
private def t251 : Rate := .node f219 t247 t250
private def t252 : Rate := .node f85 t251 .dead
private def f224 : Price := fun i => match i with
  | 0 => 112 | _ => 142
private def f225 : Price := fun i => match i with
  | 0 => 110 | _ => 140
private def f226 : Price := fun i => match i with
  | 0 => 174 | _ => 160
private def t253 : Rate := .node f226 .dead .dead
private def t254 : Rate := .node f225 .dead t253
private def t255 : Rate := .node f224 .dead t254
private def t256 : Rate := .node f218 t252 t255
private def f227 : Price := fun i => match i with
  | 0 => 35 | _ => 64
private def f228 : Price := fun i => match i with
  | 0 => 34 | _ => 98
private def f229 : Price := fun i => match i with
  | 0 => 33 | _ => 98
private def f230 : Price := fun i => match i with
  | 0 => 32 | _ => 126
private def t257 : Rate := .node f230 .dead .dead
private def f231 : Price := fun i => match i with
  | 0 => 31 | _ => 121
private def f232 : Price := fun i => match i with
  | 0 => 30 | _ => 152
private def f233 : Price := fun i => match i with
  | 0 => 124 | _ => 208
private def t258 : Rate := .node f233 .dead .dead
private def f234 : Price := fun i => match i with
  | 0 => 123 | _ => 207
private def f235 : Price := fun i => match i with
  | 0 => 122 | _ => 206
private def f236 : Price := fun i => match i with
  | 0 => 121 | _ => 205
private def f237 : Price := fun i => match i with
  | 0 => 190 | _ => 256
private def f238 : Price := fun i => match i with
  | 0 => 180 | _ => 254
private def t259 : Rate := .node f238 .dead .dead
private def t260 : Rate := .node f237 .dead t259
private def t261 : Rate := .node f156 .dead t260
private def t262 : Rate := .node f77 .dead t261
private def t263 : Rate := .node f236 t262 .dead
private def t264 : Rate := .node f235 .dead t263
private def t265 : Rate := .node f234 .dead t264
private def t266 : Rate := .node f233 t258 t265
private def t267 : Rate := .node f232 t266 .dead
private def f239 : Price := fun i => match i with
  | 0 => 28 | _ => 151
private def f240 : Price := fun i => match i with
  | 0 => 54 | _ => 150
private def f241 : Price := fun i => match i with
  | 0 => 52 | _ => 145
private def f242 : Price := fun i => match i with
  | 0 => 154 | _ => 144
private def f243 : Price := fun i => match i with
  | 0 => 138 | _ => 134
private def t268 : Rate := .node f243 .dead .dead
private def t269 : Rate := .node f242 .dead t268
private def t270 : Rate := .node f241 t269 .dead
private def t271 : Rate := .node f240 .dead t270
private def t272 : Rate := .node f239 .dead t271
private def t273 : Rate := .node f232 t267 t272
private def f244 : Price := fun i => match i with
  | 0 => 62 | _ => 118
private def t274 : Rate := .node f244 .dead t16
private def t275 : Rate := .node f89 .dead t274
private def t276 : Rate := .node f231 t273 t275
private def t277 : Rate := .node f230 t257 t276
private def t278 : Rate := .node f229 t277 .dead
private def f245 : Price := fun i => match i with
  | 0 => 26 | _ => 93
private def f246 : Price := fun i => match i with
  | 0 => 80 | _ => 148
private def f247 : Price := fun i => match i with
  | 0 => 79 | _ => 144
private def f248 : Price := fun i => match i with
  | 0 => 78 | _ => 148
private def t279 : Rate := .node f248 .dead .dead
private def f249 : Price := fun i => match i with
  | 0 => 77 | _ => 147
private def f250 : Price := fun i => match i with
  | 0 => 76 | _ => 146
private def f251 : Price := fun i => match i with
  | 0 => 70 | _ => 145
private def f252 : Price := fun i => match i with
  | 0 => 72 | _ => 144
private def f253 : Price := fun i => match i with
  | 0 => 70 | _ => 134
private def t280 : Rate := .node f142 .dead .dead
private def f254 : Price := fun i => match i with
  | 0 => 72 | _ => 188
private def t281 : Rate := .node f254 .dead .dead
private def t282 : Rate := .node f142 t280 t281
private def t283 : Rate := .node f253 t282 .dead
private def t284 : Rate := .node f252 .dead t283
private def t285 : Rate := .node f251 .dead t284
private def t286 : Rate := .node f250 .dead t285
private def f255 : Price := fun i => match i with
  | 0 => 94 | _ => 196
private def f256 : Price := fun i => match i with
  | 0 => 93 | _ => 195
private def f257 : Price := fun i => match i with
  | 0 => 200 | _ => 254
private def f258 : Price := fun i => match i with
  | 0 => 192 | _ => 252
private def t287 : Rate := .node f258 .dead .dead
private def t288 : Rate := .node f257 .dead t287
private def t289 : Rate := .node f84 .dead t288
private def t290 : Rate := .node f153 .dead t289
private def t291 : Rate := .node f256 t290 .dead
private def t292 : Rate := .node f255 .dead t291
private def t293 : Rate := .node f249 t286 t292
private def t294 : Rate := .node f248 t279 t293
private def t295 : Rate := .node f247 t294 .dead
private def f259 : Price := fun i => match i with
  | 0 => 72 | _ => 142
private def f260 : Price := fun i => match i with
  | 0 => 74 | _ => 146
private def t296 : Rate := .node f149 .dead .dead
private def t297 : Rate := .node f64 .dead t296
private def t298 : Rate := .node f251 .dead t297
private def t299 : Rate := .node f260 .dead t298
private def f261 : Price := fun i => match i with
  | 0 => 96 | _ => 198
private def t300 : Rate := .node f153 .dead .dead
private def t301 : Rate := .node f261 .dead t300
private def t302 : Rate := .node f259 t299 t301
private def t303 : Rate := .node f246 t295 t302
private def f262 : Price := fun i => match i with
  | 0 => 88 | _ => 92
private def f263 : Price := fun i => match i with
  | 0 => 68 | _ => 90
private def f264 : Price := fun i => match i with
  | 0 => 114 | _ => 198
private def f265 : Price := fun i => match i with
  | 0 => 186 | _ => 252
private def f266 : Price := fun i => match i with
  | 0 => 176 | _ => 250
private def t304 : Rate := .node f266 .dead .dead
private def t305 : Rate := .node f265 .dead t304
private def t306 : Rate := .node f264 .dead t305
private def t307 : Rate := .node f158 .dead t306
private def t308 : Rate := .node f157 t307 .dead
private def t309 : Rate := .node f156 .dead t308
private def t310 : Rate := .node f155 .dead t309
private def t311 : Rate := .node f77 t69 t310
private def t312 : Rate := .node f236 t311 .dead
private def t313 : Rate := .node f77 .dead t161
private def t314 : Rate := .node f236 .dead t313
private def t315 : Rate := .node f235 t312 t314
private def t316 : Rate := .node f234 t315 .dead
private def t317 : Rate := .node f233 t69 t316
private def t318 : Rate := .node f153 t317 .dead
private def t319 : Rate := .node f261 t318 .dead
private def f267 : Price := fun i => match i with
  | 0 => 144 | _ => 196
private def t320 : Rate := .node f267 .dead .dead
private def t321 : Rate := .node f263 t319 t320
private def t322 : Rate := .node f262 .dead t321
private def t323 : Rate := .node f245 t303 t322
private def t324 : Rate := .node f228 t278 t323
private def f268 : Price := fun i => match i with
  | 0 => 147 | _ => 112
private def f269 : Price := fun i => match i with
  | 0 => 146 | _ => 138
private def f270 : Price := fun i => match i with
  | 0 => 146 | _ => 130
private def t325 : Rate := .node f270 .dead .dead
private def t326 : Rate := .node f269 t325 .dead
private def t327 : Rate := .node f268 t326 .dead
private def f271 : Price := fun i => match i with
  | 0 => 146 | _ => 124
private def t328 : Rate := .node f271 .dead .dead
private def t329 : Rate := .node f5 t327 t328
private def t330 : Rate := .node f227 t324 t329
private def t331 : Rate := .node f3 t256 t330
private def t332 : Rate := .node f118 t246 t331
private def t333 : Rate := .node f1 t128 t332
def rate : Rate := t333

end LangtonsAnt.StripFour.Tariff.Ink
