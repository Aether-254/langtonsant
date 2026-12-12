import StripFourRates

/-! Checkable price data for the high side of a short rectangle. -/

namespace LangtonsAnt.StripFour.Tariff.Short.High

private def f1 : Price := fun i => match i with
  | 0 => 8 | 1 => 0 | 2 => 16 | 3 => 0 | 4 => 24 | 5 => 16 | 6 => 32 | 7 => 44 | 8 => 60 | 9 => 76 | 10 => 100 | 11 => 118 | _ => 150
private def f2 : Price := fun i => match i with
  | 0 => 41 | 1 => 41 | 2 => 33 | 3 => 49 | 4 => 33 | 5 => 51 | 6 => 49 | 7 => 65 | 8 => 77 | 9 => 93 | 10 => 109 | 11 => 127 | _ => 151
private def f3 : Price := fun i => match i with
  | 0 => 40 | 1 => 40 | 2 => 32 | 3 => 48 | 4 => 32 | 5 => 56 | 6 => 48 | 7 => 64 | 8 => 76 | 9 => 92 | 10 => 108 | 11 => 132 | _ => 150
private def f4 : Price := fun i => match i with
  | 0 => 40 | 1 => 40 | 2 => 32 | 3 => 48 | 4 => 32 | 5 => 51 | 6 => 48 | 7 => 64 | 8 => 76 | 9 => 92 | 10 => 108 | 11 => 127 | _ => 145
private def f5 : Price := fun i => match i with
  | 0 => 108 | 1 => 108 | 2 => 108 | 3 => 108 | 4 => 108 | 5 => 100 | 6 => 114 | 7 => 100 | 8 => 114 | 9 => 116 | 10 => 130 | 11 => 144 | _ => 158
private def t1 : Rate := .node f5 .dead .dead
private def f6 : Price := fun i => match i with
  | 0 => 96 | 1 => 96 | 2 => 96 | 3 => 96 | 4 => 96 | 5 => 88 | 6 => 104 | 7 => 88 | 8 => 109 | 9 => 104 | 10 => 120 | 11 => 124 | _ => 124
private def f7 : Price := fun i => match i with
  | 0 => 102 | 1 => 102 | 2 => 102 | 3 => 102 | 4 => 102 | 5 => 94 | 6 => 108 | 7 => 94 | 8 => 108 | 9 => 110 | 10 => 124 | 11 => 138 | _ => 152
private def f8 : Price := fun i => match i with
  | 0 => 130 | 1 => 130 | 2 => 130 | 3 => 130 | 4 => 130 | 5 => 130 | 6 => 122 | 7 => 136 | 8 => 122 | 9 => 136 | 10 => 138 | 11 => 152 | _ => 166
private def t2 : Rate := .node f8 .dead .dead
private def f9 : Price := fun i => match i with
  | 0 => 114 | 1 => 114 | 2 => 114 | 3 => 114 | 4 => 114 | 5 => 114 | 6 => 106 | 7 => 112 | 8 => 106 | 9 => 112 | 10 => 120 | 11 => 120 | _ => 120
private def f10 : Price := fun i => match i with
  | 0 => 120 | 1 => 120 | 2 => 120 | 3 => 120 | 4 => 120 | 5 => 120 | 6 => 112 | 7 => 128 | 8 => 112 | 9 => 134 | 10 => 128 | 11 => 144 | _ => 156
private def f11 : Price := fun i => match i with
  | 0 => 110 | 1 => 110 | 2 => 110 | 3 => 110 | 4 => 110 | 5 => 110 | 6 => 102 | 7 => 118 | 8 => 102 | 9 => 124 | 10 => 112 | 11 => 134 | _ => 128
private def f12 : Price := fun i => match i with
  | 0 => 126 | 1 => 126 | 2 => 126 | 3 => 126 | 4 => 126 | 5 => 126 | 6 => 118 | 7 => 132 | 8 => 118 | 9 => 132 | 10 => 134 | 11 => 148 | _ => 162
private def f13 : Price := fun i => match i with
  | 0 => 110 | 1 => 110 | 2 => 110 | 3 => 110 | 4 => 110 | 5 => 110 | 6 => 102 | 7 => 108 | 8 => 102 | 9 => 108 | 10 => 116 | 11 => 116 | _ => 116
private def f14 : Price := fun i => match i with
  | 0 => 116 | 1 => 116 | 2 => 116 | 3 => 116 | 4 => 116 | 5 => 116 | 6 => 108 | 7 => 124 | 8 => 108 | 9 => 130 | 10 => 124 | 11 => 140 | _ => 152
private def f15 : Price := fun i => match i with
  | 0 => 106 | 1 => 106 | 2 => 106 | 3 => 106 | 4 => 106 | 5 => 106 | 6 => 98 | 7 => 114 | 8 => 98 | 9 => 120 | 10 => 108 | 11 => 130 | _ => 124
private def t3 : Rate := .node f15 .dead .dead
private def t4 : Rate := .node f14 .dead t3
private def t5 : Rate := .node f13 .dead t4
private def t6 : Rate := .node f12 .dead t5
private def t7 : Rate := .node f11 t6 .dead
private def t8 : Rate := .node f10 .dead t7
private def t9 : Rate := .node f9 .dead t8
private def t10 : Rate := .node f8 t2 t9
private def t11 : Rate := .node f7 t10 .dead
private def f16 : Price := fun i => match i with
  | 0 => 92 | 1 => 92 | 2 => 92 | 3 => 92 | 4 => 92 | 5 => 84 | 6 => 90 | 7 => 84 | 8 => 90 | 9 => 90 | 10 => 90 | 11 => 90 | _ => 90
private def f17 : Price := fun i => match i with
  | 0 => 122 | 1 => 122 | 2 => 122 | 3 => 122 | 4 => 122 | 5 => 122 | 6 => 114 | 7 => 130 | 8 => 114 | 9 => 136 | 10 => 130 | 11 => 146 | _ => 158
private def f18 : Price := fun i => match i with
  | 0 => 112 | 1 => 112 | 2 => 112 | 3 => 112 | 4 => 112 | 5 => 112 | 6 => 104 | 7 => 120 | 8 => 104 | 9 => 126 | 10 => 114 | 11 => 136 | _ => 130
private def t12 : Rate := .node f18 .dead .dead
private def t13 : Rate := .node f17 .dead t12
private def t14 : Rate := .node f16 .dead t13
private def t15 : Rate := .node f7 t11 t14
private def f19 : Price := fun i => match i with
  | 0 => 124 | 1 => 124 | 2 => 124 | 3 => 124 | 4 => 124 | 5 => 124 | 6 => 116 | 7 => 132 | 8 => 116 | 9 => 138 | 10 => 132 | 11 => 148 | _ => 160
private def f20 : Price := fun i => match i with
  | 0 => 114 | 1 => 114 | 2 => 114 | 3 => 114 | 4 => 114 | 5 => 114 | 6 => 106 | 7 => 122 | 8 => 106 | 9 => 128 | 10 => 116 | 11 => 138 | _ => 132
private def f21 : Price := fun i => match i with
  | 0 => 129 | 1 => 129 | 2 => 129 | 3 => 129 | 4 => 129 | 5 => 129 | 6 => 121 | 7 => 135 | 8 => 121 | 9 => 135 | 10 => 137 | 11 => 151 | _ => 165
private def f22 : Price := fun i => match i with
  | 0 => 128 | 1 => 128 | 2 => 128 | 3 => 128 | 4 => 128 | 5 => 128 | 6 => 120 | 7 => 134 | 8 => 120 | 9 => 134 | 10 => 136 | 11 => 150 | _ => 164
private def t16 : Rate := .node f22 .dead .dead
private def t17 : Rate := .node f22 t16 .dead
private def t18 : Rate := .node f21 t17 .dead
private def t19 : Rate := .node f11 .dead .dead
private def t20 : Rate := .node f10 .dead t19
private def t21 : Rate := .node f9 .dead t20
private def t22 : Rate := .node f8 t18 t21
private def t23 : Rate := .node f20 t22 .dead
private def t24 : Rate := .node f19 .dead t23
private def t25 : Rate := .node f6 t15 t24
private def t26 : Rate := .node f5 t1 t25
private def f23 : Price := fun i => match i with
  | 0 => 64 | 1 => 64 | 2 => 64 | 3 => 56 | 4 => 72 | 5 => 56 | 6 => 78 | 7 => 72 | 8 => 88 | 9 => 100 | 10 => 116 | 11 => 128 | _ => 144
private def f24 : Price := fun i => match i with
  | 0 => 64 | 1 => 64 | 2 => 64 | 3 => 56 | 4 => 72 | 5 => 56 | 6 => 78 | 7 => 72 | 8 => 88 | 9 => 95 | 10 => 111 | 11 => 123 | _ => 139
private def f25 : Price := fun i => match i with
  | 0 => 86 | 1 => 86 | 2 => 86 | 3 => 86 | 4 => 86 | 5 => 78 | 6 => 94 | 7 => 78 | 8 => 102 | 9 => 94 | 10 => 110 | 11 => 122 | _ => 138
private def f26 : Price := fun i => match i with
  | 0 => 80 | 1 => 80 | 2 => 80 | 3 => 80 | 4 => 80 | 5 => 72 | 6 => 88 | 7 => 72 | 8 => 96 | 9 => 88 | 10 => 104 | 11 => 116 | _ => 132
private def t27 : Rate := .node f26 .dead .dead
private def t28 : Rate := .node f25 t27 .dead
private def t29 : Rate := .node f24 t28 .dead
private def f27 : Price := fun i => match i with
  | 0 => 59 | 1 => 59 | 2 => 59 | 3 => 51 | 4 => 67 | 5 => 51 | 6 => 75 | 7 => 67 | 8 => 83 | 9 => 95 | 10 => 111 | 11 => 123 | _ => 139
private def f28 : Price := fun i => match i with
  | 0 => 58 | 1 => 58 | 2 => 58 | 3 => 50 | 4 => 66 | 5 => 50 | 6 => 74 | 7 => 66 | 8 => 82 | 9 => 94 | 10 => 110 | 11 => 122 | _ => 138
private def f29 : Price := fun i => match i with
  | 0 => 58 | 1 => 58 | 2 => 58 | 3 => 50 | 4 => 66 | 5 => 50 | 6 => 74 | 7 => 66 | 8 => 82 | 9 => 89 | 10 => 105 | 11 => 117 | _ => 133
private def f30 : Price := fun i => match i with
  | 0 => 72 | 1 => 72 | 2 => 72 | 3 => 72 | 4 => 72 | 5 => 64 | 6 => 80 | 7 => 64 | 8 => 88 | 9 => 72 | 10 => 96 | 11 => 80 | _ => 104
private def t30 : Rate := .node f30 .dead .dead
private def t31 : Rate := .node f26 t30 .dead
private def t32 : Rate := .node f29 t31 .dead
private def f31 : Price := fun i => match i with
  | 0 => 56 | 1 => 56 | 2 => 56 | 3 => 48 | 4 => 64 | 5 => 48 | 6 => 72 | 7 => 64 | 8 => 80 | 9 => 92 | 10 => 108 | 11 => 120 | _ => 136
private def t33 : Rate := .node f31 .dead .dead
private def t34 : Rate := .node f28 t32 t33
private def t35 : Rate := .node f27 .dead t34
private def t36 : Rate := .node f23 t29 t35
private def t37 : Rate := .node f4 t26 t36
private def f32 : Price := fun i => match i with
  | 0 => 39 | 1 => 39 | 2 => 31 | 3 => 47 | 4 => 31 | 5 => 55 | 6 => 47 | 7 => 63 | 8 => 75 | 9 => 91 | 10 => 107 | 11 => 130 | _ => 146
private def f33 : Price := fun i => match i with
  | 0 => 38 | 1 => 38 | 2 => 30 | 3 => 46 | 4 => 30 | 5 => 54 | 6 => 46 | 7 => 62 | 8 => 74 | 9 => 90 | 10 => 106 | 11 => 130 | _ => 148
private def f34 : Price := fun i => match i with
  | 0 => 66 | 1 => 66 | 2 => 66 | 3 => 58 | 4 => 74 | 5 => 58 | 6 => 82 | 7 => 74 | 8 => 90 | 9 => 102 | 10 => 118 | 11 => 134 | _ => 158
private def t38 : Rate := .node f34 .dead .dead
private def f35 : Price := fun i => match i with
  | 0 => 61 | 1 => 61 | 2 => 61 | 3 => 53 | 4 => 68 | 5 => 53 | 6 => 68 | 7 => 69 | 8 => 84 | 9 => 97 | 10 => 112 | 11 => 128 | _ => 144
private def f36 : Price := fun i => match i with
  | 0 => 60 | 1 => 60 | 2 => 60 | 3 => 52 | 4 => 68 | 5 => 52 | 6 => 76 | 7 => 68 | 8 => 84 | 9 => 96 | 10 => 112 | 11 => 128 | _ => 152
private def f37 : Price := fun i => match i with
  | 0 => 58 | 1 => 58 | 2 => 58 | 3 => 50 | 4 => 66 | 5 => 50 | 6 => 69 | 7 => 66 | 8 => 82 | 9 => 94 | 10 => 106 | 11 => 122 | _ => 134
private def f38 : Price := fun i => match i with
  | 0 => 62 | 1 => 62 | 2 => 62 | 3 => 54 | 4 => 70 | 5 => 54 | 6 => 78 | 7 => 70 | 8 => 86 | 9 => 98 | 10 => 114 | 11 => 130 | _ => 154
private def f39 : Price := fun i => match i with
  | 0 => 57 | 1 => 57 | 2 => 57 | 3 => 49 | 4 => 65 | 5 => 49 | 6 => 67 | 7 => 65 | 8 => 81 | 9 => 93 | 10 => 109 | 11 => 125 | _ => 142
private def f40 : Price := fun i => match i with
  | 0 => 74 | 1 => 74 | 2 => 74 | 3 => 74 | 4 => 66 | 5 => 82 | 6 => 66 | 7 => 84 | 8 => 82 | 9 => 98 | 10 => 110 | 11 => 126 | _ => 142
private def f41 : Price := fun i => match i with
  | 0 => 70 | 1 => 70 | 2 => 70 | 3 => 70 | 4 => 62 | 5 => 78 | 6 => 62 | 7 => 80 | 8 => 78 | 9 => 94 | 10 => 106 | 11 => 122 | _ => 137
private def f42 : Price := fun i => match i with
  | 0 => 100 | 1 => 100 | 2 => 100 | 3 => 100 | 4 => 100 | 5 => 100 | 6 => 92 | 7 => 108 | 8 => 92 | 9 => 116 | 10 => 108 | 11 => 124 | _ => 136
private def f43 : Price := fun i => match i with
  | 0 => 99 | 1 => 99 | 2 => 99 | 3 => 99 | 4 => 99 | 5 => 99 | 6 => 91 | 7 => 107 | 8 => 91 | 9 => 115 | 10 => 107 | 11 => 123 | _ => 135
private def f44 : Price := fun i => match i with
  | 0 => 98 | 1 => 98 | 2 => 98 | 3 => 98 | 4 => 98 | 5 => 98 | 6 => 90 | 7 => 106 | 8 => 90 | 9 => 114 | 10 => 106 | 11 => 122 | _ => 134
private def t39 : Rate := .node f44 .dead .dead
private def t40 : Rate := .node f43 t39 .dead
private def t41 : Rate := .node f42 .dead t40
private def t42 : Rate := .node f41 t41 .dead
private def t43 : Rate := .node f40 t42 .dead
private def f45 : Price := fun i => match i with
  | 0 => 56 | 1 => 56 | 2 => 56 | 3 => 48 | 4 => 64 | 5 => 48 | 6 => 72 | 7 => 64 | 8 => 80 | 9 => 92 | 10 => 108 | 11 => 124 | _ => 148
private def f46 : Price := fun i => match i with
  | 0 => 54 | 1 => 54 | 2 => 54 | 3 => 46 | 4 => 62 | 5 => 46 | 6 => 65 | 7 => 62 | 8 => 78 | 9 => 90 | 10 => 106 | 11 => 122 | _ => 137
private def f47 : Price := fun i => match i with
  | 0 => 98 | 1 => 98 | 2 => 98 | 3 => 98 | 4 => 98 | 5 => 90 | 6 => 92 | 7 => 90 | 8 => 92 | 9 => 106 | 10 => 108 | 11 => 124 | _ => 136
private def f48 : Price := fun i => match i with
  | 0 => 91 | 1 => 91 | 2 => 91 | 3 => 91 | 4 => 91 | 5 => 86 | 6 => 83 | 7 => 86 | 8 => 83 | 9 => 102 | 10 => 99 | 11 => 115 | _ => 127
private def f49 : Price := fun i => match i with
  | 0 => 90 | 1 => 90 | 2 => 90 | 3 => 90 | 4 => 90 | 5 => 90 | 6 => 82 | 7 => 98 | 8 => 82 | 9 => 106 | 10 => 98 | 11 => 114 | _ => 126
private def f50 : Price := fun i => match i with
  | 0 => 89 | 1 => 89 | 2 => 89 | 3 => 89 | 4 => 89 | 5 => 89 | 6 => 81 | 7 => 97 | 8 => 81 | 9 => 105 | 10 => 97 | 11 => 113 | _ => 125
private def f51 : Price := fun i => match i with
  | 0 => 88 | 1 => 88 | 2 => 88 | 3 => 88 | 4 => 88 | 5 => 88 | 6 => 80 | 7 => 96 | 8 => 80 | 9 => 104 | 10 => 96 | 11 => 112 | _ => 124
private def f52 : Price := fun i => match i with
  | 0 => 87 | 1 => 87 | 2 => 87 | 3 => 87 | 4 => 87 | 5 => 87 | 6 => 79 | 7 => 95 | 8 => 79 | 9 => 103 | 10 => 95 | 11 => 111 | _ => 123
private def f53 : Price := fun i => match i with
  | 0 => 86 | 1 => 86 | 2 => 86 | 3 => 86 | 4 => 86 | 5 => 86 | 6 => 78 | 7 => 94 | 8 => 78 | 9 => 102 | 10 => 94 | 11 => 110 | _ => 122
private def t44 : Rate := .node f53 .dead .dead
private def t45 : Rate := .node f52 t44 .dead
private def t46 : Rate := .node f51 t45 .dead
private def t47 : Rate := .node f50 t46 .dead
private def t48 : Rate := .node f49 .dead t47
private def t49 : Rate := .node f48 t48 .dead
private def t50 : Rate := .node f47 t49 .dead
private def t51 : Rate := .node f14 .dead .dead
private def t52 : Rate := .node f46 t50 t51
private def t53 : Rate := .node f45 .dead t52
private def t54 : Rate := .node f39 t43 t53
private def t55 : Rate := .node f38 .dead t54
private def t56 : Rate := .node f10 .dead .dead
private def t57 : Rate := .node f37 t55 t56
private def t58 : Rate := .node f36 .dead t57
private def t59 : Rate := .node f35 .dead t58
private def t60 : Rate := .node f34 t38 t59
private def t61 : Rate := .node f33 t60 .dead
private def f54 : Price := fun i => match i with
  | 0 => 37 | 1 => 37 | 2 => 29 | 3 => 45 | 4 => 29 | 5 => 53 | 6 => 45 | 7 => 61 | 8 => 73 | 9 => 89 | 10 => 96 | 11 => 96 | _ => 96
private def f55 : Price := fun i => match i with
  | 0 => 84 | 1 => 84 | 2 => 84 | 3 => 84 | 4 => 76 | 5 => 92 | 6 => 76 | 7 => 100 | 8 => 92 | 9 => 108 | 10 => 120 | 11 => 136 | _ => 152
private def f56 : Price := fun i => match i with
  | 0 => 80 | 1 => 80 | 2 => 80 | 3 => 80 | 4 => 72 | 5 => 88 | 6 => 72 | 7 => 96 | 8 => 88 | 9 => 104 | 10 => 116 | 11 => 132 | _ => 148
private def f57 : Price := fun i => match i with
  | 0 => 86 | 1 => 86 | 2 => 86 | 3 => 86 | 4 => 78 | 5 => 94 | 6 => 78 | 7 => 100 | 8 => 94 | 9 => 110 | 10 => 122 | 11 => 138 | _ => 150
private def t62 : Rate := .node f57 .dead .dead
private def t63 : Rate := .node f56 t62 .dead
private def f58 : Price := fun i => match i with
  | 0 => 83 | 1 => 83 | 2 => 83 | 3 => 83 | 4 => 75 | 5 => 91 | 6 => 75 | 7 => 99 | 8 => 91 | 9 => 107 | 10 => 119 | 11 => 135 | _ => 151
private def f59 : Price := fun i => match i with
  | 0 => 82 | 1 => 82 | 2 => 82 | 3 => 82 | 4 => 74 | 5 => 90 | 6 => 74 | 7 => 98 | 8 => 90 | 9 => 106 | 10 => 118 | 11 => 134 | _ => 150
private def f60 : Price := fun i => match i with
  | 0 => 81 | 1 => 81 | 2 => 81 | 3 => 81 | 4 => 73 | 5 => 89 | 6 => 73 | 7 => 97 | 8 => 89 | 9 => 105 | 10 => 117 | 11 => 133 | _ => 149
private def t64 : Rate := .node f56 .dead .dead
private def t65 : Rate := .node f60 t64 .dead
private def t66 : Rate := .node f59 t65 .dead
private def t67 : Rate := .node f58 t66 .dead
private def t68 : Rate := .node f55 t63 t67
private def f61 : Price := fun i => match i with
  | 0 => 36 | 1 => 36 | 2 => 28 | 3 => 44 | 4 => 28 | 5 => 52 | 6 => 44 | 7 => 60 | 8 => 72 | 9 => 88 | 10 => 104 | 11 => 128 | _ => 146
private def f62 : Price := fun i => match i with
  | 0 => 35 | 1 => 35 | 2 => 27 | 3 => 43 | 4 => 27 | 5 => 51 | 6 => 43 | 7 => 59 | 8 => 71 | 9 => 87 | 10 => 103 | 11 => 127 | _ => 144
private def f63 : Price := fun i => match i with
  | 0 => 60 | 1 => 60 | 2 => 60 | 3 => 52 | 4 => 68 | 5 => 52 | 6 => 76 | 7 => 68 | 8 => 84 | 9 => 96 | 10 => 112 | 11 => 128 | _ => 150
private def f64 : Price := fun i => match i with
  | 0 => 59 | 1 => 59 | 2 => 59 | 3 => 51 | 4 => 67 | 5 => 51 | 6 => 69 | 7 => 67 | 8 => 83 | 9 => 95 | 10 => 111 | 11 => 127 | _ => 141
private def f65 : Price := fun i => match i with
  | 0 => 58 | 1 => 58 | 2 => 58 | 3 => 50 | 4 => 66 | 5 => 50 | 6 => 68 | 7 => 66 | 8 => 82 | 9 => 94 | 10 => 110 | 11 => 126 | _ => 140
private def f66 : Price := fun i => match i with
  | 0 => 57 | 1 => 57 | 2 => 57 | 3 => 49 | 4 => 65 | 5 => 49 | 6 => 67 | 7 => 65 | 8 => 81 | 9 => 93 | 10 => 109 | 11 => 125 | _ => 139
private def f67 : Price := fun i => match i with
  | 0 => 56 | 1 => 56 | 2 => 56 | 3 => 48 | 4 => 64 | 5 => 48 | 6 => 66 | 7 => 64 | 8 => 80 | 9 => 92 | 10 => 108 | 11 => 124 | _ => 138
private def f68 : Price := fun i => match i with
  | 0 => 56 | 1 => 56 | 2 => 56 | 3 => 48 | 4 => 64 | 5 => 48 | 6 => 65 | 7 => 64 | 8 => 80 | 9 => 92 | 10 => 108 | 11 => 124 | _ => 137
private def f69 : Price := fun i => match i with
  | 0 => 72 | 1 => 72 | 2 => 72 | 3 => 72 | 4 => 64 | 5 => 80 | 6 => 64 | 7 => 88 | 8 => 80 | 9 => 96 | 10 => 108 | 11 => 124 | _ => 136
private def t69 : Rate := .node f69 .dead .dead
private def t70 : Rate := .node f68 t69 .dead
private def t71 : Rate := .node f67 t70 .dead
private def t72 : Rate := .node f66 t71 .dead
private def t73 : Rate := .node f65 .dead t72
private def t74 : Rate := .node f64 t73 .dead
private def f70 : Price := fun i => match i with
  | 0 => 57 | 1 => 57 | 2 => 57 | 3 => 49 | 4 => 65 | 5 => 49 | 6 => 69 | 7 => 65 | 8 => 81 | 9 => 93 | 10 => 109 | 11 => 125 | _ => 145
private def f71 : Price := fun i => match i with
  | 0 => 84 | 1 => 84 | 2 => 84 | 3 => 84 | 4 => 76 | 5 => 90 | 6 => 76 | 7 => 90 | 8 => 92 | 9 => 106 | 10 => 120 | 11 => 134 | _ => 148
private def f72 : Price := fun i => match i with
  | 0 => 83 | 1 => 83 | 2 => 83 | 3 => 83 | 4 => 75 | 5 => 89 | 6 => 75 | 7 => 89 | 8 => 91 | 9 => 105 | 10 => 119 | 11 => 133 | _ => 147
private def f73 : Price := fun i => match i with
  | 0 => 82 | 1 => 82 | 2 => 82 | 3 => 82 | 4 => 74 | 5 => 88 | 6 => 74 | 7 => 88 | 8 => 90 | 9 => 104 | 10 => 118 | 11 => 132 | _ => 146
private def f74 : Price := fun i => match i with
  | 0 => 81 | 1 => 81 | 2 => 81 | 3 => 81 | 4 => 73 | 5 => 87 | 6 => 73 | 7 => 87 | 8 => 89 | 9 => 103 | 10 => 117 | 11 => 131 | _ => 145
private def f75 : Price := fun i => match i with
  | 0 => 94 | 1 => 94 | 2 => 94 | 3 => 94 | 4 => 94 | 5 => 86 | 6 => 100 | 7 => 86 | 8 => 100 | 9 => 102 | 10 => 116 | 11 => 130 | _ => 144
private def t75 : Rate := .node f75 .dead .dead
private def f76 : Price := fun i => match i with
  | 0 => 80 | 1 => 80 | 2 => 80 | 3 => 80 | 4 => 72 | 5 => 88 | 6 => 72 | 7 => 94 | 8 => 88 | 9 => 104 | 10 => 116 | 11 => 132 | _ => 144
private def t76 : Rate := .node f76 .dead .dead
private def t77 : Rate := .node f74 t75 t76
private def t78 : Rate := .node f73 .dead t77
private def t79 : Rate := .node f72 t78 .dead
private def t80 : Rate := .node f71 t79 .dead
private def t81 : Rate := .node f70 t80 .dead
private def t82 : Rate := .node f63 t74 t81
private def t83 : Rate := .node f17 .dead .dead
private def t84 : Rate := .node f62 t82 t83
private def t85 : Rate := .node f61 .dead t84
private def t86 : Rate := .node f54 t68 t85
private def t87 : Rate := .node f33 t61 t86
private def f77 : Price := fun i => match i with
  | 0 => 37 | 1 => 37 | 2 => 29 | 3 => 45 | 4 => 29 | 5 => 53 | 6 => 45 | 7 => 61 | 8 => 73 | 9 => 89 | 10 => 105 | 11 => 129 | _ => 146
private def f78 : Price := fun i => match i with
  | 0 => 64 | 1 => 64 | 2 => 64 | 3 => 56 | 4 => 72 | 5 => 56 | 6 => 80 | 7 => 72 | 8 => 88 | 9 => 100 | 10 => 116 | 11 => 132 | _ => 156
private def t88 : Rate := .node f78 .dead .dead
private def f79 : Price := fun i => match i with
  | 0 => 59 | 1 => 59 | 2 => 59 | 3 => 51 | 4 => 66 | 5 => 51 | 6 => 66 | 7 => 67 | 8 => 82 | 9 => 95 | 10 => 110 | 11 => 126 | _ => 142
private def f80 : Price := fun i => match i with
  | 0 => 58 | 1 => 58 | 2 => 58 | 3 => 50 | 4 => 66 | 5 => 50 | 6 => 74 | 7 => 66 | 8 => 82 | 9 => 94 | 10 => 110 | 11 => 126 | _ => 150
private def t89 : Rate := .node f80 .dead .dead
private def t90 : Rate := .node f79 .dead t89
private def t91 : Rate := .node f78 t88 t90
private def t92 : Rate := .node f61 t91 .dead
private def f81 : Price := fun i => match i with
  | 0 => 35 | 1 => 35 | 2 => 27 | 3 => 43 | 4 => 27 | 5 => 51 | 6 => 43 | 7 => 59 | 8 => 71 | 9 => 87 | 10 => 103 | 11 => 127 | _ => 145
private def f82 : Price := fun i => match i with
  | 0 => 78 | 1 => 78 | 2 => 78 | 3 => 78 | 4 => 70 | 5 => 86 | 6 => 70 | 7 => 94 | 8 => 86 | 9 => 102 | 10 => 114 | 11 => 130 | _ => 146
private def f83 : Price := fun i => match i with
  | 0 => 84 | 1 => 84 | 2 => 84 | 3 => 84 | 4 => 76 | 5 => 92 | 6 => 76 | 7 => 98 | 8 => 92 | 9 => 108 | 10 => 120 | 11 => 136 | _ => 148
private def f84 : Price := fun i => match i with
  | 0 => 83 | 1 => 83 | 2 => 83 | 3 => 83 | 4 => 75 | 5 => 91 | 6 => 75 | 7 => 97 | 8 => 91 | 9 => 107 | 10 => 119 | 11 => 135 | _ => 147
private def f85 : Price := fun i => match i with
  | 0 => 82 | 1 => 82 | 2 => 82 | 3 => 82 | 4 => 74 | 5 => 90 | 6 => 74 | 7 => 96 | 8 => 90 | 9 => 106 | 10 => 118 | 11 => 134 | _ => 146
private def f86 : Price := fun i => match i with
  | 0 => 81 | 1 => 81 | 2 => 81 | 3 => 81 | 4 => 73 | 5 => 89 | 6 => 73 | 7 => 95 | 8 => 89 | 9 => 105 | 10 => 117 | 11 => 133 | _ => 145
private def f87 : Price := fun i => match i with
  | 0 => 76 | 1 => 76 | 2 => 76 | 3 => 76 | 4 => 68 | 5 => 84 | 6 => 68 | 7 => 90 | 8 => 84 | 9 => 100 | 10 => 112 | 11 => 128 | _ => 140
private def t93 : Rate := .node f87 .dead .dead
private def t94 : Rate := .node f76 .dead t93
private def t95 : Rate := .node f86 .dead t94
private def t96 : Rate := .node f85 .dead t95
private def t97 : Rate := .node f84 t96 .dead
private def t98 : Rate := .node f83 .dead t97
private def t99 : Rate := .node f82 t98 .dead
private def t100 : Rate := .node f59 t99 .dead
private def f88 : Price := fun i => match i with
  | 0 => 58 | 1 => 58 | 2 => 58 | 3 => 50 | 4 => 66 | 5 => 50 | 6 => 69 | 7 => 66 | 8 => 82 | 9 => 94 | 10 => 110 | 11 => 126 | _ => 142
private def f89 : Price := fun i => match i with
  | 0 => 75 | 1 => 75 | 2 => 75 | 3 => 75 | 4 => 67 | 5 => 83 | 6 => 67 | 7 => 91 | 8 => 83 | 9 => 99 | 10 => 111 | 11 => 127 | _ => 139
private def f90 : Price := fun i => match i with
  | 0 => 74 | 1 => 74 | 2 => 74 | 3 => 74 | 4 => 66 | 5 => 82 | 6 => 66 | 7 => 90 | 8 => 82 | 9 => 98 | 10 => 110 | 11 => 126 | _ => 138
private def f91 : Price := fun i => match i with
  | 0 => 73 | 1 => 73 | 2 => 73 | 3 => 73 | 4 => 65 | 5 => 81 | 6 => 65 | 7 => 89 | 8 => 81 | 9 => 97 | 10 => 109 | 11 => 125 | _ => 137
private def f92 : Price := fun i => match i with
  | 0 => 71 | 1 => 71 | 2 => 71 | 3 => 71 | 4 => 63 | 5 => 79 | 6 => 63 | 7 => 87 | 8 => 79 | 9 => 95 | 10 => 107 | 11 => 123 | _ => 135
private def f93 : Price := fun i => match i with
  | 0 => 70 | 1 => 70 | 2 => 70 | 3 => 70 | 4 => 62 | 5 => 78 | 6 => 62 | 7 => 86 | 8 => 78 | 9 => 94 | 10 => 106 | 11 => 122 | _ => 134
private def t101 : Rate := .node f93 .dead .dead
private def t102 : Rate := .node f92 t101 .dead
private def t103 : Rate := .node f69 t102 .dead
private def t104 : Rate := .node f91 t103 .dead
private def t105 : Rate := .node f90 .dead t104
private def t106 : Rate := .node f89 t105 .dead
private def t107 : Rate := .node f83 t106 .dead
private def t108 : Rate := .node f88 t107 t56
private def t109 : Rate := .node f36 .dead t108
private def t110 : Rate := .node f81 t100 t109
private def t111 : Rate := .node f61 t92 t110
private def t112 : Rate := .node f19 .dead .dead
private def t113 : Rate := .node f77 t111 t112
private def t114 : Rate := .node f33 .dead t113
private def t115 : Rate := .node f32 t87 t114
private def t116 : Rate := .node f3 t37 t115
private def f94 : Price := fun i => match i with
  | 0 => 57 | 1 => 57 | 2 => 57 | 3 => 49 | 4 => 65 | 5 => 49 | 6 => 67 | 7 => 65 | 8 => 81 | 9 => 93 | 10 => 109 | 11 => 125 | _ => 143
private def f95 : Price := fun i => match i with
  | 0 => 56 | 1 => 56 | 2 => 56 | 3 => 48 | 4 => 64 | 5 => 48 | 6 => 66 | 7 => 64 | 8 => 80 | 9 => 92 | 10 => 108 | 11 => 124 | _ => 142
private def f96 : Price := fun i => match i with
  | 0 => 56 | 1 => 56 | 2 => 56 | 3 => 48 | 4 => 62 | 5 => 48 | 6 => 62 | 7 => 64 | 8 => 78 | 9 => 92 | 10 => 96 | 11 => 96 | _ => 96
private def t117 : Rate := .node f96 .dead .dead
private def t118 : Rate := .node f95 t117 .dead
private def t119 : Rate := .node f94 t118 .dead
private def f97 : Price := fun i => match i with
  | 0 => 56 | 1 => 56 | 2 => 56 | 3 => 48 | 4 => 64 | 5 => 48 | 6 => 72 | 7 => 64 | 8 => 80 | 9 => 92 | 10 => 108 | 11 => 124 | _ => 145
private def f98 : Price := fun i => match i with
  | 0 => 64 | 1 => 64 | 2 => 64 | 3 => 56 | 4 => 72 | 5 => 56 | 6 => 77 | 7 => 72 | 8 => 88 | 9 => 95 | 10 => 111 | 11 => 123 | _ => 139
private def f99 : Price := fun i => match i with
  | 0 => 84 | 1 => 84 | 2 => 84 | 3 => 84 | 4 => 76 | 5 => 78 | 6 => 76 | 7 => 78 | 8 => 92 | 9 => 94 | 10 => 110 | 11 => 122 | _ => 138
private def f100 : Price := fun i => match i with
  | 0 => 78 | 1 => 78 | 2 => 78 | 3 => 78 | 4 => 76 | 5 => 70 | 6 => 76 | 7 => 70 | 8 => 92 | 9 => 78 | 10 => 102 | 11 => 86 | _ => 110
private def t120 : Rate := .node f100 .dead .dead
private def t121 : Rate := .node f99 t120 .dead
private def t122 : Rate := .node f98 t121 .dead
private def f101 : Price := fun i => match i with
  | 0 => 62 | 1 => 62 | 2 => 62 | 3 => 54 | 4 => 70 | 5 => 54 | 6 => 76 | 7 => 70 | 8 => 86 | 9 => 98 | 10 => 114 | 11 => 126 | _ => 142
private def t123 : Rate := .node f101 .dead .dead
private def t124 : Rate := .node f23 t122 t123
private def t125 : Rate := .node f97 .dead t124
private def t126 : Rate := .node f80 t119 t125
private def t127 : Rate := .node f2 t116 t126
private def f102 : Price := fun i => match i with
  | 0 => 41 | 1 => 41 | 2 => 33 | 3 => 49 | 4 => 33 | 5 => 57 | 6 => 49 | 7 => 65 | 8 => 77 | 9 => 93 | 10 => 109 | 11 => 133 | _ => 151
private def f103 : Price := fun i => match i with
  | 0 => 39 | 1 => 39 | 2 => 31 | 3 => 47 | 4 => 31 | 5 => 55 | 6 => 47 | 7 => 63 | 8 => 75 | 9 => 91 | 10 => 107 | 11 => 131 | _ => 149
private def t128 : Rate := .node f33 .dead .dead
private def f104 : Price := fun i => match i with
  | 0 => 37 | 1 => 37 | 2 => 29 | 3 => 45 | 4 => 29 | 5 => 53 | 6 => 45 | 7 => 61 | 8 => 73 | 9 => 89 | 10 => 105 | 11 => 129 | _ => 147
private def f105 : Price := fun i => match i with
  | 0 => 66 | 1 => 66 | 2 => 66 | 3 => 58 | 4 => 74 | 5 => 58 | 6 => 80 | 7 => 74 | 8 => 90 | 9 => 102 | 10 => 118 | 11 => 134 | _ => 152
private def f106 : Price := fun i => match i with
  | 0 => 66 | 1 => 66 | 2 => 66 | 3 => 58 | 4 => 74 | 5 => 58 | 6 => 79 | 7 => 74 | 8 => 90 | 9 => 102 | 10 => 118 | 11 => 134 | _ => 151
private def f107 : Price := fun i => match i with
  | 0 => 85 | 1 => 85 | 2 => 85 | 3 => 85 | 4 => 77 | 5 => 93 | 6 => 77 | 7 => 99 | 8 => 93 | 9 => 109 | 10 => 121 | 11 => 137 | _ => 149
private def f108 : Price := fun i => match i with
  | 0 => 80 | 1 => 80 | 2 => 80 | 3 => 80 | 4 => 72 | 5 => 88 | 6 => 72 | 7 => 91 | 8 => 88 | 9 => 104 | 10 => 109 | 11 => 125 | _ => 137
private def f109 : Price := fun i => match i with
  | 0 => 90 | 1 => 90 | 2 => 90 | 3 => 90 | 4 => 90 | 5 => 88 | 6 => 82 | 7 => 88 | 8 => 82 | 9 => 104 | 10 => 90 | 11 => 114 | _ => 98
private def t129 : Rate := .node f109 .dead .dead
private def t130 : Rate := .node f47 .dead t129
private def t131 : Rate := .node f108 .dead t130
private def t132 : Rate := .node f85 .dead t131
private def t133 : Rate := .node f84 t132 .dead
private def t134 : Rate := .node f83 .dead t133
private def t135 : Rate := .node f107 .dead t134
private def t136 : Rate := .node f57 t62 t135
private def t137 : Rate := .node f106 t136 .dead
private def f110 : Price := fun i => match i with
  | 0 => 61 | 1 => 61 | 2 => 61 | 3 => 53 | 4 => 69 | 5 => 53 | 6 => 77 | 7 => 69 | 8 => 85 | 9 => 97 | 10 => 113 | 11 => 129 | _ => 151
private def f111 : Price := fun i => match i with
  | 0 => 57 | 1 => 57 | 2 => 57 | 3 => 49 | 4 => 65 | 5 => 49 | 6 => 69 | 7 => 65 | 8 => 81 | 9 => 93 | 10 => 109 | 11 => 120 | _ => 136
private def f112 : Price := fun i => match i with
  | 0 => 98 | 1 => 98 | 2 => 98 | 3 => 98 | 4 => 98 | 5 => 90 | 6 => 104 | 7 => 90 | 8 => 104 | 9 => 106 | 10 => 120 | 11 => 134 | _ => 148
private def f113 : Price := fun i => match i with
  | 0 => 97 | 1 => 97 | 2 => 97 | 3 => 97 | 4 => 97 | 5 => 89 | 6 => 103 | 7 => 89 | 8 => 103 | 9 => 105 | 10 => 119 | 11 => 133 | _ => 147
private def f114 : Price := fun i => match i with
  | 0 => 96 | 1 => 96 | 2 => 96 | 3 => 96 | 4 => 96 | 5 => 88 | 6 => 102 | 7 => 88 | 8 => 102 | 9 => 104 | 10 => 118 | 11 => 132 | _ => 146
private def f115 : Price := fun i => match i with
  | 0 => 95 | 1 => 95 | 2 => 95 | 3 => 95 | 4 => 95 | 5 => 87 | 6 => 101 | 7 => 87 | 8 => 101 | 9 => 103 | 10 => 117 | 11 => 131 | _ => 145
private def t138 : Rate := .node f75 t75 .dead
private def t139 : Rate := .node f115 t138 .dead
private def t140 : Rate := .node f114 .dead t139
private def t141 : Rate := .node f113 t140 .dead
private def f116 : Price := fun i => match i with
  | 0 => 88 | 1 => 88 | 2 => 88 | 3 => 88 | 4 => 88 | 5 => 80 | 6 => 86 | 7 => 80 | 8 => 86 | 9 => 86 | 10 => 86 | 11 => 86 | _ => 86
private def f117 : Price := fun i => match i with
  | 0 => 100 | 1 => 100 | 2 => 100 | 3 => 100 | 4 => 100 | 5 => 92 | 6 => 98 | 7 => 92 | 8 => 98 | 9 => 108 | 10 => 114 | 11 => 128 | _ => 142
private def f118 : Price := fun i => match i with
  | 0 => 100 | 1 => 100 | 2 => 100 | 3 => 100 | 4 => 100 | 5 => 92 | 6 => 97 | 7 => 92 | 8 => 97 | 9 => 108 | 10 => 113 | 11 => 127 | _ => 141
private def f119 : Price := fun i => match i with
  | 0 => 104 | 1 => 104 | 2 => 104 | 3 => 104 | 4 => 104 | 5 => 104 | 6 => 96 | 7 => 110 | 8 => 96 | 9 => 110 | 10 => 112 | 11 => 126 | _ => 140
private def f120 : Price := fun i => match i with
  | 0 => 103 | 1 => 103 | 2 => 103 | 3 => 103 | 4 => 103 | 5 => 103 | 6 => 95 | 7 => 109 | 8 => 95 | 9 => 109 | 10 => 111 | 11 => 125 | _ => 139
private def f121 : Price := fun i => match i with
  | 0 => 102 | 1 => 102 | 2 => 102 | 3 => 102 | 4 => 102 | 5 => 102 | 6 => 94 | 7 => 108 | 8 => 94 | 9 => 108 | 10 => 110 | 11 => 124 | _ => 138
private def t142 : Rate := .node f121 .dead .dead
private def t143 : Rate := .node f120 t142 .dead
private def t144 : Rate := .node f119 .dead t143
private def t145 : Rate := .node f118 t144 .dead
private def t146 : Rate := .node f117 t145 .dead
private def t147 : Rate := .node f116 t146 .dead
private def t148 : Rate := .node f112 t141 t147
private def t149 : Rate := .node f111 t148 .dead
private def t150 : Rate := .node f63 .dead t149
private def t151 : Rate := .node f110 .dead t150
private def t152 : Rate := .node f105 t137 t151
private def f122 : Price := fun i => match i with
  | 0 => 34 | 1 => 34 | 2 => 26 | 3 => 42 | 4 => 26 | 5 => 50 | 6 => 42 | 7 => 58 | 8 => 70 | 9 => 86 | 10 => 102 | 11 => 126 | _ => 144
private def t153 : Rate := .node f122 .dead .dead
private def f123 : Price := fun i => match i with
  | 0 => 33 | 1 => 33 | 2 => 25 | 3 => 41 | 4 => 25 | 5 => 49 | 6 => 41 | 7 => 57 | 8 => 69 | 9 => 85 | 10 => 101 | 11 => 125 | _ => 143
private def f124 : Price := fun i => match i with
  | 0 => 76 | 1 => 76 | 2 => 76 | 3 => 76 | 4 => 68 | 5 => 84 | 6 => 68 | 7 => 92 | 8 => 84 | 9 => 100 | 10 => 112 | 11 => 128 | _ => 144
private def t154 : Rate := .node f86 t76 .dead
private def t155 : Rate := .node f85 .dead t154
private def t156 : Rate := .node f124 t155 .dead
private def t157 : Rate := .node f56 t156 .dead
private def f125 : Price := fun i => match i with
  | 0 => 60 | 1 => 60 | 2 => 60 | 3 => 52 | 4 => 68 | 5 => 52 | 6 => 71 | 7 => 68 | 8 => 84 | 9 => 96 | 10 => 112 | 11 => 128 | _ => 147
private def f126 : Price := fun i => match i with
  | 0 => 69 | 1 => 69 | 2 => 69 | 3 => 69 | 4 => 61 | 5 => 77 | 6 => 61 | 7 => 85 | 8 => 77 | 9 => 93 | 10 => 105 | 11 => 121 | _ => 133
private def f127 : Price := fun i => match i with
  | 0 => 68 | 1 => 68 | 2 => 68 | 3 => 68 | 4 => 60 | 5 => 76 | 6 => 60 | 7 => 84 | 8 => 76 | 9 => 92 | 10 => 104 | 11 => 120 | _ => 132
private def t158 : Rate := .node f127 .dead .dead
private def t159 : Rate := .node f126 t158 .dead
private def t160 : Rate := .node f93 t159 .dead
private def t161 : Rate := .node f92 t160 .dead
private def t162 : Rate := .node f69 .dead t161
private def t163 : Rate := .node f91 t162 .dead
private def t164 : Rate := .node f85 t163 .dead
private def t165 : Rate := .node f12 .dead .dead
private def t166 : Rate := .node f125 t164 t165
private def t167 : Rate := .node f38 .dead t166
private def t168 : Rate := .node f123 t157 t167
private def t169 : Rate := .node f122 t153 t168
private def t170 : Rate := .node f62 t169 t2
private def t171 : Rate := .node f61 .dead t170
private def t172 : Rate := .node f104 t152 t171
private def t173 : Rate := .node f33 t128 t172
private def t174 : Rate := .node f103 t173 .dead
private def f128 : Price := fun i => match i with
  | 0 => 86 | 1 => 86 | 2 => 86 | 3 => 86 | 4 => 78 | 5 => 94 | 6 => 78 | 7 => 96 | 8 => 94 | 9 => 110 | 10 => 122 | 11 => 138 | _ => 154
private def f129 : Price := fun i => match i with
  | 0 => 82 | 1 => 82 | 2 => 82 | 3 => 82 | 4 => 74 | 5 => 90 | 6 => 74 | 7 => 95 | 8 => 90 | 9 => 106 | 10 => 118 | 11 => 134 | _ => 150
private def f130 : Price := fun i => match i with
  | 0 => 84 | 1 => 84 | 2 => 84 | 3 => 84 | 4 => 76 | 5 => 92 | 6 => 76 | 7 => 94 | 8 => 92 | 9 => 108 | 10 => 120 | 11 => 136 | _ => 152
private def f131 : Price := fun i => match i with
  | 0 => 84 | 1 => 84 | 2 => 84 | 3 => 84 | 4 => 76 | 5 => 92 | 6 => 76 | 7 => 94 | 8 => 92 | 9 => 108 | 10 => 120 | 11 => 136 | _ => 148
private def t175 : Rate := .node f131 .dead .dead
private def f132 : Price := fun i => match i with
  | 0 => 83 | 1 => 83 | 2 => 83 | 3 => 83 | 4 => 75 | 5 => 91 | 6 => 75 | 7 => 93 | 8 => 91 | 9 => 107 | 10 => 119 | 11 => 135 | _ => 151
private def f133 : Price := fun i => match i with
  | 0 => 86 | 1 => 86 | 2 => 86 | 3 => 86 | 4 => 78 | 5 => 92 | 6 => 78 | 7 => 92 | 8 => 94 | 9 => 108 | 10 => 122 | 11 => 136 | _ => 150
private def f134 : Price := fun i => match i with
  | 0 => 85 | 1 => 85 | 2 => 85 | 3 => 85 | 4 => 77 | 5 => 91 | 6 => 77 | 7 => 91 | 8 => 93 | 9 => 107 | 10 => 121 | 11 => 135 | _ => 149
private def f135 : Price := fun i => match i with
  | 0 => 80 | 1 => 80 | 2 => 80 | 3 => 80 | 4 => 72 | 5 => 78 | 6 => 72 | 7 => 78 | 8 => 86 | 9 => 86 | 10 => 86 | 11 => 86 | _ => 86
private def t176 : Rate := .node f117 .dead .dead
private def f136 : Price := fun i => match i with
  | 0 => 88 | 1 => 88 | 2 => 88 | 3 => 88 | 4 => 88 | 5 => 82 | 6 => 80 | 7 => 80 | 8 => 80 | 9 => 80 | 10 => 80 | 11 => 80 | _ => 80
private def t177 : Rate := .node f136 .dead .dead
private def t178 : Rate := .node f117 t176 t177
private def t179 : Rate := .node f135 t178 .dead
private def t180 : Rate := .node f71 .dead t179
private def t181 : Rate := .node f134 .dead t180
private def t182 : Rate := .node f133 .dead t181
private def f137 : Price := fun i => match i with
  | 0 => 75 | 1 => 75 | 2 => 75 | 3 => 75 | 4 => 67 | 5 => 83 | 6 => 67 | 7 => 85 | 8 => 83 | 9 => 99 | 10 => 111 | 11 => 127 | _ => 143
private def f138 : Price := fun i => match i with
  | 0 => 72 | 1 => 72 | 2 => 72 | 3 => 72 | 4 => 64 | 5 => 78 | 6 => 64 | 7 => 78 | 8 => 80 | 9 => 94 | 10 => 108 | 11 => 112 | _ => 112
private def t183 : Rate := .node f138 .dead .dead
private def t184 : Rate := .node f40 .dead t183
private def t185 : Rate := .node f137 .dead t184
private def t186 : Rate := .node f56 .dead t185
private def t187 : Rate := .node f60 t186 .dead
private def t188 : Rate := .node f59 .dead t187
private def t189 : Rate := .node f132 t182 t188
private def t190 : Rate := .node f130 t175 t189
private def t191 : Rate := .node f129 t190 .dead
private def f139 : Price := fun i => match i with
  | 0 => 85 | 1 => 85 | 2 => 85 | 3 => 85 | 4 => 77 | 5 => 92 | 6 => 77 | 7 => 92 | 8 => 93 | 9 => 108 | 10 => 121 | 11 => 135 | _ => 149
private def f140 : Price := fun i => match i with
  | 0 => 84 | 1 => 84 | 2 => 84 | 3 => 84 | 4 => 76 | 5 => 92 | 6 => 76 | 7 => 98 | 8 => 92 | 9 => 108 | 10 => 120 | 11 => 134 | _ => 148
private def f141 : Price := fun i => match i with
  | 0 => 83 | 1 => 83 | 2 => 83 | 3 => 83 | 4 => 75 | 5 => 91 | 6 => 75 | 7 => 97 | 8 => 91 | 9 => 107 | 10 => 119 | 11 => 133 | _ => 147
private def f142 : Price := fun i => match i with
  | 0 => 82 | 1 => 82 | 2 => 82 | 3 => 82 | 4 => 74 | 5 => 90 | 6 => 74 | 7 => 96 | 8 => 90 | 9 => 106 | 10 => 118 | 11 => 132 | _ => 146
private def t192 : Rate := .node f142 .dead .dead
private def t193 : Rate := .node f141 t192 .dead
private def f143 : Price := fun i => match i with
  | 0 => 83 | 1 => 83 | 2 => 83 | 3 => 83 | 4 => 75 | 5 => 88 | 6 => 75 | 7 => 88 | 8 => 91 | 9 => 104 | 10 => 116 | 11 => 130 | _ => 144
private def t194 : Rate := .node f82 .dead .dead
private def t195 : Rate := .node f59 .dead t194
private def t196 : Rate := .node f143 .dead t195
private def t197 : Rate := .node f140 t193 t196
private def t198 : Rate := .node f55 .dead t64
private def t199 : Rate := .node f139 t197 t198
private def t200 : Rate := .node f128 t191 t199
private def f144 : Price := fun i => match i with
  | 0 => 65 | 1 => 65 | 2 => 65 | 3 => 57 | 4 => 71 | 5 => 57 | 6 => 71 | 7 => 73 | 8 => 87 | 9 => 101 | 10 => 115 | 11 => 131 | _ => 143
private def f145 : Price := fun i => match i with
  | 0 => 64 | 1 => 64 | 2 => 64 | 3 => 56 | 4 => 70 | 5 => 56 | 6 => 70 | 7 => 72 | 8 => 86 | 9 => 100 | 10 => 114 | 11 => 130 | _ => 142
private def f146 : Price := fun i => match i with
  | 0 => 64 | 1 => 64 | 2 => 64 | 3 => 56 | 4 => 66 | 5 => 56 | 6 => 66 | 7 => 72 | 8 => 82 | 9 => 98 | 10 => 110 | 11 => 126 | _ => 138
private def t201 : Rate := .node f146 .dead .dead
private def f147 : Price := fun i => match i with
  | 0 => 63 | 1 => 63 | 2 => 63 | 3 => 55 | 4 => 69 | 5 => 55 | 6 => 69 | 7 => 71 | 8 => 85 | 9 => 99 | 10 => 113 | 11 => 129 | _ => 141
private def f148 : Price := fun i => match i with
  | 0 => 62 | 1 => 62 | 2 => 62 | 3 => 54 | 4 => 68 | 5 => 54 | 6 => 68 | 7 => 70 | 8 => 84 | 9 => 98 | 10 => 112 | 11 => 128 | _ => 140
private def f149 : Price := fun i => match i with
  | 0 => 62 | 1 => 62 | 2 => 62 | 3 => 54 | 4 => 67 | 5 => 54 | 6 => 67 | 7 => 70 | 8 => 83 | 9 => 98 | 10 => 111 | 11 => 127 | _ => 139
private def t202 : Rate := .node f90 .dead .dead
private def f150 : Price := fun i => match i with
  | 0 => 68 | 1 => 68 | 2 => 68 | 3 => 68 | 4 => 60 | 5 => 76 | 6 => 60 | 7 => 84 | 8 => 76 | 9 => 92 | 10 => 97 | 11 => 113 | _ => 125
private def f151 : Price := fun i => match i with
  | 0 => 78 | 1 => 78 | 2 => 78 | 3 => 78 | 4 => 78 | 5 => 78 | 6 => 70 | 7 => 86 | 8 => 70 | 9 => 94 | 10 => 78 | 11 => 102 | _ => 86
private def t203 : Rate := .node f151 .dead .dead
private def t204 : Rate := .node f51 .dead t203
private def t205 : Rate := .node f150 .dead t204
private def t206 : Rate := .node f93 .dead t205
private def t207 : Rate := .node f92 t206 .dead
private def t208 : Rate := .node f69 .dead t207
private def t209 : Rate := .node f91 .dead t208
private def t210 : Rate := .node f90 t202 t209
private def t211 : Rate := .node f149 t210 .dead
private def f152 : Price := fun i => match i with
  | 0 => 54 | 1 => 54 | 2 => 54 | 3 => 46 | 4 => 62 | 5 => 46 | 6 => 62 | 7 => 62 | 8 => 78 | 9 => 90 | 10 => 106 | 11 => 116 | _ => 132
private def f153 : Price := fun i => match i with
  | 0 => 84 | 1 => 84 | 2 => 84 | 3 => 84 | 4 => 84 | 5 => 76 | 6 => 82 | 7 => 76 | 8 => 82 | 9 => 82 | 10 => 82 | 11 => 82 | _ => 82
private def t212 : Rate := .node f153 .dead .dead
private def t213 : Rate := .node f75 .dead t212
private def t214 : Rate := .node f152 t213 .dead
private def t215 : Rate := .node f67 .dead t214
private def t216 : Rate := .node f66 .dead t215
private def t217 : Rate := .node f148 t211 t216
private def t218 : Rate := .node f147 t217 .dead
private def t219 : Rate := .node f145 t201 t218
private def t220 : Rate := .node f144 t219 .dead
private def f154 : Price := fun i => match i with
  | 0 => 59 | 1 => 59 | 2 => 59 | 3 => 51 | 4 => 67 | 5 => 51 | 6 => 71 | 7 => 67 | 8 => 83 | 9 => 95 | 10 => 111 | 11 => 127 | _ => 147
private def f155 : Price := fun i => match i with
  | 0 => 82 | 1 => 82 | 2 => 82 | 3 => 82 | 4 => 82 | 5 => 74 | 6 => 82 | 7 => 74 | 8 => 82 | 9 => 82 | 10 => 82 | 11 => 82 | _ => 82
private def f156 : Price := fun i => match i with
  | 0 => 84 | 1 => 84 | 2 => 84 | 3 => 84 | 4 => 84 | 5 => 84 | 6 => 76 | 7 => 76 | 8 => 76 | 9 => 76 | 10 => 76 | 11 => 76 | _ => 76
private def t221 : Rate := .node f156 .dead .dead
private def t222 : Rate := .node f121 .dead t221
private def t223 : Rate := .node f155 t222 .dead
private def t224 : Rate := .node f75 .dead t223
private def t225 : Rate := .node f115 .dead t224
private def t226 : Rate := .node f114 .dead t225
private def f157 : Price := fun i => match i with
  | 0 => 78 | 1 => 78 | 2 => 78 | 3 => 78 | 4 => 70 | 5 => 86 | 6 => 70 | 7 => 92 | 8 => 86 | 9 => 102 | 10 => 107 | 11 => 123 | _ => 135
private def t227 : Rate := .node f157 .dead t39
private def t228 : Rate := .node f76 .dead t227
private def t229 : Rate := .node f86 t228 .dead
private def t230 : Rate := .node f85 .dead t229
private def t231 : Rate := .node f72 t226 t230
private def t232 : Rate := .node f71 .dead t231
private def t233 : Rate := .node f134 t232 .dead
private def t234 : Rate := .node f133 t233 .dead
private def t235 : Rate := .node f154 t234 .dead
private def t236 : Rate := .node f105 t220 t235
private def t237 : Rate := .node f7 .dead .dead
private def t238 : Rate := .node f104 t236 t237
private def t239 : Rate := .node f33 .dead t238
private def t240 : Rate := .node f103 t200 t239
private def t241 : Rate := .node f3 t174 t240
private def f158 : Price := fun i => match i with
  | 0 => 39 | 1 => 39 | 2 => 31 | 3 => 47 | 4 => 31 | 5 => 49 | 6 => 47 | 7 => 63 | 8 => 75 | 9 => 91 | 10 => 107 | 11 => 122 | _ => 122
private def f159 : Price := fun i => match i with
  | 0 => 38 | 1 => 38 | 2 => 30 | 3 => 46 | 4 => 30 | 5 => 49 | 6 => 46 | 7 => 62 | 8 => 74 | 9 => 90 | 10 => 106 | 11 => 123 | _ => 139
private def f160 : Price := fun i => match i with
  | 0 => 102 | 1 => 102 | 2 => 102 | 3 => 102 | 4 => 102 | 5 => 94 | 6 => 110 | 7 => 94 | 8 => 116 | 9 => 110 | 10 => 126 | 11 => 138 | _ => 154
private def t242 : Rate := .node f160 .dead .dead
private def f161 : Price := fun i => match i with
  | 0 => 81 | 1 => 81 | 2 => 81 | 3 => 81 | 4 => 74 | 5 => 73 | 6 => 74 | 7 => 73 | 8 => 90 | 9 => 89 | 10 => 105 | 11 => 117 | _ => 133
private def t243 : Rate := .node f161 .dead t27
private def t244 : Rate := .node f99 .dead t243
private def t245 : Rate := .node f159 t242 t244
private def t246 : Rate := .node f33 t245 .dead
private def f162 : Price := fun i => match i with
  | 0 => 54 | 1 => 54 | 2 => 54 | 3 => 46 | 4 => 62 | 5 => 46 | 6 => 64 | 7 => 62 | 8 => 78 | 9 => 90 | 10 => 106 | 11 => 122 | _ => 139
private def t247 : Rate := .node f25 .dead .dead
private def t248 : Rate := .node f162 .dead t247
private def t249 : Rate := .node f95 .dead t248
private def t250 : Rate := .node f158 t246 t249
private def f163 : Price := fun i => match i with
  | 0 => 39 | 1 => 39 | 2 => 31 | 3 => 47 | 4 => 31 | 5 => 55 | 6 => 47 | 7 => 63 | 8 => 75 | 9 => 91 | 10 => 107 | 11 => 131 | _ => 148
private def f164 : Price := fun i => match i with
  | 0 => 37 | 1 => 37 | 2 => 29 | 3 => 45 | 4 => 29 | 5 => 53 | 6 => 45 | 7 => 61 | 8 => 73 | 9 => 89 | 10 => 105 | 11 => 129 | _ => 145
private def f165 : Price := fun i => match i with
  | 0 => 36 | 1 => 36 | 2 => 28 | 3 => 44 | 4 => 28 | 5 => 52 | 6 => 44 | 7 => 60 | 8 => 72 | 9 => 88 | 10 => 104 | 11 => 128 | _ => 144
private def f166 : Price := fun i => match i with
  | 0 => 36 | 1 => 36 | 2 => 28 | 3 => 44 | 4 => 28 | 5 => 52 | 6 => 44 | 7 => 60 | 8 => 72 | 9 => 88 | 10 => 104 | 11 => 128 | _ => 140
private def t251 : Rate := .node f166 .dead .dead
private def f167 : Price := fun i => match i with
  | 0 => 35 | 1 => 35 | 2 => 27 | 3 => 43 | 4 => 27 | 5 => 51 | 6 => 43 | 7 => 59 | 8 => 71 | 9 => 87 | 10 => 103 | 11 => 127 | _ => 143
private def f168 : Price := fun i => match i with
  | 0 => 64 | 1 => 64 | 2 => 64 | 3 => 56 | 4 => 69 | 5 => 56 | 6 => 69 | 7 => 72 | 8 => 85 | 9 => 100 | 10 => 113 | 11 => 129 | _ => 141
private def f169 : Price := fun i => match i with
  | 0 => 76 | 1 => 76 | 2 => 76 | 3 => 76 | 4 => 68 | 5 => 84 | 6 => 68 | 7 => 92 | 8 => 84 | 9 => 100 | 10 => 112 | 11 => 128 | _ => 140
private def t252 : Rate := .node f169 .dead .dead
private def f170 : Price := fun i => match i with
  | 0 => 70 | 1 => 70 | 2 => 70 | 3 => 70 | 4 => 62 | 5 => 78 | 6 => 62 | 7 => 86 | 8 => 78 | 9 => 94 | 10 => 99 | 11 => 115 | _ => 127
private def f171 : Price := fun i => match i with
  | 0 => 80 | 1 => 80 | 2 => 80 | 3 => 80 | 4 => 80 | 5 => 80 | 6 => 72 | 7 => 88 | 8 => 72 | 9 => 96 | 10 => 80 | 11 => 104 | _ => 88
private def t253 : Rate := .node f171 .dead .dead
private def t254 : Rate := .node f49 .dead t253
private def t255 : Rate := .node f170 .dead t254
private def t256 : Rate := .node f69 .dead t255
private def t257 : Rate := .node f91 t256 .dead
private def t258 : Rate := .node f90 .dead t257
private def t259 : Rate := .node f89 .dead t258
private def t260 : Rate := .node f169 t252 t259
private def t261 : Rate := .node f168 t260 .dead
private def f172 : Price := fun i => match i with
  | 0 => 56 | 1 => 56 | 2 => 56 | 3 => 48 | 4 => 64 | 5 => 48 | 6 => 64 | 7 => 64 | 8 => 80 | 9 => 92 | 10 => 108 | 11 => 118 | _ => 134
private def f173 : Price := fun i => match i with
  | 0 => 86 | 1 => 86 | 2 => 86 | 3 => 86 | 4 => 86 | 5 => 78 | 6 => 84 | 7 => 78 | 8 => 84 | 9 => 84 | 10 => 84 | 11 => 84 | _ => 84
private def t262 : Rate := .node f173 .dead .dead
private def t263 : Rate := .node f114 .dead t262
private def t264 : Rate := .node f172 t263 .dead
private def t265 : Rate := .node f65 .dead t264
private def t266 : Rate := .node f64 .dead t265
private def t267 : Rate := .node f145 t261 t266
private def f174 : Price := fun i => match i with
  | 0 => 62 | 1 => 62 | 2 => 62 | 3 => 54 | 4 => 70 | 5 => 54 | 6 => 70 | 7 => 70 | 8 => 86 | 9 => 98 | 10 => 114 | 11 => 130 | _ => 142
private def t268 : Rate := .node f174 .dead t16
private def t269 : Rate := .node f78 .dead t268
private def t270 : Rate := .node f167 t267 t269
private def t271 : Rate := .node f165 t251 t270
private def t272 : Rate := .node f164 t271 .dead
private def f175 : Price := fun i => match i with
  | 0 => 80 | 1 => 80 | 2 => 80 | 3 => 80 | 4 => 72 | 5 => 88 | 6 => 72 | 7 => 93 | 8 => 88 | 9 => 104 | 10 => 116 | 11 => 132 | _ => 148
private def f176 : Price := fun i => match i with
  | 0 => 82 | 1 => 82 | 2 => 82 | 3 => 82 | 4 => 74 | 5 => 90 | 6 => 74 | 7 => 92 | 8 => 90 | 9 => 106 | 10 => 118 | 11 => 134 | _ => 146
private def t273 : Rate := .node f176 .dead .dead
private def f177 : Price := fun i => match i with
  | 0 => 78 | 1 => 78 | 2 => 78 | 3 => 78 | 4 => 70 | 5 => 76 | 6 => 70 | 7 => 76 | 8 => 84 | 9 => 84 | 10 => 84 | 11 => 84 | _ => 84
private def t274 : Rate := .node f119 .dead .dead
private def f178 : Price := fun i => match i with
  | 0 => 86 | 1 => 86 | 2 => 86 | 3 => 86 | 4 => 86 | 5 => 86 | 6 => 78 | 7 => 78 | 8 => 78 | 9 => 78 | 10 => 78 | 11 => 78 | _ => 78
private def t275 : Rate := .node f178 .dead .dead
private def t276 : Rate := .node f119 t274 t275
private def t277 : Rate := .node f177 t276 .dead
private def t278 : Rate := .node f73 .dead t277
private def t279 : Rate := .node f72 .dead t278
private def t280 : Rate := .node f71 .dead t279
private def f179 : Price := fun i => match i with
  | 0 => 80 | 1 => 80 | 2 => 80 | 3 => 80 | 4 => 72 | 5 => 88 | 6 => 72 | 7 => 94 | 8 => 88 | 9 => 104 | 10 => 109 | 11 => 125 | _ => 137
private def f180 : Price := fun i => match i with
  | 0 => 92 | 1 => 92 | 2 => 92 | 3 => 92 | 4 => 92 | 5 => 92 | 6 => 84 | 7 => 100 | 8 => 84 | 9 => 108 | 10 => 100 | 11 => 116 | _ => 128
private def t281 : Rate := .node f180 .dead .dead
private def t282 : Rate := .node f42 .dead t281
private def t283 : Rate := .node f179 .dead t282
private def t284 : Rate := .node f85 .dead t283
private def t285 : Rate := .node f84 t284 .dead
private def t286 : Rate := .node f83 .dead t285
private def t287 : Rate := .node f134 t280 t286
private def t288 : Rate := .node f133 t273 t287
private def t289 : Rate := .node f175 t288 .dead
private def f181 : Price := fun i => match i with
  | 0 => 83 | 1 => 83 | 2 => 83 | 3 => 83 | 4 => 75 | 5 => 90 | 6 => 75 | 7 => 90 | 8 => 91 | 9 => 106 | 10 => 119 | 11 => 133 | _ => 147
private def f182 : Price := fun i => match i with
  | 0 => 81 | 1 => 81 | 2 => 81 | 3 => 81 | 4 => 73 | 5 => 86 | 6 => 73 | 7 => 86 | 8 => 89 | 9 => 102 | 10 => 114 | 11 => 128 | _ => 142
private def t290 : Rate := .node f124 .dead .dead
private def t291 : Rate := .node f56 .dead t290
private def t292 : Rate := .node f182 .dead t291
private def t293 : Rate := .node f142 .dead t292
private def f183 : Price := fun i => match i with
  | 0 => 78 | 1 => 78 | 2 => 78 | 3 => 78 | 4 => 70 | 5 => 86 | 6 => 70 | 7 => 94 | 8 => 86 | 9 => 102 | 10 => 114 | 11 => 130 | _ => 142
private def t294 : Rate := .node f183 .dead .dead
private def t295 : Rate := .node f57 .dead t294
private def t296 : Rate := .node f181 t293 t295
private def t297 : Rate := .node f130 t289 t296
private def f184 : Price := fun i => match i with
  | 0 => 64 | 1 => 64 | 2 => 64 | 3 => 56 | 4 => 72 | 5 => 56 | 6 => 75 | 7 => 72 | 8 => 88 | 9 => 100 | 10 => 116 | 11 => 132 | _ => 151
private def f185 : Price := fun i => match i with
  | 0 => 77 | 1 => 77 | 2 => 77 | 3 => 77 | 4 => 69 | 5 => 85 | 6 => 69 | 7 => 93 | 8 => 85 | 9 => 101 | 10 => 113 | 11 => 129 | _ => 141
private def f186 : Price := fun i => match i with
  | 0 => 66 | 1 => 66 | 2 => 66 | 3 => 66 | 4 => 58 | 5 => 74 | 6 => 58 | 7 => 82 | 8 => 74 | 9 => 90 | 10 => 95 | 11 => 111 | _ => 123
private def f187 : Price := fun i => match i with
  | 0 => 76 | 1 => 76 | 2 => 76 | 3 => 76 | 4 => 76 | 5 => 76 | 6 => 68 | 7 => 84 | 8 => 68 | 9 => 92 | 10 => 76 | 11 => 100 | _ => 84
private def t298 : Rate := .node f187 .dead .dead
private def t299 : Rate := .node f53 .dead t298
private def t300 : Rate := .node f186 .dead t299
private def t301 : Rate := .node f127 .dead t300
private def t302 : Rate := .node f126 t301 .dead
private def t303 : Rate := .node f93 .dead t302
private def t304 : Rate := .node f92 .dead t303
private def t305 : Rate := .node f69 t69 t304
private def t306 : Rate := .node f91 t305 .dead
private def t307 : Rate := .node f69 .dead t158
private def t308 : Rate := .node f91 .dead t307
private def t309 : Rate := .node f90 t306 t308
private def t310 : Rate := .node f89 t309 .dead
private def t311 : Rate := .node f169 t69 t310
private def t312 : Rate := .node f185 t311 .dead
private def t313 : Rate := .node f57 t312 .dead
private def t314 : Rate := .node f184 t313 t2
private def t315 : Rate := .node f34 .dead t314
private def t316 : Rate := .node f104 t297 t315
private def t317 : Rate := .node f33 t272 t316
private def f188 : Price := fun i => match i with
  | 0 => 94 | 1 => 94 | 2 => 94 | 3 => 94 | 4 => 94 | 5 => 86 | 6 => 92 | 7 => 86 | 8 => 92 | 9 => 100 | 10 => 100 | 11 => 100 | _ => 100
private def f189 : Price := fun i => match i with
  | 0 => 94 | 1 => 94 | 2 => 94 | 3 => 94 | 4 => 94 | 5 => 86 | 6 => 102 | 7 => 86 | 8 => 108 | 9 => 96 | 10 => 118 | 11 => 112 | _ => 128
private def t318 : Rate := .node f189 .dead .dead
private def t319 : Rate := .node f160 t318 .dead
private def t320 : Rate := .node f188 t319 .dead
private def f190 : Price := fun i => match i with
  | 0 => 102 | 1 => 102 | 2 => 102 | 3 => 102 | 4 => 102 | 5 => 94 | 6 => 110 | 7 => 94 | 8 => 112 | 9 => 110 | 10 => 126 | 11 => 138 | _ => 154
private def t321 : Rate := .node f190 .dead .dead
private def t322 : Rate := .node f5 t320 t321
private def t323 : Rate := .node f163 t317 t322
private def t324 : Rate := .node f3 t250 t323
private def t325 : Rate := .node f102 t241 t324
private def t326 : Rate := .node f1 t127 t325
def rate : Rate := t326

end LangtonsAnt.StripFour.Tariff.Short.High
