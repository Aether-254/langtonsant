import StripFourCuts

/-!
# The four-column excess table

There is one node for each admissible cut word, sharing identical
subtrees. Each node carries thirteen lower bounds on the time saved
from a budget of 34 departures per row above this cut, assuming
at least 0,...,12 rows are available. The bounds are certificate data;
the adjoining proofs check the local inequalities and coverage.
-/

namespace LangtonsAnt.StripFour.Tariff

abbrev Price := Nat → Nat

inductive Rate where
  | dead
  | node (price : Price) (left right : Rate)

def Rate.live : Rate → Bool
  | .dead => false
  | .node _ _ _ => true

def Rate.next : Rate → Bool → Rate
  | .dead,_ => .dead
  | .node _ l r,b => if b then r else l

def Rate.fee : Rate → Price
  | .dead => fun _ => 0
  | .node price _ _ => price

def Rate.walk (a : Rate) : List Bool → Rate
  | [] => a
  | b::w => (a.next b).walk w

private def f1 : Price := fun i => match i with
  | 0 => 0 | 1 => 34 | 2 => 68 | 3 => 102 | 4 => 136 | 5 => 170 | 6 => 204 | 7 => 238 | 8 => 256 | 9 => 256 | 10 => 256 | 11 => 256 | _ => 256
private def f2 : Price := fun i => match i with
  | 0 => 33 | 1 => 33 | 2 => 51 | 3 => 77 | 4 => 91 | 5 => 117 | 6 => 119 | 7 => 145 | 8 => 147 | 9 => 173 | 10 => 175 | 11 => 201 | _ => 203
private def f3 : Price := fun i => match i with
  | 0 => 32 | 1 => 32 | 2 => 62 | 3 => 92 | 4 => 102 | 5 => 120 | 6 => 134 | 7 => 148 | 8 => 162 | 9 => 176 | 10 => 190 | 11 => 204 | _ => 218
private def f4 : Price := fun i => match i with
  | 0 => 32 | 1 => 32 | 2 => 51 | 3 => 76 | 4 => 85 | 5 => 113 | 6 => 113 | 7 => 141 | 8 => 141 | 9 => 169 | 10 => 169 | 11 => 197 | _ => 197
private def f5 : Price := fun i => match i with
  | 0 => 100 | 1 => 100 | 2 => 100 | 3 => 100 | 4 => 100 | 5 => 114 | 6 => 128 | 7 => 142 | 8 => 156 | 9 => 170 | 10 => 184 | 11 => 198 | _ => 212
private def t1 : Rate := .node f5 .dead .dead
private def f6 : Price := fun i => match i with
  | 0 => 88 | 1 => 88 | 2 => 88 | 3 => 88 | 4 => 88 | 5 => 108 | 6 => 108 | 7 => 124 | 8 => 124 | 9 => 124 | 10 => 124 | 11 => 124 | _ => 124
private def f7 : Price := fun i => match i with
  | 0 => 94 | 1 => 94 | 2 => 94 | 3 => 94 | 4 => 94 | 5 => 108 | 6 => 122 | 7 => 136 | 8 => 150 | 9 => 164 | 10 => 178 | 11 => 192 | _ => 206
private def f8 : Price := fun i => match i with
  | 0 => 122 | 1 => 122 | 2 => 122 | 3 => 122 | 4 => 122 | 5 => 122 | 6 => 136 | 7 => 150 | 8 => 164 | 9 => 178 | 10 => 192 | 11 => 206 | _ => 220
private def t2 : Rate := .node f8 .dead .dead
private def f9 : Price := fun i => match i with
  | 0 => 106 | 1 => 106 | 2 => 106 | 3 => 106 | 4 => 106 | 5 => 106 | 6 => 112 | 7 => 120 | 8 => 120 | 9 => 120 | 10 => 120 | 11 => 120 | _ => 120
private def f10 : Price := fun i => match i with
  | 0 => 112 | 1 => 112 | 2 => 112 | 3 => 112 | 4 => 112 | 5 => 112 | 6 => 134 | 7 => 140 | 8 => 162 | 9 => 168 | 10 => 190 | 11 => 196 | _ => 218
private def f11 : Price := fun i => match i with
  | 0 => 102 | 1 => 102 | 2 => 102 | 3 => 102 | 4 => 102 | 5 => 102 | 6 => 112 | 7 => 112 | 8 => 140 | 9 => 140 | 10 => 154 | 11 => 154 | _ => 154
private def f12 : Price := fun i => match i with
  | 0 => 118 | 1 => 118 | 2 => 118 | 3 => 118 | 4 => 118 | 5 => 118 | 6 => 132 | 7 => 146 | 8 => 160 | 9 => 174 | 10 => 188 | 11 => 202 | _ => 216
private def f13 : Price := fun i => match i with
  | 0 => 102 | 1 => 102 | 2 => 102 | 3 => 102 | 4 => 102 | 5 => 102 | 6 => 108 | 7 => 116 | 8 => 116 | 9 => 116 | 10 => 116 | 11 => 116 | _ => 116
private def f14 : Price := fun i => match i with
  | 0 => 108 | 1 => 108 | 2 => 108 | 3 => 108 | 4 => 108 | 5 => 108 | 6 => 130 | 7 => 136 | 8 => 164 | 9 => 164 | 10 => 192 | 11 => 192 | _ => 220
private def f15 : Price := fun i => match i with
  | 0 => 98 | 1 => 98 | 2 => 98 | 3 => 98 | 4 => 98 | 5 => 98 | 6 => 108 | 7 => 108 | 8 => 136 | 9 => 136 | 10 => 150 | 11 => 150 | _ => 150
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
  | 0 => 84 | 1 => 84 | 2 => 84 | 3 => 84 | 4 => 84 | 5 => 90 | 6 => 90 | 7 => 90 | 8 => 90 | 9 => 90 | 10 => 90 | 11 => 90 | _ => 90
private def f17 : Price := fun i => match i with
  | 0 => 114 | 1 => 114 | 2 => 114 | 3 => 114 | 4 => 114 | 5 => 114 | 6 => 136 | 7 => 142 | 8 => 164 | 9 => 170 | 10 => 192 | 11 => 198 | _ => 220
private def f18 : Price := fun i => match i with
  | 0 => 104 | 1 => 104 | 2 => 104 | 3 => 104 | 4 => 104 | 5 => 104 | 6 => 114 | 7 => 114 | 8 => 142 | 9 => 142 | 10 => 156 | 11 => 156 | _ => 156
private def t12 : Rate := .node f18 .dead .dead
private def t13 : Rate := .node f17 .dead t12
private def t14 : Rate := .node f16 .dead t13
private def t15 : Rate := .node f7 t11 t14
private def f19 : Price := fun i => match i with
  | 0 => 116 | 1 => 116 | 2 => 116 | 3 => 116 | 4 => 116 | 5 => 116 | 6 => 138 | 7 => 144 | 8 => 166 | 9 => 172 | 10 => 194 | 11 => 200 | _ => 222
private def f20 : Price := fun i => match i with
  | 0 => 106 | 1 => 106 | 2 => 106 | 3 => 106 | 4 => 106 | 5 => 106 | 6 => 116 | 7 => 116 | 8 => 144 | 9 => 144 | 10 => 158 | 11 => 158 | _ => 158
private def f21 : Price := fun i => match i with
  | 0 => 121 | 1 => 121 | 2 => 121 | 3 => 121 | 4 => 121 | 5 => 121 | 6 => 135 | 7 => 149 | 8 => 163 | 9 => 177 | 10 => 191 | 11 => 205 | _ => 219
private def f22 : Price := fun i => match i with
  | 0 => 120 | 1 => 120 | 2 => 120 | 3 => 120 | 4 => 120 | 5 => 120 | 6 => 134 | 7 => 148 | 8 => 162 | 9 => 176 | 10 => 190 | 11 => 204 | _ => 218
private def t16 : Rate := .node f22 .dead .dead
private def t17 : Rate := .node f22 t16 .dead
private def t18 : Rate := .node f21 t17 .dead
private def f23 : Price := fun i => match i with
  | 0 => 112 | 1 => 112 | 2 => 112 | 3 => 112 | 4 => 112 | 5 => 112 | 6 => 134 | 7 => 140 | 8 => 168 | 9 => 168 | 10 => 196 | 11 => 196 | _ => 224
private def t19 : Rate := .node f11 .dead .dead
private def t20 : Rate := .node f23 .dead t19
private def t21 : Rate := .node f9 .dead t20
private def t22 : Rate := .node f8 t18 t21
private def t23 : Rate := .node f20 t22 .dead
private def t24 : Rate := .node f19 .dead t23
private def t25 : Rate := .node f6 t15 t24
private def t26 : Rate := .node f5 t1 t25
private def f24 : Price := fun i => match i with
  | 0 => 56 | 1 => 56 | 2 => 56 | 3 => 78 | 4 => 84 | 5 => 112 | 6 => 112 | 7 => 140 | 8 => 140 | 9 => 168 | 10 => 168 | 11 => 196 | _ => 196
private def f25 : Price := fun i => match i with
  | 0 => 56 | 1 => 56 | 2 => 56 | 3 => 78 | 4 => 79 | 5 => 107 | 6 => 107 | 7 => 135 | 8 => 135 | 9 => 163 | 10 => 163 | 11 => 191 | _ => 191
private def f26 : Price := fun i => match i with
  | 0 => 78 | 1 => 78 | 2 => 78 | 3 => 78 | 4 => 78 | 5 => 106 | 6 => 106 | 7 => 134 | 8 => 134 | 9 => 162 | 10 => 162 | 11 => 190 | _ => 190
private def f27 : Price := fun i => match i with
  | 0 => 72 | 1 => 72 | 2 => 72 | 3 => 72 | 4 => 72 | 5 => 100 | 6 => 100 | 7 => 128 | 8 => 128 | 9 => 156 | 10 => 156 | 11 => 184 | _ => 184
private def t27 : Rate := .node f27 .dead .dead
private def t28 : Rate := .node f26 t27 .dead
private def t29 : Rate := .node f25 t28 .dead
private def f28 : Price := fun i => match i with
  | 0 => 51 | 1 => 51 | 2 => 51 | 3 => 76 | 4 => 79 | 5 => 107 | 6 => 107 | 7 => 135 | 8 => 135 | 9 => 163 | 10 => 163 | 11 => 191 | _ => 191
private def f29 : Price := fun i => match i with
  | 0 => 50 | 1 => 50 | 2 => 50 | 3 => 78 | 4 => 78 | 5 => 106 | 6 => 106 | 7 => 134 | 8 => 134 | 9 => 162 | 10 => 162 | 11 => 190 | _ => 190
private def f30 : Price := fun i => match i with
  | 0 => 50 | 1 => 50 | 2 => 50 | 3 => 73 | 4 => 73 | 5 => 101 | 6 => 101 | 7 => 129 | 8 => 129 | 9 => 157 | 10 => 157 | 11 => 185 | _ => 185
private def f31 : Price := fun i => match i with
  | 0 => 64 | 1 => 64 | 2 => 64 | 3 => 64 | 4 => 64 | 5 => 72 | 6 => 72 | 7 => 80 | 8 => 80 | 9 => 88 | 10 => 88 | 11 => 96 | _ => 96
private def t30 : Rate := .node f31 .dead .dead
private def t31 : Rate := .node f27 t30 .dead
private def t32 : Rate := .node f30 t31 .dead
private def f32 : Price := fun i => match i with
  | 0 => 48 | 1 => 48 | 2 => 48 | 3 => 76 | 4 => 76 | 5 => 104 | 6 => 104 | 7 => 132 | 8 => 132 | 9 => 160 | 10 => 160 | 11 => 188 | _ => 188
private def t33 : Rate := .node f32 .dead .dead
private def t34 : Rate := .node f29 t32 t33
private def t35 : Rate := .node f28 .dead t34
private def t36 : Rate := .node f24 t29 t35
private def t37 : Rate := .node f4 t26 t36
private def f33 : Price := fun i => match i with
  | 0 => 31 | 1 => 31 | 2 => 57 | 3 => 76 | 4 => 86 | 5 => 104 | 6 => 122 | 7 => 140 | 8 => 150 | 9 => 150 | 10 => 150 | 11 => 150 | _ => 150
private def f34 : Price := fun i => match i with
  | 0 => 30 | 1 => 30 | 2 => 60 | 3 => 90 | 4 => 100 | 5 => 114 | 6 => 128 | 7 => 142 | 8 => 156 | 9 => 170 | 10 => 184 | 11 => 198 | _ => 212
private def f35 : Price := fun i => match i with
  | 0 => 30 | 1 => 30 | 2 => 59 | 3 => 89 | 4 => 100 | 5 => 114 | 6 => 128 | 7 => 142 | 8 => 156 | 9 => 170 | 10 => 184 | 11 => 198 | _ => 212
private def f36 : Price := fun i => match i with
  | 0 => 58 | 1 => 58 | 2 => 58 | 3 => 88 | 4 => 118 | 5 => 128 | 6 => 146 | 7 => 160 | 8 => 174 | 9 => 188 | 10 => 202 | 11 => 216 | _ => 230
private def t38 : Rate := .node f36 .dead .dead
private def f37 : Price := fun i => match i with
  | 0 => 53 | 1 => 53 | 2 => 53 | 3 => 68 | 4 => 86 | 5 => 100 | 6 => 128 | 7 => 128 | 8 => 146 | 9 => 146 | 10 => 146 | 11 => 146 | _ => 146
private def f38 : Price := fun i => match i with
  | 0 => 52 | 1 => 52 | 2 => 52 | 3 => 78 | 4 => 104 | 5 => 122 | 6 => 144 | 7 => 150 | 8 => 172 | 9 => 178 | 10 => 200 | 11 => 206 | _ => 228
private def f39 : Price := fun i => match i with
  | 0 => 50 | 1 => 50 | 2 => 50 | 3 => 69 | 4 => 90 | 5 => 90 | 6 => 118 | 7 => 118 | 8 => 146 | 9 => 146 | 10 => 174 | 11 => 174 | _ => 188
private def f40 : Price := fun i => match i with
  | 0 => 54 | 1 => 54 | 2 => 54 | 3 => 84 | 4 => 114 | 5 => 124 | 6 => 142 | 7 => 156 | 8 => 170 | 9 => 184 | 10 => 198 | 11 => 212 | _ => 226
private def f41 : Price := fun i => match i with
  | 0 => 49 | 1 => 49 | 2 => 49 | 3 => 67 | 4 => 85 | 5 => 103 | 6 => 128 | 7 => 131 | 8 => 142 | 9 => 142 | 10 => 142 | 11 => 142 | _ => 142
private def f42 : Price := fun i => match i with
  | 0 => 66 | 1 => 66 | 2 => 66 | 3 => 66 | 4 => 84 | 5 => 102 | 6 => 128 | 7 => 130 | 8 => 156 | 9 => 158 | 10 => 184 | 11 => 186 | _ => 212
private def f43 : Price := fun i => match i with
  | 0 => 62 | 1 => 62 | 2 => 62 | 3 => 62 | 4 => 80 | 5 => 93 | 6 => 121 | 7 => 121 | 8 => 149 | 9 => 149 | 10 => 177 | 11 => 177 | _ => 205
private def f44 : Price := fun i => match i with
  | 0 => 92 | 1 => 92 | 2 => 92 | 3 => 92 | 4 => 92 | 5 => 92 | 6 => 120 | 7 => 120 | 8 => 148 | 9 => 148 | 10 => 176 | 11 => 176 | _ => 204
private def f45 : Price := fun i => match i with
  | 0 => 91 | 1 => 91 | 2 => 91 | 3 => 91 | 4 => 91 | 5 => 91 | 6 => 119 | 7 => 119 | 8 => 147 | 9 => 147 | 10 => 175 | 11 => 175 | _ => 203
private def f46 : Price := fun i => match i with
  | 0 => 90 | 1 => 90 | 2 => 90 | 3 => 90 | 4 => 90 | 5 => 90 | 6 => 118 | 7 => 118 | 8 => 146 | 9 => 146 | 10 => 174 | 11 => 174 | _ => 202
private def t39 : Rate := .node f46 .dead .dead
private def t40 : Rate := .node f45 t39 .dead
private def t41 : Rate := .node f44 .dead t40
private def t42 : Rate := .node f43 t41 .dead
private def t43 : Rate := .node f42 t42 .dead
private def f47 : Price := fun i => match i with
  | 0 => 48 | 1 => 48 | 2 => 48 | 3 => 74 | 4 => 100 | 5 => 118 | 6 => 140 | 7 => 146 | 8 => 174 | 9 => 174 | 10 => 202 | 11 => 202 | _ => 230
private def f48 : Price := fun i => match i with
  | 0 => 46 | 1 => 46 | 2 => 46 | 3 => 65 | 4 => 86 | 5 => 93 | 6 => 121 | 7 => 121 | 8 => 149 | 9 => 149 | 10 => 177 | 11 => 177 | _ => 184
private def f49 : Price := fun i => match i with
  | 0 => 90 | 1 => 90 | 2 => 90 | 3 => 90 | 4 => 90 | 5 => 92 | 6 => 120 | 7 => 120 | 8 => 148 | 9 => 148 | 10 => 176 | 11 => 176 | _ => 204
private def f50 : Price := fun i => match i with
  | 0 => 83 | 1 => 83 | 2 => 83 | 3 => 83 | 4 => 83 | 5 => 83 | 6 => 111 | 7 => 111 | 8 => 139 | 9 => 139 | 10 => 167 | 11 => 167 | _ => 195
private def f51 : Price := fun i => match i with
  | 0 => 82 | 1 => 82 | 2 => 82 | 3 => 82 | 4 => 82 | 5 => 82 | 6 => 110 | 7 => 110 | 8 => 138 | 9 => 138 | 10 => 166 | 11 => 166 | _ => 194
private def f52 : Price := fun i => match i with
  | 0 => 81 | 1 => 81 | 2 => 81 | 3 => 81 | 4 => 81 | 5 => 81 | 6 => 109 | 7 => 109 | 8 => 137 | 9 => 137 | 10 => 165 | 11 => 165 | _ => 193
private def f53 : Price := fun i => match i with
  | 0 => 80 | 1 => 80 | 2 => 80 | 3 => 80 | 4 => 80 | 5 => 80 | 6 => 108 | 7 => 108 | 8 => 136 | 9 => 136 | 10 => 164 | 11 => 164 | _ => 192
private def f54 : Price := fun i => match i with
  | 0 => 79 | 1 => 79 | 2 => 79 | 3 => 79 | 4 => 79 | 5 => 79 | 6 => 107 | 7 => 107 | 8 => 135 | 9 => 135 | 10 => 163 | 11 => 163 | _ => 191
private def f55 : Price := fun i => match i with
  | 0 => 78 | 1 => 78 | 2 => 78 | 3 => 78 | 4 => 78 | 5 => 78 | 6 => 106 | 7 => 106 | 8 => 134 | 9 => 134 | 10 => 162 | 11 => 162 | _ => 190
private def t44 : Rate := .node f55 .dead .dead
private def t45 : Rate := .node f54 t44 .dead
private def t46 : Rate := .node f53 t45 .dead
private def t47 : Rate := .node f52 t46 .dead
private def t48 : Rate := .node f51 .dead t47
private def t49 : Rate := .node f50 t48 .dead
private def t50 : Rate := .node f49 t49 .dead
private def t51 : Rate := .node f14 .dead .dead
private def t52 : Rate := .node f48 t50 t51
private def t53 : Rate := .node f47 .dead t52
private def t54 : Rate := .node f41 t43 t53
private def t55 : Rate := .node f40 .dead t54
private def t56 : Rate := .node f23 .dead .dead
private def t57 : Rate := .node f39 t55 t56
private def t58 : Rate := .node f38 .dead t57
private def t59 : Rate := .node f37 .dead t58
private def t60 : Rate := .node f36 t38 t59
private def t61 : Rate := .node f35 t60 .dead
private def f56 : Price := fun i => match i with
  | 0 => 29 | 1 => 29 | 2 => 55 | 3 => 74 | 4 => 90 | 5 => 96 | 6 => 96 | 7 => 96 | 8 => 96 | 9 => 96 | 10 => 96 | 11 => 96 | _ => 96
private def f57 : Price := fun i => match i with
  | 0 => 76 | 1 => 76 | 2 => 76 | 3 => 76 | 4 => 102 | 5 => 116 | 6 => 142 | 7 => 144 | 8 => 170 | 9 => 172 | 10 => 198 | 11 => 200 | _ => 226
private def f58 : Price := fun i => match i with
  | 0 => 72 | 1 => 72 | 2 => 72 | 3 => 72 | 4 => 98 | 5 => 107 | 6 => 135 | 7 => 135 | 8 => 163 | 9 => 163 | 10 => 191 | 11 => 191 | _ => 219
private def f59 : Price := fun i => match i with
  | 0 => 78 | 1 => 78 | 2 => 78 | 3 => 78 | 4 => 100 | 5 => 106 | 6 => 134 | 7 => 134 | 8 => 162 | 9 => 162 | 10 => 190 | 11 => 190 | _ => 218
private def t62 : Rate := .node f59 .dead .dead
private def t63 : Rate := .node f58 t62 .dead
private def f60 : Price := fun i => match i with
  | 0 => 75 | 1 => 75 | 2 => 75 | 3 => 75 | 4 => 101 | 5 => 115 | 6 => 141 | 7 => 143 | 8 => 169 | 9 => 171 | 10 => 197 | 11 => 199 | _ => 225
private def f61 : Price := fun i => match i with
  | 0 => 74 | 1 => 74 | 2 => 74 | 3 => 74 | 4 => 100 | 5 => 114 | 6 => 140 | 7 => 142 | 8 => 168 | 9 => 170 | 10 => 196 | 11 => 198 | _ => 224
private def f62 : Price := fun i => match i with
  | 0 => 73 | 1 => 73 | 2 => 73 | 3 => 73 | 4 => 99 | 5 => 113 | 6 => 139 | 7 => 141 | 8 => 167 | 9 => 169 | 10 => 195 | 11 => 197 | _ => 223
private def f63 : Price := fun i => match i with
  | 0 => 72 | 1 => 72 | 2 => 72 | 3 => 72 | 4 => 98 | 5 => 112 | 6 => 138 | 7 => 140 | 8 => 166 | 9 => 168 | 10 => 194 | 11 => 196 | _ => 222
private def t64 : Rate := .node f63 .dead .dead
private def t65 : Rate := .node f62 t64 .dead
private def t66 : Rate := .node f61 t65 .dead
private def t67 : Rate := .node f60 t66 .dead
private def t68 : Rate := .node f57 t63 t67
private def f64 : Price := fun i => match i with
  | 0 => 28 | 1 => 28 | 2 => 54 | 3 => 80 | 4 => 106 | 5 => 124 | 6 => 146 | 7 => 152 | 8 => 174 | 9 => 180 | 10 => 202 | 11 => 208 | _ => 230
private def f65 : Price := fun i => match i with
  | 0 => 27 | 1 => 27 | 2 => 51 | 3 => 71 | 4 => 92 | 5 => 100 | 6 => 125 | 7 => 128 | 8 => 153 | 9 => 156 | 10 => 181 | 11 => 184 | _ => 190
private def f66 : Price := fun i => match i with
  | 0 => 52 | 1 => 52 | 2 => 52 | 3 => 78 | 4 => 96 | 5 => 106 | 6 => 124 | 7 => 134 | 8 => 152 | 9 => 162 | 10 => 180 | 11 => 190 | _ => 208
private def f67 : Price := fun i => match i with
  | 0 => 51 | 1 => 51 | 2 => 51 | 3 => 69 | 4 => 95 | 5 => 97 | 6 => 123 | 7 => 125 | 8 => 151 | 9 => 153 | 10 => 179 | 11 => 181 | _ => 207
private def f68 : Price := fun i => match i with
  | 0 => 50 | 1 => 50 | 2 => 50 | 3 => 68 | 4 => 94 | 5 => 96 | 6 => 122 | 7 => 124 | 8 => 150 | 9 => 152 | 10 => 178 | 11 => 180 | _ => 206
private def f69 : Price := fun i => match i with
  | 0 => 49 | 1 => 49 | 2 => 49 | 3 => 67 | 4 => 93 | 5 => 95 | 6 => 121 | 7 => 123 | 8 => 149 | 9 => 151 | 10 => 177 | 11 => 179 | _ => 205
private def f70 : Price := fun i => match i with
  | 0 => 48 | 1 => 48 | 2 => 48 | 3 => 66 | 4 => 92 | 5 => 94 | 6 => 120 | 7 => 122 | 8 => 148 | 9 => 150 | 10 => 176 | 11 => 178 | _ => 204
private def f71 : Price := fun i => match i with
  | 0 => 48 | 1 => 48 | 2 => 48 | 3 => 65 | 4 => 92 | 5 => 93 | 6 => 120 | 7 => 121 | 8 => 148 | 9 => 149 | 10 => 176 | 11 => 177 | _ => 204
private def f72 : Price := fun i => match i with
  | 0 => 64 | 1 => 64 | 2 => 64 | 3 => 64 | 4 => 92 | 5 => 92 | 6 => 120 | 7 => 120 | 8 => 148 | 9 => 148 | 10 => 176 | 11 => 176 | _ => 204
private def t69 : Rate := .node f72 .dead .dead
private def t70 : Rate := .node f71 t69 .dead
private def t71 : Rate := .node f70 t70 .dead
private def t72 : Rate := .node f69 t71 .dead
private def t73 : Rate := .node f68 .dead t72
private def t74 : Rate := .node f67 t73 .dead
private def f73 : Price := fun i => match i with
  | 0 => 49 | 1 => 49 | 2 => 49 | 3 => 69 | 4 => 89 | 5 => 105 | 6 => 119 | 7 => 133 | 8 => 147 | 9 => 161 | 10 => 175 | 11 => 189 | _ => 203
private def f74 : Price := fun i => match i with
  | 0 => 76 | 1 => 76 | 2 => 76 | 3 => 76 | 4 => 90 | 5 => 104 | 6 => 118 | 7 => 132 | 8 => 146 | 9 => 160 | 10 => 174 | 11 => 188 | _ => 202
private def f75 : Price := fun i => match i with
  | 0 => 75 | 1 => 75 | 2 => 75 | 3 => 75 | 4 => 89 | 5 => 103 | 6 => 117 | 7 => 131 | 8 => 145 | 9 => 159 | 10 => 173 | 11 => 187 | _ => 201
private def f76 : Price := fun i => match i with
  | 0 => 74 | 1 => 74 | 2 => 74 | 3 => 74 | 4 => 88 | 5 => 102 | 6 => 116 | 7 => 130 | 8 => 144 | 9 => 158 | 10 => 172 | 11 => 186 | _ => 200
private def f77 : Price := fun i => match i with
  | 0 => 73 | 1 => 73 | 2 => 73 | 3 => 73 | 4 => 87 | 5 => 101 | 6 => 115 | 7 => 129 | 8 => 143 | 9 => 157 | 10 => 171 | 11 => 185 | _ => 199
private def f78 : Price := fun i => match i with
  | 0 => 86 | 1 => 86 | 2 => 86 | 3 => 86 | 4 => 86 | 5 => 100 | 6 => 114 | 7 => 128 | 8 => 142 | 9 => 156 | 10 => 170 | 11 => 184 | _ => 198
private def t75 : Rate := .node f78 .dead .dead
private def f79 : Price := fun i => match i with
  | 0 => 72 | 1 => 72 | 2 => 72 | 3 => 72 | 4 => 94 | 5 => 100 | 6 => 128 | 7 => 128 | 8 => 156 | 9 => 156 | 10 => 184 | 11 => 184 | _ => 212
private def t76 : Rate := .node f79 .dead .dead
private def t77 : Rate := .node f77 t75 t76
private def t78 : Rate := .node f76 .dead t77
private def t79 : Rate := .node f75 t78 .dead
private def t80 : Rate := .node f74 t79 .dead
private def t81 : Rate := .node f73 t80 .dead
private def t82 : Rate := .node f66 t74 t81
private def t83 : Rate := .node f17 .dead .dead
private def t84 : Rate := .node f65 t82 t83
private def t85 : Rate := .node f64 .dead t84
private def t86 : Rate := .node f56 t68 t85
private def t87 : Rate := .node f34 t61 t86
private def f80 : Price := fun i => match i with
  | 0 => 30 | 1 => 30 | 2 => 56 | 3 => 82 | 4 => 108 | 5 => 126 | 6 => 148 | 7 => 154 | 8 => 176 | 9 => 182 | 10 => 204 | 11 => 210 | _ => 232
private def f81 : Price := fun i => match i with
  | 0 => 29 | 1 => 29 | 2 => 54 | 3 => 73 | 4 => 94 | 5 => 102 | 6 => 130 | 7 => 130 | 8 => 158 | 9 => 158 | 10 => 186 | 11 => 186 | _ => 192
private def f82 : Price := fun i => match i with
  | 0 => 28 | 1 => 28 | 2 => 58 | 3 => 88 | 4 => 118 | 5 => 128 | 6 => 146 | 7 => 160 | 8 => 174 | 9 => 188 | 10 => 202 | 11 => 216 | _ => 230
private def f83 : Price := fun i => match i with
  | 0 => 28 | 1 => 28 | 2 => 57 | 3 => 87 | 4 => 117 | 5 => 127 | 6 => 145 | 7 => 159 | 8 => 173 | 9 => 187 | 10 => 201 | 11 => 215 | _ => 229
private def f84 : Price := fun i => match i with
  | 0 => 56 | 1 => 56 | 2 => 56 | 3 => 86 | 4 => 116 | 5 => 126 | 6 => 144 | 7 => 158 | 8 => 172 | 9 => 186 | 10 => 200 | 11 => 214 | _ => 228
private def t88 : Rate := .node f84 .dead .dead
private def f85 : Price := fun i => match i with
  | 0 => 51 | 1 => 51 | 2 => 51 | 3 => 66 | 4 => 84 | 5 => 98 | 6 => 126 | 7 => 126 | 8 => 144 | 9 => 144 | 10 => 144 | 11 => 144 | _ => 144
private def f86 : Price := fun i => match i with
  | 0 => 50 | 1 => 50 | 2 => 50 | 3 => 76 | 4 => 102 | 5 => 120 | 6 => 142 | 7 => 148 | 8 => 176 | 9 => 176 | 10 => 204 | 11 => 204 | _ => 232
private def t89 : Rate := .node f86 .dead .dead
private def t90 : Rate := .node f85 .dead t89
private def t91 : Rate := .node f84 t88 t90
private def t92 : Rate := .node f83 t91 .dead
private def f87 : Price := fun i => match i with
  | 0 => 27 | 1 => 27 | 2 => 53 | 3 => 72 | 4 => 90 | 5 => 108 | 6 => 132 | 7 => 136 | 8 => 146 | 9 => 146 | 10 => 146 | 11 => 146 | _ => 146
private def f88 : Price := fun i => match i with
  | 0 => 70 | 1 => 70 | 2 => 70 | 3 => 70 | 4 => 96 | 5 => 105 | 6 => 133 | 7 => 133 | 8 => 161 | 9 => 161 | 10 => 189 | 11 => 189 | _ => 217
private def f89 : Price := fun i => match i with
  | 0 => 76 | 1 => 76 | 2 => 76 | 3 => 76 | 4 => 98 | 5 => 104 | 6 => 132 | 7 => 132 | 8 => 160 | 9 => 160 | 10 => 188 | 11 => 188 | _ => 216
private def f90 : Price := fun i => match i with
  | 0 => 75 | 1 => 75 | 2 => 75 | 3 => 75 | 4 => 97 | 5 => 103 | 6 => 131 | 7 => 131 | 8 => 159 | 9 => 159 | 10 => 187 | 11 => 187 | _ => 215
private def f91 : Price := fun i => match i with
  | 0 => 74 | 1 => 74 | 2 => 74 | 3 => 74 | 4 => 96 | 5 => 102 | 6 => 130 | 7 => 130 | 8 => 158 | 9 => 158 | 10 => 186 | 11 => 186 | _ => 214
private def f92 : Price := fun i => match i with
  | 0 => 73 | 1 => 73 | 2 => 73 | 3 => 73 | 4 => 95 | 5 => 101 | 6 => 129 | 7 => 129 | 8 => 157 | 9 => 157 | 10 => 185 | 11 => 185 | _ => 213
private def f93 : Price := fun i => match i with
  | 0 => 68 | 1 => 68 | 2 => 68 | 3 => 68 | 4 => 90 | 5 => 96 | 6 => 124 | 7 => 124 | 8 => 152 | 9 => 152 | 10 => 180 | 11 => 180 | _ => 208
private def t93 : Rate := .node f93 .dead .dead
private def t94 : Rate := .node f79 .dead t93
private def t95 : Rate := .node f92 .dead t94
private def t96 : Rate := .node f91 .dead t95
private def t97 : Rate := .node f90 t96 .dead
private def t98 : Rate := .node f89 .dead t97
private def t99 : Rate := .node f88 t98 .dead
private def t100 : Rate := .node f61 t99 .dead
private def f94 : Price := fun i => match i with
  | 0 => 50 | 1 => 50 | 2 => 50 | 3 => 69 | 4 => 90 | 5 => 98 | 6 => 126 | 7 => 126 | 8 => 154 | 9 => 154 | 10 => 182 | 11 => 182 | _ => 188
private def f95 : Price := fun i => match i with
  | 0 => 67 | 1 => 67 | 2 => 67 | 3 => 67 | 4 => 94 | 5 => 95 | 6 => 123 | 7 => 123 | 8 => 151 | 9 => 151 | 10 => 179 | 11 => 179 | _ => 207
private def f96 : Price := fun i => match i with
  | 0 => 66 | 1 => 66 | 2 => 66 | 3 => 66 | 4 => 94 | 5 => 94 | 6 => 122 | 7 => 122 | 8 => 150 | 9 => 150 | 10 => 178 | 11 => 178 | _ => 206
private def f97 : Price := fun i => match i with
  | 0 => 65 | 1 => 65 | 2 => 65 | 3 => 65 | 4 => 93 | 5 => 93 | 6 => 121 | 7 => 121 | 8 => 149 | 9 => 149 | 10 => 177 | 11 => 177 | _ => 205
private def f98 : Price := fun i => match i with
  | 0 => 63 | 1 => 63 | 2 => 63 | 3 => 63 | 4 => 91 | 5 => 91 | 6 => 119 | 7 => 119 | 8 => 147 | 9 => 147 | 10 => 175 | 11 => 175 | _ => 203
private def f99 : Price := fun i => match i with
  | 0 => 62 | 1 => 62 | 2 => 62 | 3 => 62 | 4 => 90 | 5 => 90 | 6 => 118 | 7 => 118 | 8 => 146 | 9 => 146 | 10 => 174 | 11 => 174 | _ => 202
private def t101 : Rate := .node f99 .dead .dead
private def t102 : Rate := .node f98 t101 .dead
private def t103 : Rate := .node f72 t102 .dead
private def t104 : Rate := .node f97 t103 .dead
private def t105 : Rate := .node f96 .dead t104
private def t106 : Rate := .node f95 t105 .dead
private def t107 : Rate := .node f89 t106 .dead
private def t108 : Rate := .node f10 .dead .dead
private def t109 : Rate := .node f94 t107 t108
private def t110 : Rate := .node f38 .dead t109
private def t111 : Rate := .node f87 t100 t110
private def t112 : Rate := .node f82 t92 t111
private def t113 : Rate := .node f19 .dead .dead
private def t114 : Rate := .node f81 t112 t113
private def t115 : Rate := .node f80 .dead t114
private def t116 : Rate := .node f33 t87 t115
private def t117 : Rate := .node f3 t37 t116
private def f100 : Price := fun i => match i with
  | 0 => 50 | 1 => 50 | 2 => 50 | 3 => 76 | 4 => 90 | 5 => 116 | 6 => 118 | 7 => 144 | 8 => 146 | 9 => 172 | 10 => 174 | 11 => 200 | _ => 202
private def f101 : Price := fun i => match i with
  | 0 => 49 | 1 => 49 | 2 => 49 | 3 => 67 | 4 => 85 | 5 => 111 | 6 => 113 | 7 => 139 | 8 => 141 | 9 => 167 | 10 => 169 | 11 => 195 | _ => 197
private def f102 : Price := fun i => match i with
  | 0 => 48 | 1 => 48 | 2 => 48 | 3 => 66 | 4 => 84 | 5 => 110 | 6 => 112 | 7 => 138 | 8 => 140 | 9 => 166 | 10 => 168 | 11 => 194 | _ => 196
private def f103 : Price := fun i => match i with
  | 0 => 48 | 1 => 48 | 2 => 48 | 3 => 62 | 4 => 78 | 5 => 90 | 6 => 96 | 7 => 96 | 8 => 96 | 9 => 96 | 10 => 96 | 11 => 96 | _ => 96
private def t118 : Rate := .node f103 .dead .dead
private def t119 : Rate := .node f102 t118 .dead
private def t120 : Rate := .node f101 t119 .dead
private def f104 : Price := fun i => match i with
  | 0 => 48 | 1 => 48 | 2 => 48 | 3 => 74 | 4 => 85 | 5 => 113 | 6 => 113 | 7 => 141 | 8 => 141 | 9 => 169 | 10 => 169 | 11 => 197 | _ => 197
private def f105 : Price := fun i => match i with
  | 0 => 56 | 1 => 56 | 2 => 56 | 3 => 77 | 4 => 79 | 5 => 107 | 6 => 107 | 7 => 135 | 8 => 135 | 9 => 163 | 10 => 163 | 11 => 191 | _ => 191
private def f106 : Price := fun i => match i with
  | 0 => 76 | 1 => 76 | 2 => 76 | 3 => 76 | 4 => 78 | 5 => 106 | 6 => 106 | 7 => 134 | 8 => 134 | 9 => 162 | 10 => 162 | 11 => 190 | _ => 190
private def f107 : Price := fun i => match i with
  | 0 => 70 | 1 => 70 | 2 => 70 | 3 => 70 | 4 => 70 | 5 => 78 | 6 => 78 | 7 => 86 | 8 => 86 | 9 => 94 | 10 => 94 | 11 => 102 | _ => 102
private def t121 : Rate := .node f107 .dead .dead
private def t122 : Rate := .node f106 t121 .dead
private def t123 : Rate := .node f105 t122 .dead
private def f108 : Price := fun i => match i with
  | 0 => 54 | 1 => 54 | 2 => 54 | 3 => 76 | 4 => 82 | 5 => 110 | 6 => 110 | 7 => 138 | 8 => 138 | 9 => 166 | 10 => 166 | 11 => 194 | _ => 194
private def t124 : Rate := .node f108 .dead .dead
private def t125 : Rate := .node f24 t123 t124
private def t126 : Rate := .node f104 .dead t125
private def t127 : Rate := .node f100 t120 t126
private def t128 : Rate := .node f2 t117 t127
private def f109 : Price := fun i => match i with
  | 0 => 33 | 1 => 33 | 2 => 57 | 3 => 78 | 4 => 98 | 5 => 114 | 6 => 131 | 7 => 142 | 8 => 159 | 9 => 170 | 10 => 187 | 11 => 198 | _ => 215
private def f110 : Price := fun i => match i with
  | 0 => 32 | 1 => 32 | 2 => 62 | 3 => 80 | 4 => 102 | 5 => 116 | 6 => 130 | 7 => 144 | 8 => 158 | 9 => 172 | 10 => 186 | 11 => 200 | _ => 214
private def f111 : Price := fun i => match i with
  | 0 => 31 | 1 => 31 | 2 => 61 | 3 => 76 | 4 => 101 | 5 => 111 | 6 => 129 | 7 => 139 | 8 => 157 | 9 => 167 | 10 => 185 | 11 => 195 | _ => 213
private def f112 : Price := fun i => match i with
  | 0 => 30 | 1 => 30 | 2 => 60 | 3 => 82 | 4 => 100 | 5 => 110 | 6 => 128 | 7 => 138 | 8 => 156 | 9 => 166 | 10 => 184 | 11 => 194 | _ => 212
private def f113 : Price := fun i => match i with
  | 0 => 30 | 1 => 30 | 2 => 60 | 3 => 78 | 4 => 100 | 5 => 106 | 6 => 128 | 7 => 134 | 8 => 156 | 9 => 162 | 10 => 184 | 11 => 190 | _ => 212
private def t129 : Rate := .node f113 .dead .dead
private def f114 : Price := fun i => match i with
  | 0 => 29 | 1 => 29 | 2 => 59 | 3 => 74 | 4 => 99 | 5 => 109 | 6 => 127 | 7 => 137 | 8 => 155 | 9 => 165 | 10 => 183 | 11 => 193 | _ => 211
private def f115 : Price := fun i => match i with
  | 0 => 58 | 1 => 58 | 2 => 58 | 3 => 80 | 4 => 98 | 5 => 108 | 6 => 126 | 7 => 136 | 8 => 154 | 9 => 164 | 10 => 182 | 11 => 192 | _ => 210
private def f116 : Price := fun i => match i with
  | 0 => 58 | 1 => 58 | 2 => 58 | 3 => 79 | 4 => 98 | 5 => 107 | 6 => 126 | 7 => 135 | 8 => 154 | 9 => 163 | 10 => 182 | 11 => 191 | _ => 210
private def f117 : Price := fun i => match i with
  | 0 => 77 | 1 => 77 | 2 => 77 | 3 => 77 | 4 => 99 | 5 => 105 | 6 => 133 | 7 => 133 | 8 => 161 | 9 => 161 | 10 => 189 | 11 => 189 | _ => 217
private def f118 : Price := fun i => match i with
  | 0 => 72 | 1 => 72 | 2 => 72 | 3 => 72 | 4 => 91 | 5 => 93 | 6 => 121 | 7 => 121 | 8 => 149 | 9 => 149 | 10 => 177 | 11 => 177 | _ => 205
private def f119 : Price := fun i => match i with
  | 0 => 82 | 1 => 82 | 2 => 82 | 3 => 82 | 4 => 82 | 5 => 82 | 6 => 90 | 7 => 90 | 8 => 98 | 9 => 98 | 10 => 106 | 11 => 106 | _ => 114
private def t130 : Rate := .node f119 .dead .dead
private def t131 : Rate := .node f49 .dead t130
private def t132 : Rate := .node f118 .dead t131
private def t133 : Rate := .node f91 .dead t132
private def t134 : Rate := .node f90 t133 .dead
private def t135 : Rate := .node f89 .dead t134
private def t136 : Rate := .node f117 .dead t135
private def t137 : Rate := .node f59 t62 t136
private def t138 : Rate := .node f116 t137 .dead
private def f120 : Price := fun i => match i with
  | 0 => 53 | 1 => 53 | 2 => 53 | 3 => 79 | 4 => 97 | 5 => 107 | 6 => 125 | 7 => 135 | 8 => 153 | 9 => 163 | 10 => 181 | 11 => 191 | _ => 209
private def f121 : Price := fun i => match i with
  | 0 => 49 | 1 => 49 | 2 => 49 | 3 => 69 | 4 => 84 | 5 => 102 | 6 => 104 | 7 => 130 | 8 => 132 | 9 => 158 | 10 => 160 | 11 => 186 | _ => 188
private def f122 : Price := fun i => match i with
  | 0 => 90 | 1 => 90 | 2 => 90 | 3 => 90 | 4 => 90 | 5 => 104 | 6 => 118 | 7 => 132 | 8 => 146 | 9 => 160 | 10 => 174 | 11 => 188 | _ => 202
private def f123 : Price := fun i => match i with
  | 0 => 89 | 1 => 89 | 2 => 89 | 3 => 89 | 4 => 89 | 5 => 103 | 6 => 117 | 7 => 131 | 8 => 145 | 9 => 159 | 10 => 173 | 11 => 187 | _ => 201
private def f124 : Price := fun i => match i with
  | 0 => 88 | 1 => 88 | 2 => 88 | 3 => 88 | 4 => 88 | 5 => 102 | 6 => 116 | 7 => 130 | 8 => 144 | 9 => 158 | 10 => 172 | 11 => 186 | _ => 200
private def f125 : Price := fun i => match i with
  | 0 => 87 | 1 => 87 | 2 => 87 | 3 => 87 | 4 => 87 | 5 => 101 | 6 => 115 | 7 => 129 | 8 => 143 | 9 => 157 | 10 => 171 | 11 => 185 | _ => 199
private def t139 : Rate := .node f78 t75 .dead
private def t140 : Rate := .node f125 t139 .dead
private def t141 : Rate := .node f124 .dead t140
private def t142 : Rate := .node f123 t141 .dead
private def f126 : Price := fun i => match i with
  | 0 => 80 | 1 => 80 | 2 => 80 | 3 => 80 | 4 => 80 | 5 => 86 | 6 => 86 | 7 => 86 | 8 => 86 | 9 => 86 | 10 => 86 | 11 => 86 | _ => 86
private def f127 : Price := fun i => match i with
  | 0 => 92 | 1 => 92 | 2 => 92 | 3 => 92 | 4 => 92 | 5 => 98 | 6 => 112 | 7 => 126 | 8 => 140 | 9 => 154 | 10 => 168 | 11 => 182 | _ => 196
private def f128 : Price := fun i => match i with
  | 0 => 92 | 1 => 92 | 2 => 92 | 3 => 92 | 4 => 92 | 5 => 97 | 6 => 111 | 7 => 125 | 8 => 139 | 9 => 153 | 10 => 167 | 11 => 181 | _ => 195
private def f129 : Price := fun i => match i with
  | 0 => 96 | 1 => 96 | 2 => 96 | 3 => 96 | 4 => 96 | 5 => 96 | 6 => 110 | 7 => 124 | 8 => 138 | 9 => 152 | 10 => 166 | 11 => 180 | _ => 194
private def f130 : Price := fun i => match i with
  | 0 => 95 | 1 => 95 | 2 => 95 | 3 => 95 | 4 => 95 | 5 => 95 | 6 => 109 | 7 => 123 | 8 => 137 | 9 => 151 | 10 => 165 | 11 => 179 | _ => 193
private def f131 : Price := fun i => match i with
  | 0 => 94 | 1 => 94 | 2 => 94 | 3 => 94 | 4 => 94 | 5 => 94 | 6 => 108 | 7 => 122 | 8 => 136 | 9 => 150 | 10 => 164 | 11 => 178 | _ => 192
private def t143 : Rate := .node f131 .dead .dead
private def t144 : Rate := .node f130 t143 .dead
private def t145 : Rate := .node f129 .dead t144
private def t146 : Rate := .node f128 t145 .dead
private def t147 : Rate := .node f127 t146 .dead
private def t148 : Rate := .node f126 t147 .dead
private def t149 : Rate := .node f122 t142 t148
private def t150 : Rate := .node f121 t149 .dead
private def t151 : Rate := .node f66 .dead t150
private def t152 : Rate := .node f120 .dead t151
private def t153 : Rate := .node f115 t138 t152
private def f132 : Price := fun i => match i with
  | 0 => 27 | 1 => 27 | 2 => 56 | 3 => 72 | 4 => 98 | 5 => 100 | 6 => 128 | 7 => 128 | 8 => 156 | 9 => 156 | 10 => 184 | 11 => 184 | _ => 212
private def f133 : Price := fun i => match i with
  | 0 => 26 | 1 => 26 | 2 => 60 | 3 => 94 | 4 => 128 | 5 => 162 | 6 => 196 | 7 => 230 | 8 => 256 | 9 => 256 | 10 => 256 | 11 => 256 | _ => 256
private def t154 : Rate := .node f133 .dead .dead
private def f134 : Price := fun i => match i with
  | 0 => 25 | 1 => 25 | 2 => 55 | 3 => 73 | 4 => 99 | 5 => 113 | 6 => 139 | 7 => 141 | 8 => 167 | 9 => 169 | 10 => 195 | 11 => 197 | _ => 223
private def f135 : Price := fun i => match i with
  | 0 => 68 | 1 => 68 | 2 => 68 | 3 => 68 | 4 => 94 | 5 => 103 | 6 => 131 | 7 => 131 | 8 => 159 | 9 => 159 | 10 => 187 | 11 => 187 | _ => 215
private def t155 : Rate := .node f92 t76 .dead
private def t156 : Rate := .node f91 .dead t155
private def t157 : Rate := .node f135 t156 .dead
private def t158 : Rate := .node f63 t157 .dead
private def f136 : Price := fun i => match i with
  | 0 => 52 | 1 => 52 | 2 => 52 | 3 => 71 | 4 => 96 | 5 => 103 | 6 => 131 | 7 => 131 | 8 => 159 | 9 => 159 | 10 => 187 | 11 => 187 | _ => 215
private def f137 : Price := fun i => match i with
  | 0 => 65 | 1 => 65 | 2 => 65 | 3 => 65 | 4 => 92 | 5 => 93 | 6 => 121 | 7 => 121 | 8 => 149 | 9 => 149 | 10 => 177 | 11 => 177 | _ => 205
private def f138 : Price := fun i => match i with
  | 0 => 61 | 1 => 61 | 2 => 61 | 3 => 61 | 4 => 89 | 5 => 89 | 6 => 117 | 7 => 117 | 8 => 145 | 9 => 145 | 10 => 173 | 11 => 173 | _ => 201
private def f139 : Price := fun i => match i with
  | 0 => 60 | 1 => 60 | 2 => 60 | 3 => 60 | 4 => 88 | 5 => 88 | 6 => 116 | 7 => 116 | 8 => 144 | 9 => 144 | 10 => 172 | 11 => 172 | _ => 200
private def t159 : Rate := .node f139 .dead .dead
private def t160 : Rate := .node f138 t159 .dead
private def t161 : Rate := .node f99 t160 .dead
private def t162 : Rate := .node f98 t161 .dead
private def t163 : Rate := .node f72 .dead t162
private def t164 : Rate := .node f137 t163 .dead
private def t165 : Rate := .node f91 t164 .dead
private def t166 : Rate := .node f12 .dead .dead
private def t167 : Rate := .node f136 t165 t166
private def t168 : Rate := .node f40 .dead t167
private def t169 : Rate := .node f134 t158 t168
private def t170 : Rate := .node f133 t154 t169
private def t171 : Rate := .node f132 t170 t2
private def t172 : Rate := .node f82 .dead t171
private def t173 : Rate := .node f114 t153 t172
private def t174 : Rate := .node f112 t129 t173
private def t175 : Rate := .node f111 t174 .dead
private def f140 : Price := fun i => match i with
  | 0 => 31 | 1 => 31 | 2 => 55 | 3 => 75 | 4 => 95 | 5 => 111 | 6 => 125 | 7 => 139 | 8 => 153 | 9 => 167 | 10 => 181 | 11 => 195 | _ => 209
private def f141 : Price := fun i => match i with
  | 0 => 78 | 1 => 78 | 2 => 78 | 3 => 78 | 4 => 96 | 5 => 110 | 6 => 124 | 7 => 138 | 8 => 152 | 9 => 166 | 10 => 180 | 11 => 194 | _ => 208
private def f142 : Price := fun i => match i with
  | 0 => 74 | 1 => 74 | 2 => 74 | 3 => 74 | 4 => 95 | 5 => 109 | 6 => 123 | 7 => 137 | 8 => 151 | 9 => 165 | 10 => 179 | 11 => 193 | _ => 207
private def f143 : Price := fun i => match i with
  | 0 => 76 | 1 => 76 | 2 => 76 | 3 => 76 | 4 => 94 | 5 => 108 | 6 => 122 | 7 => 136 | 8 => 150 | 9 => 164 | 10 => 178 | 11 => 192 | _ => 206
private def f144 : Price := fun i => match i with
  | 0 => 76 | 1 => 76 | 2 => 76 | 3 => 76 | 4 => 94 | 5 => 104 | 6 => 122 | 7 => 132 | 8 => 150 | 9 => 160 | 10 => 178 | 11 => 188 | _ => 206
private def t176 : Rate := .node f144 .dead .dead
private def f145 : Price := fun i => match i with
  | 0 => 75 | 1 => 75 | 2 => 75 | 3 => 75 | 4 => 93 | 5 => 107 | 6 => 121 | 7 => 135 | 8 => 149 | 9 => 163 | 10 => 177 | 11 => 191 | _ => 205
private def f146 : Price := fun i => match i with
  | 0 => 78 | 1 => 78 | 2 => 78 | 3 => 78 | 4 => 92 | 5 => 106 | 6 => 120 | 7 => 134 | 8 => 148 | 9 => 162 | 10 => 176 | 11 => 190 | _ => 204
private def f147 : Price := fun i => match i with
  | 0 => 77 | 1 => 77 | 2 => 77 | 3 => 77 | 4 => 91 | 5 => 105 | 6 => 119 | 7 => 133 | 8 => 147 | 9 => 161 | 10 => 175 | 11 => 189 | _ => 203
private def f148 : Price := fun i => match i with
  | 0 => 72 | 1 => 72 | 2 => 72 | 3 => 72 | 4 => 78 | 5 => 86 | 6 => 86 | 7 => 86 | 8 => 86 | 9 => 86 | 10 => 86 | 11 => 86 | _ => 86
private def t177 : Rate := .node f127 .dead .dead
private def f149 : Price := fun i => match i with
  | 0 => 80 | 1 => 80 | 2 => 80 | 3 => 80 | 4 => 80 | 5 => 80 | 6 => 80 | 7 => 80 | 8 => 80 | 9 => 80 | 10 => 80 | 11 => 80 | _ => 80
private def t178 : Rate := .node f149 .dead .dead
private def t179 : Rate := .node f127 t177 t178
private def t180 : Rate := .node f148 t179 .dead
private def t181 : Rate := .node f74 .dead t180
private def t182 : Rate := .node f147 .dead t181
private def t183 : Rate := .node f146 .dead t182
private def f150 : Price := fun i => match i with
  | 0 => 67 | 1 => 67 | 2 => 67 | 3 => 67 | 4 => 85 | 5 => 103 | 6 => 129 | 7 => 131 | 8 => 157 | 9 => 159 | 10 => 185 | 11 => 187 | _ => 213
private def f151 : Price := fun i => match i with
  | 0 => 64 | 1 => 64 | 2 => 64 | 3 => 64 | 4 => 78 | 5 => 94 | 6 => 106 | 7 => 112 | 8 => 112 | 9 => 112 | 10 => 112 | 11 => 112 | _ => 112
private def t184 : Rate := .node f151 .dead .dead
private def t185 : Rate := .node f42 .dead t184
private def t186 : Rate := .node f150 .dead t185
private def t187 : Rate := .node f63 .dead t186
private def t188 : Rate := .node f62 t187 .dead
private def t189 : Rate := .node f61 .dead t188
private def t190 : Rate := .node f145 t183 t189
private def t191 : Rate := .node f143 t176 t190
private def t192 : Rate := .node f142 t191 .dead
private def f152 : Price := fun i => match i with
  | 0 => 77 | 1 => 77 | 2 => 77 | 3 => 77 | 4 => 92 | 5 => 105 | 6 => 119 | 7 => 133 | 8 => 147 | 9 => 161 | 10 => 175 | 11 => 189 | _ => 203
private def f153 : Price := fun i => match i with
  | 0 => 76 | 1 => 76 | 2 => 76 | 3 => 76 | 4 => 98 | 5 => 104 | 6 => 118 | 7 => 132 | 8 => 146 | 9 => 160 | 10 => 174 | 11 => 188 | _ => 202
private def f154 : Price := fun i => match i with
  | 0 => 75 | 1 => 75 | 2 => 75 | 3 => 75 | 4 => 97 | 5 => 103 | 6 => 117 | 7 => 131 | 8 => 145 | 9 => 159 | 10 => 173 | 11 => 187 | _ => 201
private def f155 : Price := fun i => match i with
  | 0 => 74 | 1 => 74 | 2 => 74 | 3 => 74 | 4 => 96 | 5 => 102 | 6 => 116 | 7 => 130 | 8 => 144 | 9 => 158 | 10 => 172 | 11 => 186 | _ => 200
private def t193 : Rate := .node f155 .dead .dead
private def t194 : Rate := .node f154 t193 .dead
private def f156 : Price := fun i => match i with
  | 0 => 75 | 1 => 75 | 2 => 75 | 3 => 75 | 4 => 88 | 5 => 100 | 6 => 114 | 7 => 128 | 8 => 142 | 9 => 156 | 10 => 170 | 11 => 184 | _ => 198
private def f157 : Price := fun i => match i with
  | 0 => 70 | 1 => 70 | 2 => 70 | 3 => 70 | 4 => 96 | 5 => 106 | 6 => 134 | 7 => 134 | 8 => 162 | 9 => 162 | 10 => 190 | 11 => 190 | _ => 218
private def t195 : Rate := .node f157 .dead .dead
private def t196 : Rate := .node f61 .dead t195
private def t197 : Rate := .node f156 .dead t196
private def t198 : Rate := .node f153 t194 t197
private def f158 : Price := fun i => match i with
  | 0 => 72 | 1 => 72 | 2 => 72 | 3 => 72 | 4 => 98 | 5 => 108 | 6 => 136 | 7 => 136 | 8 => 164 | 9 => 164 | 10 => 192 | 11 => 192 | _ => 220
private def t199 : Rate := .node f158 .dead .dead
private def t200 : Rate := .node f57 .dead t199
private def t201 : Rate := .node f152 t198 t200
private def t202 : Rate := .node f141 t192 t201
private def f159 : Price := fun i => match i with
  | 0 => 29 | 1 => 29 | 2 => 53 | 3 => 77 | 4 => 94 | 5 => 109 | 6 => 123 | 7 => 137 | 8 => 151 | 9 => 165 | 10 => 179 | 11 => 193 | _ => 207
private def f160 : Price := fun i => match i with
  | 0 => 57 | 1 => 57 | 2 => 57 | 3 => 71 | 4 => 97 | 5 => 99 | 6 => 125 | 7 => 127 | 8 => 153 | 9 => 155 | 10 => 181 | 11 => 183 | _ => 209
private def f161 : Price := fun i => match i with
  | 0 => 56 | 1 => 56 | 2 => 56 | 3 => 70 | 4 => 96 | 5 => 98 | 6 => 124 | 7 => 126 | 8 => 152 | 9 => 154 | 10 => 180 | 11 => 182 | _ => 208
private def f162 : Price := fun i => match i with
  | 0 => 56 | 1 => 56 | 2 => 56 | 3 => 66 | 4 => 94 | 5 => 94 | 6 => 122 | 7 => 122 | 8 => 150 | 9 => 150 | 10 => 178 | 11 => 178 | _ => 206
private def t203 : Rate := .node f162 .dead .dead
private def f163 : Price := fun i => match i with
  | 0 => 55 | 1 => 55 | 2 => 55 | 3 => 69 | 4 => 95 | 5 => 97 | 6 => 123 | 7 => 125 | 8 => 151 | 9 => 153 | 10 => 179 | 11 => 181 | _ => 207
private def f164 : Price := fun i => match i with
  | 0 => 54 | 1 => 54 | 2 => 54 | 3 => 68 | 4 => 94 | 5 => 96 | 6 => 122 | 7 => 124 | 8 => 150 | 9 => 152 | 10 => 178 | 11 => 180 | _ => 206
private def f165 : Price := fun i => match i with
  | 0 => 54 | 1 => 54 | 2 => 54 | 3 => 67 | 4 => 94 | 5 => 95 | 6 => 122 | 7 => 123 | 8 => 150 | 9 => 151 | 10 => 178 | 11 => 179 | _ => 206
private def t204 : Rate := .node f96 .dead .dead
private def f166 : Price := fun i => match i with
  | 0 => 60 | 1 => 60 | 2 => 60 | 3 => 60 | 4 => 81 | 5 => 81 | 6 => 109 | 7 => 109 | 8 => 137 | 9 => 137 | 10 => 165 | 11 => 165 | _ => 193
private def f167 : Price := fun i => match i with
  | 0 => 70 | 1 => 70 | 2 => 70 | 3 => 70 | 4 => 70 | 5 => 70 | 6 => 78 | 7 => 78 | 8 => 86 | 9 => 86 | 10 => 94 | 11 => 94 | _ => 102
private def t205 : Rate := .node f167 .dead .dead
private def t206 : Rate := .node f53 .dead t205
private def t207 : Rate := .node f166 .dead t206
private def t208 : Rate := .node f99 .dead t207
private def t209 : Rate := .node f98 t208 .dead
private def t210 : Rate := .node f72 .dead t209
private def t211 : Rate := .node f97 .dead t210
private def t212 : Rate := .node f96 t204 t211
private def t213 : Rate := .node f165 t212 .dead
private def f168 : Price := fun i => match i with
  | 0 => 46 | 1 => 46 | 2 => 46 | 3 => 62 | 4 => 80 | 5 => 90 | 6 => 100 | 7 => 118 | 8 => 128 | 9 => 146 | 10 => 156 | 11 => 174 | _ => 184
private def f169 : Price := fun i => match i with
  | 0 => 76 | 1 => 76 | 2 => 76 | 3 => 76 | 4 => 76 | 5 => 82 | 6 => 82 | 7 => 82 | 8 => 82 | 9 => 82 | 10 => 82 | 11 => 82 | _ => 82
private def t214 : Rate := .node f169 .dead .dead
private def t215 : Rate := .node f78 .dead t214
private def t216 : Rate := .node f168 t215 .dead
private def t217 : Rate := .node f70 .dead t216
private def t218 : Rate := .node f69 .dead t217
private def t219 : Rate := .node f164 t213 t218
private def t220 : Rate := .node f163 t219 .dead
private def t221 : Rate := .node f161 t203 t220
private def t222 : Rate := .node f160 t221 .dead
private def f170 : Price := fun i => match i with
  | 0 => 51 | 1 => 51 | 2 => 51 | 3 => 71 | 4 => 91 | 5 => 107 | 6 => 121 | 7 => 135 | 8 => 149 | 9 => 163 | 10 => 177 | 11 => 191 | _ => 205
private def f171 : Price := fun i => match i with
  | 0 => 74 | 1 => 74 | 2 => 74 | 3 => 74 | 4 => 74 | 5 => 82 | 6 => 82 | 7 => 82 | 8 => 82 | 9 => 82 | 10 => 82 | 11 => 82 | _ => 82
private def f172 : Price := fun i => match i with
  | 0 => 76 | 1 => 76 | 2 => 76 | 3 => 76 | 4 => 76 | 5 => 76 | 6 => 76 | 7 => 76 | 8 => 76 | 9 => 76 | 10 => 76 | 11 => 76 | _ => 76
private def t223 : Rate := .node f172 .dead .dead
private def t224 : Rate := .node f131 .dead t223
private def t225 : Rate := .node f171 t224 .dead
private def t226 : Rate := .node f78 .dead t225
private def t227 : Rate := .node f125 .dead t226
private def t228 : Rate := .node f124 .dead t227
private def f173 : Price := fun i => match i with
  | 0 => 70 | 1 => 70 | 2 => 70 | 3 => 70 | 4 => 91 | 5 => 91 | 6 => 119 | 7 => 119 | 8 => 147 | 9 => 147 | 10 => 175 | 11 => 175 | _ => 203
private def t229 : Rate := .node f173 .dead t39
private def t230 : Rate := .node f79 .dead t229
private def t231 : Rate := .node f92 t230 .dead
private def t232 : Rate := .node f91 .dead t231
private def t233 : Rate := .node f75 t228 t232
private def t234 : Rate := .node f74 .dead t233
private def t235 : Rate := .node f147 t234 .dead
private def t236 : Rate := .node f146 t235 .dead
private def t237 : Rate := .node f170 t236 .dead
private def t238 : Rate := .node f115 t222 t237
private def t239 : Rate := .node f7 .dead .dead
private def t240 : Rate := .node f159 t238 t239
private def t241 : Rate := .node f34 .dead t240
private def t242 : Rate := .node f140 t202 t241
private def t243 : Rate := .node f110 t175 t242
private def f174 : Price := fun i => match i with
  | 0 => 31 | 1 => 31 | 2 => 49 | 3 => 67 | 4 => 85 | 5 => 108 | 6 => 113 | 7 => 122 | 8 => 122 | 9 => 122 | 10 => 122 | 11 => 122 | _ => 122
private def f175 : Price := fun i => match i with
  | 0 => 30 | 1 => 30 | 2 => 56 | 3 => 82 | 4 => 100 | 5 => 122 | 6 => 128 | 7 => 156 | 8 => 156 | 9 => 184 | 10 => 184 | 11 => 212 | _ => 212
private def f176 : Price := fun i => match i with
  | 0 => 30 | 1 => 30 | 2 => 49 | 3 => 70 | 4 => 79 | 5 => 107 | 6 => 107 | 7 => 135 | 8 => 135 | 9 => 163 | 10 => 163 | 11 => 168 | _ => 168
private def f177 : Price := fun i => match i with
  | 0 => 94 | 1 => 94 | 2 => 94 | 3 => 94 | 4 => 94 | 5 => 116 | 6 => 122 | 7 => 150 | 8 => 150 | 9 => 178 | 10 => 178 | 11 => 206 | _ => 206
private def t244 : Rate := .node f177 .dead .dead
private def f178 : Price := fun i => match i with
  | 0 => 73 | 1 => 73 | 2 => 73 | 3 => 73 | 4 => 73 | 5 => 101 | 6 => 101 | 7 => 129 | 8 => 129 | 9 => 157 | 10 => 157 | 11 => 185 | _ => 185
private def t245 : Rate := .node f178 .dead t27
private def t246 : Rate := .node f106 .dead t245
private def t247 : Rate := .node f176 t244 t246
private def t248 : Rate := .node f175 t247 .dead
private def f179 : Price := fun i => match i with
  | 0 => 46 | 1 => 46 | 2 => 46 | 3 => 64 | 4 => 79 | 5 => 107 | 6 => 107 | 7 => 135 | 8 => 135 | 9 => 163 | 10 => 163 | 11 => 191 | _ => 191
private def t249 : Rate := .node f26 .dead .dead
private def t250 : Rate := .node f179 .dead t249
private def t251 : Rate := .node f102 .dead t250
private def t252 : Rate := .node f174 t248 t251
private def f180 : Price := fun i => match i with
  | 0 => 31 | 1 => 31 | 2 => 55 | 3 => 76 | 4 => 96 | 5 => 104 | 6 => 129 | 7 => 132 | 8 => 157 | 9 => 160 | 10 => 185 | 11 => 188 | _ => 213
private def f181 : Price := fun i => match i with
  | 0 => 29 | 1 => 29 | 2 => 59 | 3 => 73 | 4 => 99 | 5 => 101 | 6 => 127 | 7 => 129 | 8 => 155 | 9 => 157 | 10 => 183 | 11 => 185 | _ => 211
private def f182 : Price := fun i => match i with
  | 0 => 28 | 1 => 28 | 2 => 58 | 3 => 72 | 4 => 98 | 5 => 100 | 6 => 126 | 7 => 128 | 8 => 154 | 9 => 156 | 10 => 182 | 11 => 184 | _ => 210
private def f183 : Price := fun i => match i with
  | 0 => 28 | 1 => 28 | 2 => 58 | 3 => 68 | 4 => 96 | 5 => 96 | 6 => 124 | 7 => 124 | 8 => 152 | 9 => 152 | 10 => 180 | 11 => 180 | _ => 208
private def t253 : Rate := .node f183 .dead .dead
private def f184 : Price := fun i => match i with
  | 0 => 27 | 1 => 27 | 2 => 57 | 3 => 71 | 4 => 97 | 5 => 99 | 6 => 125 | 7 => 127 | 8 => 153 | 9 => 155 | 10 => 181 | 11 => 183 | _ => 209
private def f185 : Price := fun i => match i with
  | 0 => 56 | 1 => 56 | 2 => 56 | 3 => 69 | 4 => 96 | 5 => 97 | 6 => 124 | 7 => 125 | 8 => 152 | 9 => 153 | 10 => 180 | 11 => 181 | _ => 208
private def f186 : Price := fun i => match i with
  | 0 => 68 | 1 => 68 | 2 => 68 | 3 => 68 | 4 => 96 | 5 => 96 | 6 => 124 | 7 => 124 | 8 => 152 | 9 => 152 | 10 => 180 | 11 => 180 | _ => 208
private def t254 : Rate := .node f186 .dead .dead
private def f187 : Price := fun i => match i with
  | 0 => 67 | 1 => 67 | 2 => 67 | 3 => 67 | 4 => 95 | 5 => 95 | 6 => 123 | 7 => 123 | 8 => 151 | 9 => 151 | 10 => 179 | 11 => 179 | _ => 207
private def f188 : Price := fun i => match i with
  | 0 => 62 | 1 => 62 | 2 => 62 | 3 => 62 | 4 => 83 | 5 => 83 | 6 => 111 | 7 => 111 | 8 => 139 | 9 => 139 | 10 => 167 | 11 => 167 | _ => 195
private def f189 : Price := fun i => match i with
  | 0 => 72 | 1 => 72 | 2 => 72 | 3 => 72 | 4 => 72 | 5 => 72 | 6 => 80 | 7 => 80 | 8 => 88 | 9 => 88 | 10 => 96 | 11 => 96 | _ => 104
private def t255 : Rate := .node f189 .dead .dead
private def t256 : Rate := .node f51 .dead t255
private def t257 : Rate := .node f188 .dead t256
private def t258 : Rate := .node f72 .dead t257
private def t259 : Rate := .node f97 t258 .dead
private def t260 : Rate := .node f96 .dead t259
private def t261 : Rate := .node f187 .dead t260
private def t262 : Rate := .node f186 t254 t261
private def t263 : Rate := .node f185 t262 .dead
private def f190 : Price := fun i => match i with
  | 0 => 48 | 1 => 48 | 2 => 48 | 3 => 64 | 4 => 82 | 5 => 92 | 6 => 102 | 7 => 120 | 8 => 130 | 9 => 148 | 10 => 158 | 11 => 176 | _ => 186
private def f191 : Price := fun i => match i with
  | 0 => 78 | 1 => 78 | 2 => 78 | 3 => 78 | 4 => 78 | 5 => 84 | 6 => 84 | 7 => 84 | 8 => 84 | 9 => 84 | 10 => 84 | 11 => 84 | _ => 84
private def t264 : Rate := .node f191 .dead .dead
private def t265 : Rate := .node f124 .dead t264
private def t266 : Rate := .node f190 t265 .dead
private def t267 : Rate := .node f68 .dead t266
private def t268 : Rate := .node f67 .dead t267
private def t269 : Rate := .node f161 t263 t268
private def f192 : Price := fun i => match i with
  | 0 => 54 | 1 => 54 | 2 => 54 | 3 => 70 | 4 => 96 | 5 => 98 | 6 => 126 | 7 => 126 | 8 => 154 | 9 => 154 | 10 => 182 | 11 => 182 | _ => 210
private def t270 : Rate := .node f192 .dead t16
private def t271 : Rate := .node f84 .dead t270
private def t272 : Rate := .node f184 t269 t271
private def t273 : Rate := .node f182 t253 t272
private def t274 : Rate := .node f181 t273 .dead
private def f193 : Price := fun i => match i with
  | 0 => 29 | 1 => 29 | 2 => 53 | 3 => 73 | 4 => 93 | 5 => 109 | 6 => 123 | 7 => 137 | 8 => 151 | 9 => 165 | 10 => 179 | 11 => 193 | _ => 207
private def f194 : Price := fun i => match i with
  | 0 => 72 | 1 => 72 | 2 => 72 | 3 => 72 | 4 => 93 | 5 => 107 | 6 => 121 | 7 => 135 | 8 => 149 | 9 => 163 | 10 => 177 | 11 => 191 | _ => 205
private def f195 : Price := fun i => match i with
  | 0 => 74 | 1 => 74 | 2 => 74 | 3 => 74 | 4 => 92 | 5 => 102 | 6 => 120 | 7 => 130 | 8 => 148 | 9 => 158 | 10 => 176 | 11 => 186 | _ => 204
private def t275 : Rate := .node f195 .dead .dead
private def f196 : Price := fun i => match i with
  | 0 => 70 | 1 => 70 | 2 => 70 | 3 => 70 | 4 => 76 | 5 => 84 | 6 => 84 | 7 => 84 | 8 => 84 | 9 => 84 | 10 => 84 | 11 => 84 | _ => 84
private def t276 : Rate := .node f129 .dead .dead
private def f197 : Price := fun i => match i with
  | 0 => 78 | 1 => 78 | 2 => 78 | 3 => 78 | 4 => 78 | 5 => 78 | 6 => 78 | 7 => 78 | 8 => 78 | 9 => 78 | 10 => 78 | 11 => 78 | _ => 78
private def t277 : Rate := .node f197 .dead .dead
private def t278 : Rate := .node f129 t276 t277
private def t279 : Rate := .node f196 t278 .dead
private def t280 : Rate := .node f76 .dead t279
private def t281 : Rate := .node f75 .dead t280
private def t282 : Rate := .node f74 .dead t281
private def f198 : Price := fun i => match i with
  | 0 => 72 | 1 => 72 | 2 => 72 | 3 => 72 | 4 => 93 | 5 => 93 | 6 => 121 | 7 => 121 | 8 => 149 | 9 => 149 | 10 => 177 | 11 => 177 | _ => 205
private def f199 : Price := fun i => match i with
  | 0 => 84 | 1 => 84 | 2 => 84 | 3 => 84 | 4 => 84 | 5 => 84 | 6 => 112 | 7 => 112 | 8 => 140 | 9 => 140 | 10 => 168 | 11 => 168 | _ => 196
private def t283 : Rate := .node f199 .dead .dead
private def t284 : Rate := .node f44 .dead t283
private def t285 : Rate := .node f198 .dead t284
private def t286 : Rate := .node f91 .dead t285
private def t287 : Rate := .node f90 t286 .dead
private def t288 : Rate := .node f89 .dead t287
private def t289 : Rate := .node f147 t282 t288
private def t290 : Rate := .node f146 t275 t289
private def t291 : Rate := .node f194 t290 .dead
private def f200 : Price := fun i => match i with
  | 0 => 75 | 1 => 75 | 2 => 75 | 3 => 75 | 4 => 90 | 5 => 103 | 6 => 117 | 7 => 131 | 8 => 145 | 9 => 159 | 10 => 173 | 11 => 187 | _ => 201
private def f201 : Price := fun i => match i with
  | 0 => 73 | 1 => 73 | 2 => 73 | 3 => 73 | 4 => 86 | 5 => 98 | 6 => 112 | 7 => 126 | 8 => 140 | 9 => 154 | 10 => 168 | 11 => 182 | _ => 196
private def f202 : Price := fun i => match i with
  | 0 => 68 | 1 => 68 | 2 => 68 | 3 => 68 | 4 => 94 | 5 => 104 | 6 => 132 | 7 => 132 | 8 => 160 | 9 => 160 | 10 => 188 | 11 => 188 | _ => 216
private def t292 : Rate := .node f202 .dead .dead
private def t293 : Rate := .node f63 .dead t292
private def t294 : Rate := .node f201 .dead t293
private def t295 : Rate := .node f155 .dead t294
private def f203 : Price := fun i => match i with
  | 0 => 70 | 1 => 70 | 2 => 70 | 3 => 70 | 4 => 96 | 5 => 98 | 6 => 126 | 7 => 126 | 8 => 154 | 9 => 154 | 10 => 182 | 11 => 182 | _ => 210
private def t296 : Rate := .node f203 .dead .dead
private def t297 : Rate := .node f59 .dead t296
private def t298 : Rate := .node f200 t295 t297
private def t299 : Rate := .node f143 t291 t298
private def f204 : Price := fun i => match i with
  | 0 => 56 | 1 => 56 | 2 => 56 | 3 => 75 | 4 => 100 | 5 => 107 | 6 => 135 | 7 => 135 | 8 => 163 | 9 => 163 | 10 => 191 | 11 => 191 | _ => 219
private def f205 : Price := fun i => match i with
  | 0 => 69 | 1 => 69 | 2 => 69 | 3 => 69 | 4 => 96 | 5 => 97 | 6 => 125 | 7 => 125 | 8 => 153 | 9 => 153 | 10 => 181 | 11 => 181 | _ => 209
private def f206 : Price := fun i => match i with
  | 0 => 58 | 1 => 58 | 2 => 58 | 3 => 58 | 4 => 79 | 5 => 79 | 6 => 107 | 7 => 107 | 8 => 135 | 9 => 135 | 10 => 163 | 11 => 163 | _ => 191
private def f207 : Price := fun i => match i with
  | 0 => 68 | 1 => 68 | 2 => 68 | 3 => 68 | 4 => 68 | 5 => 68 | 6 => 76 | 7 => 76 | 8 => 84 | 9 => 84 | 10 => 92 | 11 => 92 | _ => 100
private def t300 : Rate := .node f207 .dead .dead
private def t301 : Rate := .node f55 .dead t300
private def t302 : Rate := .node f206 .dead t301
private def t303 : Rate := .node f139 .dead t302
private def t304 : Rate := .node f138 t303 .dead
private def t305 : Rate := .node f99 .dead t304
private def t306 : Rate := .node f98 .dead t305
private def t307 : Rate := .node f72 t69 t306
private def t308 : Rate := .node f97 t307 .dead
private def t309 : Rate := .node f72 .dead t159
private def t310 : Rate := .node f97 .dead t309
private def t311 : Rate := .node f96 t308 t310
private def t312 : Rate := .node f187 t311 .dead
private def t313 : Rate := .node f186 t69 t312
private def t314 : Rate := .node f205 t313 .dead
private def t315 : Rate := .node f59 t314 .dead
private def t316 : Rate := .node f204 t315 t2
private def t317 : Rate := .node f36 .dead t316
private def t318 : Rate := .node f193 t299 t317
private def t319 : Rate := .node f112 t274 t318
private def f208 : Price := fun i => match i with
  | 0 => 86 | 1 => 86 | 2 => 86 | 3 => 86 | 4 => 86 | 5 => 92 | 6 => 100 | 7 => 100 | 8 => 100 | 9 => 100 | 10 => 100 | 11 => 100 | _ => 100
private def f209 : Price := fun i => match i with
  | 0 => 86 | 1 => 86 | 2 => 86 | 3 => 86 | 4 => 86 | 5 => 96 | 6 => 96 | 7 => 124 | 8 => 124 | 9 => 138 | 10 => 138 | 11 => 138 | _ => 138
private def t320 : Rate := .node f209 .dead .dead
private def t321 : Rate := .node f177 t320 .dead
private def t322 : Rate := .node f208 t321 .dead
private def f210 : Price := fun i => match i with
  | 0 => 94 | 1 => 94 | 2 => 94 | 3 => 94 | 4 => 94 | 5 => 112 | 6 => 122 | 7 => 140 | 8 => 150 | 9 => 168 | 10 => 178 | 11 => 196 | _ => 206
private def t323 : Rate := .node f210 .dead .dead
private def t324 : Rate := .node f5 t322 t323
private def t325 : Rate := .node f180 t319 t324
private def t326 : Rate := .node f3 t252 t325
private def t327 : Rate := .node f109 t243 t326
private def t328 : Rate := .node f1 t128 t327
def rate : Rate := t328


end LangtonsAnt.StripFour.Tariff
