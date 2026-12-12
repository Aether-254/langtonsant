import RankedPacked

namespace LangtonsAnt.RankPorts.Packed.Bulk

def width (n : Nat) := 17*n

def stride (n : Nat) := 2 ^ width n

def spread (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 1 + (spread n k <<< width n)

def pack (n : Nat) : Table → Nat
  | [] => 0
  | r::rs => r + (pack n rs <<< width n)

def extract (n i u : Nat) := (u >>> (width n*i)) &&& (stride n-1)

def unpack (n u : Nat) : Table :=
  (List.range n).map fun i => extract n i u

def liftCol (c j u : Nat) := (u &&& ((131071*c) <<< (17*j))) >>> (17*j)

def advanceAll (h c p col u : Nat) :=
  let all := h*c
  let d := 49152*all + h*col + c*p - u
  u + delta all d

def relax (n h c j u : Nat) :=
  advanceAll h c (extract n j u) (liftCol c j u) u

def steps (n h c : Nat) : Nat → Nat → Nat
  | 0, u => u
  | j+1, u => steps n h c j (relax n h c j u)

def close (m : Table) : Table :=
  let n := m.length
  unpack n (steps n (ones n) (spread n n) n (pack n m))



theorem base_eq (n : Nat) : stride n = 131071*ones n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : stride (n+1) = stride n * 131072 := by
      rw [stride, width, Nat.mul_succ, Nat.pow_add]
      rfl
    rw [h, ones, ih]
    omega

theorem s_pos (n : Nat) : 0 < stride n := by rw [base_eq]; omega

theorem spread_succ (n i : Nat) : spread n (i+1) = 1 + stride n*spread n i := by
  rw [spread, Nat.shiftLeft_eq, Nat.mul_comm]
  rfl

theorem pack_cons (n r : Nat) (rs : Table) : pack n (r::rs) = r + stride n * pack n rs := by
  rw [pack, Nat.shiftLeft_eq, Nat.mul_comm]
  rfl

theorem splitAnd {n x y : Nat} (hx : x < stride n) (hy : y < stride n) (xs ys : Nat) :
    ((x + stride n*xs) &&& (y + stride n*ys)) = (x &&& y) + stride n*(xs &&& ys) := by
  have h := Nat.mod_add_div ((x + stride n*xs) &&& (y + stride n*ys)) (2^width n)
  rw [Nat.and_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h
  change ((x + stride n*xs)%stride n &&& (y + stride n*ys)%stride n) +
    stride n * (((x + stride n*xs)/stride n) &&& ((y + stride n*ys)/stride n)) = _ at h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.add_mul_div_left _ _ (s_pos _),
    Nat.add_mul_div_left _ _ (s_pos _), Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy,
    Nat.zero_add, Nat.zero_add] at h
  exact h.symm

theorem guard_eq (n k : Nat) : ∃ x, (k &&& (65536*n)) = 65536*x := by
  refine ⟨(k &&& (65536*n))/65536, ?_⟩
  have hm : (k &&& (65536*n)) % 65536 = 0 := by
    rw [show 65536 = 2^16 by decide, Nat.and_mod_two_pow, Nat.mul_mod_right, Nat.and_zero]
  have := Nat.mod_add_div (k &&& (65536*n)) 65536
  omega

theorem splitDelta {n d : Nat} (hd : d < stride n) (u ds : Nat) :
    delta (ones n + stride n*u) (d + stride n*ds) =
      delta (ones n) d + stride n * delta u ds := by
  have hx : 65536*ones n < stride n := by rw [base_eq]; omega
  obtain ⟨x, hx'⟩ := guard_eq (ones n) d
  obtain ⟨y, hy'⟩ := guard_eq u ds
  have h₁ : 65536*x ≤ 65536*ones n := hx' ▸ Nat.and_le_right
  have h₂ : x * 65535 < stride n := by omega
  unfold delta
  rw [Nat.mul_add, Nat.mul_left_comm 65536 (stride n), splitAnd hd hx, hx', hy',
    Nat.mul_left_comm (stride n) 65536, ← Nat.mul_add, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show 2^16=65536 by decide,
    Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide),
    Nat.mul_div_cancel_left _ (by decide), Nat.add_mul, Nat.mul_assoc, splitAnd hd h₂]

theorem lowMask (u i : Nat) :
    (u &&& (131071 <<< (17*i))) = digit u i * 2^(17*i) := by
  have h := Nat.mod_add_div (u &&& (131071 <<< (17*i))) (2^(17*i))
  rw [Nat.and_mod_two_pow, Nat.shiftLeft_eq, Nat.mul_mod_left,
    Nat.and_zero, Nat.zero_add, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.shiftRight_eq_div_pow _ (17*i), Nat.shiftRight_eq_div_pow _ (17*i),
    Nat.mul_div_cancel _ (Nat.pow_pos (by decide)), Nat.mul_comm (2^(17*i))] at h
  rw [digit, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  exact h.symm

theorem mask_lt {n i : Nat} (hi : i < n) : (131071 <<< (17*i)) < stride n := by
  have h : 2^(17*(i+1)) ≤ stride n :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 17 hi)
  rw [Nat.mul_succ, Nat.pow_add, show 2^17=131072 by decide] at h
  have hp : 0 < 2^(17*i) := Nat.pow_pos (by decide)
  rw [Nat.shiftLeft_eq]
  omega

def Good (n : Nat) (m : Table) := ∀ r ∈ m, r ≤ 32768*ones n

theorem Good.lt {n : Nat} {m : Table} (h : Good n m) {r : Nat} (hr : r ∈ m) :
    r < stride n := by
  have := h r hr
  rw [base_eq]
  omega

theorem Good.tail {n r : Nat} {m : Table} (h : Good n (r::m)) : Good n m :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem Good.mask_eq {n i : Nat} (hi : i < n) {m : Table} (h : Good n m) :
    (pack n m &&& ((131071 <<< (17*i))*spread n m.length)) =
      pack n (m.map (fun r => digit r i))*2^(17*i) := by
  induction m with
  | nil => simp [pack, spread]
  | cons r rs ih =>
    rw [pack_cons, List.length_cons, spread_succ, Nat.mul_add, Nat.mul_one,
      Nat.mul_left_comm _ (stride n), splitAnd (h.lt List.mem_cons_self) (mask_lt hi),
      lowMask, ih h.tail, List.map_cons, pack_cons, Nat.add_mul, Nat.mul_assoc]

theorem Good.liftCol_eq {n i : Nat} (hi : i < n) {m : Table} (h : Good n m) :
    liftCol (spread n m.length) i (pack n m) = pack n (m.map (fun r => digit r i)) := by
  have he : ((131071*spread n m.length) <<< (17*i)) =
      (131071 <<< (17*i))*spread n m.length := by
    simp only [Nat.shiftLeft_eq]; ac_rfl
  rw [liftCol, he, h.mask_eq hi, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

theorem Good.extract_eq {n i : Nat} {m : Table} (h : Good n m) (hi : i < m.length) :
    extract n i (pack n m) = pick m i 0 := by
  induction m generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    have hr := h.lt (r := r) List.mem_cons_self
    cases i with
    | zero =>
      rw [extract, Nat.mul_zero, Nat.shiftRight_zero, pack_cons, stride,
        Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show r < 2^width n from hr)]
      rfl
    | succ i =>
      rw [extract, Nat.mul_succ, Nat.add_comm _ (width n), Nat.shiftRight_add,
        Nat.shiftRight_eq_div_pow _ (width n), pack_cons, ← stride,
        Nat.add_mul_div_left _ _ (s_pos _), Nat.div_eq_of_lt hr, Nat.zero_add]
      exact ih h.tail (by simpa using hi)

theorem Good.unpack_pack {n : Nat} {m : Table} (h : Good n m) (he : m.length = n) :
    unpack n (pack n m) = m := by
  apply List.ext_getElem
  · simp [unpack, he]
  · intro i hi hj
    simp only [unpack, List.getElem_map, List.getElem_range, h.extract_eq hj, pick_eq hj]

end LangtonsAnt.RankPorts.Packed.Bulk
