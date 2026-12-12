import ScaleCorners

/-!
# Variable-precision catalogues

A shape records two exponents per discrepancy, allowing zero for a
coordinate fixed by the pose. All shapes of length at most k and total
cost at most d fit a catalogue of size at most 2^(2*k+d). At a fixed
shape the coordinates have at most (3*B)^d possibilities.
-/
namespace LangtonsAnt.Hamming.Scales

def shapes : Nat → Nat → List Shape
  | 0, _ => [[]]
  | k+1, d => [] :: (List.range (d+1)).flatMap fun i =>
    (List.range (i+1)).flatMap fun j =>
      (shapes k j).map fun a => (d-i,i-j)::a

theorem mem_shapes {a : Shape} {k d : Nat} :
    a ∈ shapes k d ↔ a.length ≤ k ∧ cost a ≤ d := by
  induction k generalizing d a with
  | zero =>
    cases a <;> simp [shapes,cost]
  | succ k ih =>
    cases a with
    | nil => simp [shapes,cost]
    | cons t a =>
      have he (s : Nat × Nat) (b : Shape) : cost (s::b) = s.1+s.2+cost b := by
        simp [cost]
      simp only [shapes,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,
        List.mem_range,List.mem_map,List.cons.injEq,List.length_cons,he]
      constructor
      · rintro ⟨i,hi,j,hj,b,hb,ht,rfl⟩
        obtain ⟨hl,hc⟩ := ih.mp hb
        subst t
        simp only []
        omega
      · rintro ⟨hl,hc⟩
        exact ⟨d-t.1,by omega,d-t.1-t.2,by omega,a,ih.mpr ⟨by omega,by omega⟩,
          Prod.ext (by simp only [];omega) (by simp only [];omega),rfl⟩

private theorem geo {α : Type} (f : Nat → List α) (e d : Nat)
    (h : ∀ j ≤ d, (f j).length ≤ 2^(e+j)) :
    ((List.range (d+1)).flatMap f).length + 1 ≤ 2^(e+d+1) := by
  induction d with
  | zero =>
    have := h 0 (Nat.le_refl _)
    have hp : 0 < 2^(e+0) := Nat.pow_pos (by decide)
    simp only [Nat.add_zero] at this hp ⊢
    rw [Nat.pow_succ]
    change (([0] : List Nat).flatMap f).length + 1 ≤ _
    rw [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    omega
  | succ d ih =>
    have ht := ih (fun i hi => h i (by omega))
    have hm := h (d+1) (Nat.le_refl _)
    rw [List.range_succ,List.flatMap_append,List.length_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Nat.pow_succ,← Nat.add_assoc e d 1]
    rw [← Nat.add_assoc] at hm
    omega

theorem shapes_length (k d : Nat) : (shapes k d).length ≤ 2^(2*k+d) := by
  induction k generalizing d with
  | zero =>
    exact Nat.pow_pos (by decide)
  | succ k ih =>
    rw [shapes,List.length_cons,show 2*(k+1)+d = (2*k+1)+d+1 by omega]
    apply geo
    intro i _
    have h := geo (fun j => (shapes k j).map (fun a => (d-i,i-j)::a)) (2*k) i
      (fun j _ => by rw [List.length_map];exact ih j)
    rw [show 2*k+1+i = 2*k+i+1 by omega]
    exact Nat.le_trans (Nat.le_succ _) h

private def axis (x : Int) (B e : Nat) : List Int :=
  if e = 0 then [x]
  else (List.range (2*B^e+1)).map fun i : Nat => x+(i:Int)-(B^e : Nat)

private theorem axis_length (x : Int) {B : Nat} (hB : 0 < B) (e : Nat) :
    (axis x B e).length ≤ (3*B)^e := by
  by_cases he : e = 0
  · simp [axis,he]
  · have hp : 0 < B^e := Nat.pow_pos hB
    have ht : 3 ≤ 3^e := Nat.pow_le_pow_right (n := 3) (by decide) (show 1 ≤ e by omega)
    rw [axis,ite_eq_right he,List.length_map,List.length_range,Nat.mul_pow]
    have := Nat.mul_le_mul_right (B^e) ht
    omega

private theorem in_axis {x y : Int} {B e : Nat} (he : 0 < e) (h : (y-x).natAbs ≤ B^e) :
    y ∈ axis x B (if y = x then 0 else e) := by
  by_cases hx : y = x
  · simp [axis,hx]
  rw [ite_eq_right hx,axis,ite_eq_right (by omega : e ≠ 0)]
  exact List.mem_map.mpr ⟨(y-x+(B^e : Nat)).toNat,List.mem_range.mpr (by omega),by omega⟩

def patterns (p : Point) (B : Nat) : Shape → List (List Point)
  | [] => [[]]
  | (x,y)::a => (Anchor.grid (axis p.1 B x) (axis p.2 B y)).flatMap fun q =>
    (patterns p B a).map fun xs => q::xs

theorem in_patterns {p : Point} {B : Nat} {zs : List Tag}
    (h : ∀ z ∈ zs, 0 < z.2 ∧ Near (B^z.2) z.1 p) :
    zs.map Prod.fst ∈ patterns p B (zs.map (price p)) := by
  induction zs with
  | nil => simp [patterns]
  | cons z zs ih =>
    obtain ⟨he,hx,hy⟩ := h z (by simp)
    rw [List.map_cons,List.map_cons,price,patterns]
    exact List.mem_flatMap.mpr ⟨z.1,Anchor.grid_mem (in_axis he hx) (in_axis he hy),
      List.mem_map.mpr ⟨_,ih (fun a ha => h _ (by simp [ha])),rfl⟩⟩

private theorem block_size (xs : List Point) (ys : List (List Point)) :
    (xs.flatMap fun q => ys.map (fun zs => q::zs)).length = xs.length*ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,
      Nat.add_comm]

theorem patterns_length (p : Point) {B : Nat} (hB : 0 < B) (a : Shape) :
    (patterns p B a).length ≤ (3*B)^cost a := by
  induction a with
  | nil => simp [patterns,cost]
  | cons t a ih =>
    obtain ⟨x,y⟩ := t
    have he : cost ((x,y)::a) = x+y+cost a := by simp [cost]
    rw [patterns,block_size,Anchor.grid_length,he,Nat.pow_add,Nat.pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (axis_length _ hB x) (axis_length _ hB y)) ih

end LangtonsAnt.Hamming.Scales
