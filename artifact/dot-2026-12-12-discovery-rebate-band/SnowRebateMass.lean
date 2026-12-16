import SnowCollarEntry

/-!
# Repeat times and a restricted set of first visits

Choose a Boolean region on lattice sites, fixed through a cut.
Every lost repeat is charged even outside the region. Within
the region we also charge lost first visits, once per site.
No alternation of successive read colors at a site is assumed.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate
open scoped Classical
variable {s c : Path} {i n m N : Nat} {z : Point}

noncomputable def sites (s : Path) : Nat → List Point
  | 0 => []
  | k+1 => if s.Old k then sites s k else s.p k :: sites s k

theorem mem : z ∈ sites s N ↔ ∃ j, j<N ∧ s.p j=z := by
  induction N with
  | zero => simp [sites]
  | succ N ih =>
    rw [sites]
    split
    next he =>
      obtain ⟨l,hl,hh⟩ := he
      rw [ih]
      constructor
      · rintro ⟨j,hj,h⟩;exact ⟨j,by omega,h⟩
      rintro ⟨j,hj,h⟩
      by_cases he : j=N
      · subst j;exact ⟨l,hl,hh.trans h⟩
      exact ⟨j,by omega,h⟩
    next =>
      rw [List.mem_cons,ih]
      constructor
      · rintro (rfl|⟨j,hj,h⟩)
        · exact ⟨N,by omega,rfl⟩
        exact ⟨j,by omega,h⟩
      rintro ⟨j,hj,h⟩
      by_cases he : j=N
      · subst j;exact .inl h.symm
      exact .inr ⟨j,by omega,h⟩

theorem distinct (s : Path) (N : Nat) : (sites s N).Nodup := by
  induction N with
  | zero => exact List.nodup_nil
  | succ N ih =>
    rw [sites]
    split
    · exact ih
    next he =>
      rw [List.nodup_cons,mem]
      exact ⟨he,ih⟩

theorem length (s : Path) (N : Nat) : ((sites s N).length:Int) + s.spent N=(N:Int) := by
  unfold Path.spent
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [sites,total,Path.back]
    by_cases h : s.Old N
    · rw [ite_eq_left h,ite_eq_left h];omega
    rw [ite_eq_right h,ite_eq_right h,List.length_cons];omega

noncomputable def mass (a : Point → Bool) (s : Path) (N : Nat) : Int :=
  ((sites s N).filter a).length

theorem mass_ge (a : Point → Bool) (s : Path) (N : Nat) : 0≤mass a s N := by
  unfold mass;omega

theorem kept (a : Point → Bool) (s : Path) (N : Nat) :
    ((sites s N).filter a).Nodup := by
  have hh := distinct s N
  unfold List.Nodup at hh ⊢
  exact hh.filter _

theorem mono (a : Point → Bool) (h : c.Supported m s N) :
    mass a c m ≤ mass a s N := by
  unfold mass
  apply Int.ofNat_le.mpr
  apply (kept _ c m).length_le_of_subset
  intro p hp
  rw [List.mem_filter,mem] at hp ⊢
  obtain ⟨⟨k,hk,he⟩,ha⟩ := hp
  obtain ⟨j,hj,hh⟩ := h k hk
  exact ⟨⟨j,hj,hh.symm.trans he⟩,ha⟩

theorem complement (a : Point → Bool) (s : Path) (N : Nat) :
    s.spent N + mass a s N + mass (fun z => !(a z)) s N=(N:Int) := by
  have hh (ps : List Point) :
      (ps.filter a).length+(ps.filter (fun z => !(a z))).length=ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      cases he : a p <;> simp [List.filter,he] <;> omega
  have := hh (sites s N)
  have := length s N
  unfold mass
  omega

#print axioms mem
#print axioms distinct
#print axioms mono
#print axioms complement
end LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate

/-!
# Charging a deleted interval exactly once

A deleted query in a chosen subinterval [l,l+d) of the loop
either contributes a lost repeat, or its site disappears and
contributes lost local mass. We compare counts by retaining all
outside-region sites except the two complementary pieces.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate
variable {s : Path} {i n l d : Nat}

def slice (s : Path) (l d : Nat) : List Point :=
  (List.range d).map fun j => s.p (l+j)

theorem contains {k : Nat} (s : Path) (l d : Nat) (ha : l≤k) (hb : k<l+d) :
    s.p k ∈ slice s l d := by
  exact List.mem_map.mpr ⟨k-l,List.mem_range.mpr (by omega),by rw [Nat.add_sub_of_le ha]⟩

theorem outside_mass (h : s.Knot i n) (m : Nat) (a : Point → Bool)
    (hd : l+d≤n+2)
    (hr : ∀ k, l≤k → k<l+d → a (s.p (i+k))=true) :
    mass (fun z => !(a z)) s (i+(n+2)+1+m) ≤
      mass (fun z => !(a z)) h.remain (i+1+m) + (n:Int)+2-d := by
  let out : Point → Bool := fun z => !(a z)
  let ps := (sites h.remain (i+1+m)).filter out
  have hc : ((sites s (i+(n+2)+1+m)).filter out).length ≤
      (ps ++ (slice s i l ++ slice s (i+(l+d)) (n+2-(l+d)))).length := by
    apply (kept _ _ _).length_le_of_subset
    intro z hz
    rw [List.mem_filter,mem] at hz
    obtain ⟨⟨k,hk,rfl⟩,ho⟩ := hz
    rw [List.mem_append,List.mem_append]
    by_cases ha : k<i
    · exact Or.inl (List.mem_filter.mpr ⟨mem.mpr
        ⟨k,by omega,h.before_pos (by omega)⟩,ho⟩)
    by_cases hb : i+(n+2)≤k
    · have he : h.remain.p (k-(n+2))=s.p k := by
        rw [h.tail_pos (by omega : i≤k-(n+2)),Nat.sub_add_cancel (by omega : n+2≤k)]
      exact Or.inl (List.mem_filter.mpr ⟨mem.mpr ⟨k-(n+2),by omega,he⟩,ho⟩)
    by_cases ht : k<i+l
    · exact .inr (.inl (contains s _ _ (by omega) ht))
    by_cases hu : i+(l+d)≤k
    · exact .inr (.inr (contains s _ _ hu (by omega)))
    have hh := hr (k-i) (by omega) (by omega)
    rw [Nat.add_sub_of_le (by omega : i≤k)] at hh
    simp [out,hh] at ho
  simp only [List.length_append,slice,List.length_map,List.length_range,ps,out] at hc
  unfold mass
  omega

theorem local_charge (h : s.Knot i n) (m : Nat) (a : Point → Bool)
    (hd : l+d≤n+2)
    (hr : ∀ k, l≤k → k<l+d → a (s.p (i+k))=true) :
    h.remain.spent (i+1+m) + mass a h.remain (i+1+m) + d ≤
      s.spent (i+(n+2)+1+m) + mass a s (i+(n+2)+1+m) := by
  have hh := outside_mass h m a hd hr
  have hs := complement a s (i+(n+2)+1+m)
  have hc := complement a h.remain (i+1+m)
  omega

#print axioms outside_mass
#print axioms local_charge
end LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate

/-!
# The explicit finite rectangle used for a fixed viewpoint
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate

def zone (q : Point) (x y : Nat) (z : Point) :=
  decide (q.1-x≤z.1 ∧ z.1≤q.1+x ∧ q.2-y≤z.2 ∧ z.2≤q.2+y)

def column (q : Point) (x y i : Nat) :=
  (List.range (2*y+1)).map fun (j : Nat) => ((q.1-x+i,q.2-y+j) : Point)

def grid (q : Point) (x y : Nat) :=
  (List.range (2*x+1)).flatMap (column q x y)

theorem area (q : Point) (x y : Nat) : (grid q x y).length=(2*x+1)*(2*y+1) := by
  have hh (xs : List Nat) : (xs.flatMap (column q x y)).length=xs.length*(2*y+1) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul xs.length (2*y+1)]
      simp only [column,List.length_map,List.length_range]
      omega
  rw [grid,hh,List.length_range]

theorem capacity (s : Path) (N : Nat) (q : Point) (x y : Nat) :
    mass (zone q x y) s N ≤ (((2*x+1)*(2*y+1):Nat):Int) := by
  rw [←area q]
  unfold mass
  apply Int.ofNat_le.mpr
  apply (kept _ _ _).length_le_of_subset
  intro z hz
  have ha := (List.mem_filter.mp hz).2
  rw [zone,decide_eq_true_eq] at ha
  unfold grid
  apply List.mem_flatMap.mpr
  refine ⟨(z.1+x-q.1).toNat,List.mem_range.mpr (by omega),?_⟩
  unfold column
  apply List.mem_map.mpr
  refine ⟨(z.2+y-q.2).toNat,List.mem_range.mpr (by omega),?_⟩
  apply Prod.ext <;> dsimp only <;> omega

#print axioms area
#print axioms capacity
end LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate
