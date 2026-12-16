import SignTraceRender

/-!
# Counting possible hints

Any pose can use four directions. A common invariant axis
parity at the window start leaves exactly two candidates at
a given contact site, no matter how many transitions preceded it.
-/

namespace LangtonsAnt.SignTrace

abbrev Directions := Point → List Direction

def headings : Directions := fun _ => [.north,.east,.south,.west]

def oriented (A : Int) : Directions := fun p =>
  if (weight p+1)%2=A then [.east,.west] else [.north,.south]

def pool (D : Directions) (X : List Point) (n : Nat) : List Hint :=
  none::(X.flatMap fun p => (D p).flatMap fun d =>
    (List.range n).map (fun j => some (j,p,d)))

variable {X : List Point} {s : State} {D : Directions} {a n m : Nat} {A : Int}

theorem all_directions (p : Point) (d : Direction) : d∈headings p := by
  cases d <;> simp [headings]

theorem aligned (ha : axisParity (run s a)=A) (j : Nat) :
    (run s (a+j)).dir∈oriented A (run s (a+j)).pos := by
  have hx : axisParity (run s (a+j))=A := by
    rw [run_add,axisParity_run,ha]
  unfold axisParity at hx
  unfold oriented
  cases hd : (run s (a+j)).dir <;>
    simp [hd,Direction.horizontal] at hx ⊢ <;> split <;> simp_all <;> omega

theorem available (X : List Point) (n : Nat)
    (hh : ∀ j, (run s (a+j)).dir∈D (run s (a+j)).pos) :
    hint X s a n∈pool D X n := by
  have hx := first X s a n
  cases hv : hint X s a n with
  | none => exact List.mem_cons_self ..
  | some kv =>
    obtain ⟨i,v⟩ := kv
    rw [hv] at hx
    obtain ⟨hi,rfl,hp,_⟩ := hx
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨_,hp,List.mem_flatMap.mpr
      ⟨_,hh i,List.mem_map.mpr ⟨_,List.mem_range.mpr hi,rfl⟩⟩⟩

theorem unrestricted (s : State) (a n : Nat) (X : List Point) :
    hint X s a n∈pool headings X n :=
  available X n (fun _ => all_directions _ _)

theorem common_axis (X : List Point) (n : Nat) (ha : axisParity (run s a)=A) :
    hint X s a n∈pool (oriented A) X n :=
  available X n (aligned ha)

theorem cell_size (ds : List Direction) (p : Point) (n : Nat) :
    (ds.flatMap fun d => (List.range n).map (fun j => some (j,p,d))).length=
      ds.length*n := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,
      ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem pool_size (hd : ∀ p, (D p).length=m) (X : List Point) (n : Nat) :
    (pool D X n).length=m*n*X.length+1 := by
  induction X with
  | nil => simp [pool]
  | cons p X ih =>
    rw [pool,List.length_cons] at ih ⊢
    rw [List.flatMap_cons,List.length_append,cell_size,hd,List.length_cons,Nat.mul_succ]
    omega

theorem four (X : List Point) (n : Nat) :
    (pool headings X n).length=4*n*X.length+1 :=
  pool_size (fun _ => rfl) _ _

theorem two (A : Int) (X : List Point) (n : Nat) :
    (pool (oriented A) X n).length=2*n*X.length+1 :=
  pool_size (fun _ => by unfold oriented;split <;> rfl) _ _

end LangtonsAnt.SignTrace
