import WickerMark

/-!
# Polynomially many interchange marks at one word length

The label list may repeat. The two offsets each get N+1 choices;
the two short records together have at most 2^16 possibilities.
-/
namespace LangtonsAnt.Pigment.Wicker
set_option maxHeartbeats 900000
variable {α β : Type} {g : Grammar α} {xs : List Bool} {H n N : Nat}

def binary : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (binary n).map (false::·) ++ (binary n).map (true::·)

theorem binary_count (n : Nat) : (binary n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binary,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ,
      Nat.mul_two]

theorem binary_mem : xs∈binary n ↔ xs.length=n := by
  induction n generalizing xs with
  | zero => simp [binary]
  | succ n ih =>
    cases xs with
    | nil => simp [binary]
    | cons b xs =>
      cases b <;> simp [binary,List.mem_map,ih]

theorem binary_unique (n : Nat) : (binary n).Nodup := by
  induction n with
  | zero => simp [binary]
  | succ n ih =>
    rw [binary]
    refine List.nodup_append.mpr ⟨ih.map _ ?_,ih.map _ ?_,?_⟩
    · exact fun _ _ ne t => ne (List.cons.inj t).2
    · exact fun _ _ ne t => ne (List.cons.inj t).2
    intro a h b u e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
    exact Bool.false_ne_true (List.cons.inj e).1

def combos (xs : List α) (ys : List β) := xs.flatMap fun x => ys.map (x,·)

theorem combo_mem {xs : List α} {ys : List β} {x y} (h : x∈xs) (g : y∈ys) :
    (x,y)∈combos xs ys :=
  List.mem_flatMap.mpr ⟨x,h,List.mem_map_of_mem g⟩

theorem combo_size (xs : List α) (ys : List β) :
    (combos xs ys).length=xs.length*ys.length := by
  induction xs with
  | nil => simp [combos]
  | cons x xs ih =>
    rw [combos,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul,Nat.add_comm]
    exact congrArg (·+ys.length) ih

def deck (g : Grammar α) (N : Nat) : List (Mark α) :=
  let cuts := List.range (N+1)
  let bits := binary 8
  (combos g.labels (combos (combos cuts cuts) (combos bits bits))).map
    fun (s,(a,b),(c,d)) => ⟨s,a,b,c,d⟩

theorem deck_size (g : Grammar α) (N : Nat) :
    (deck g N).length=g.labels.length*((N+1)^2*65536) := by
  unfold deck
  dsimp only
  rw [List.length_map,combo_size,combo_size,combo_size,combo_size,
    List.length_range,binary_count,Nat.pow_two]

theorem deck_mem {m : Mark α} (a : Selected g H xs m) (e : xs.length=N) :
    m∈deck g N := by
  have h := a.fits
  have u : m.front∈binary 8 := binary_mem.mpr (by rw [←a.start,window_length])
  have v : m.back∈binary 8 := binary_mem.mpr (by rw [←a.stop,window_length])
  exact List.mem_map.mpr ⟨(m.label,(m.offset,m.width),m.front,m.back),
    combo_mem a.known (combo_mem (combo_mem
      (List.mem_range.mpr (by omega)) (List.mem_range.mpr (by omega))) (combo_mem u v)),rfl⟩

theorem budget (E : List Bool → List Bool)
    (size : ∀ x, (E x).length=N) (spell : ∀ x, g.spells (E x))
    (p : 0<H) (l : H<N)
    (rigid : ∀ x y : List Bool, x.length=n → y.length=n →
      ∀ m, Selected g H (E x) m → Selected g H (E y) m → x=y) :
    2^n≤g.labels.length*((N+1)^2*65536) := by
  have q (x) := select (spell x) p (by rw [size];exact l)
  let key (x) := Classical.choose (q x)
  have t (x) : Selected g H (E x) (key x) := Classical.choose_spec (q x)
  have d : ((binary n).map key).Nodup := by
    apply List.pairwise_map.mpr
    apply (binary_unique n).imp_of_mem
    intro x y a b ne e
    exact ne (rigid x y (binary_mem.mp a) (binary_mem.mp b) (key y) (e ▸ t x) (t y))
  have sub : (binary n).map key ⊆ deck g N := by
    intro m z
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp z
    exact deck_mem (t x) (size x)
  have u := d.length_le_of_subset sub
  rwa [List.length_map,binary_count,deck_size] at u

#print axioms binary_unique
#print axioms deck_size
#print axioms deck_mem
#print axioms budget
end LangtonsAnt.Pigment.Wicker
