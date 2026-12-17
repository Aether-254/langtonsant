import BasinShoalCover

/-!
# Exact partition of the occupied residue set
-/
namespace LangtonsAnt.Basin.Shoal
open Grid Gulf Delta Estuary Strand

def line (k : Nat) (c : Int) (m : Nat) :=
  (List.range m).map fun i : Nat => (c+i)%(k:Int)

def lines (k : Nat) (l : List Int) :=
  (starts k l).flatMap fun c => line k c (extent k l c)

variable {s : State} {q : Bool} {r c d x y z : Int} {P k m n i j : Nat} {l : List Int}

theorem flat {α : Type} {f : Int → List α} (nd : l.Nodup)
    (q : ∀ c, c∈l → (f c).Nodup)
    (sep : ∀ c, c∈l → ∀ d, d∈l → ∀ x, x∈f c → x∈f d → c=d) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact .nil
  | cons c l ih =>
    obtain ⟨u,g⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    have sub : l ⊆ c::l := fun _ v => List.mem_cons_of_mem c v
    have p := ih g (fun d e => q d (sub e))
      (fun a e d z => sep a (sub e) d (sub z))
    refine List.nodup_append.mpr ⟨q _ List.mem_cons_self,p,?_⟩
    rintro x hx y hy rfl
    obtain ⟨d,v,w⟩ := List.mem_flatMap.mp hy
    have e := sep c List.mem_cons_self d (sub v) _ hx w
    exact u (e.symm ▸ v)

theorem line_valid (t : Maximal k l c m) :
    (line k c m).Nodup ∧ (line k c m) ⊆ l ∧
      ∀ x, x∈line k c m → slots k c m x := by
  have u := t.short
  refine ⟨?_,?_,?_⟩
  · unfold line List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro i j hi hj v eq
    have q := List.mem_range.mp hi
    have p := List.mem_range.mp hj
    have e := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Eq.symm eq)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi
    exact t.slab _ (by omega) (by omega)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have := List.mem_range.mp hi
  refine (Strand.window _ _ (Nat.le_of_lt u) (by omega)).mpr ⟨c+i,by omega,by omega,?_⟩
  rw [Int.emod_emod]

theorem partition (h : Residues k l) (nd : l.Nodup) (g : ¬Full k l) :
    (lines k l).Perm l := by
  have t : (starts k l).Nodup := nd.sublist List.filter_sublist
  have p : (lines k l).Nodup := by
    apply flat t
    · exact fun _ e => (line_valid (maximal h e)).1
    intro c e d u x a b
    exact (maximal h e).disjoint h (maximal h u)
      ((line_valid (maximal h e)).2.2 _ a) ((line_valid (maximal h u)).2.2 _ b)
  apply (List.perm_ext_iff_of_nodup p nd).mpr
  intro x
  constructor
  · intro v
    obtain ⟨c,a,b⟩ := List.mem_flatMap.mp v
    exact (line_valid (maximal h a)).2.1 b
  intro v
  obtain ⟨c,a,b⟩ := cover h g v
  have t := (maximal h a).short
  obtain ⟨y,j,p,e⟩ := (Strand.window _ _ (Nat.le_of_lt t) (by omega)).mp b
  refine List.mem_flatMap.mpr ⟨c,a,List.mem_map.mpr
    ⟨(y-c).toNat,List.mem_range.mpr (by omega),?_⟩⟩
  rw [show c+↑(y-c).toNat=y by omega,e,Int.emod_eq_of_lt (h x v).1 (h x v).2]

theorem total (h : Residues k l) (nd : l.Nodup) (g : ¬Full k l) :
    (widths k l).sum=l.length := by
  have v := (partition h nd g).length_eq
  simpa only [lines,line,List.length_flatMap,List.length_map,List.length_range,widths] using v

end LangtonsAnt.Basin.Shoal
