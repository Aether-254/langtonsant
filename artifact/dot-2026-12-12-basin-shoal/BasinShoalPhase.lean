import BasinShoalPartition

/-!
# Disjoint phase bills on maximal runs

The same partition on x−d, rather than x, apportions all
matching peak phases. Quotient labels are not timestamps.
-/
namespace LangtonsAnt.Basin.Shoal
open Grid Gulf Delta Estuary Strand

def share (s : State) (q : Bool) (P k : Nat) (r d c : Int) :=
  Strand.bill s q P k r d c (extent k (columns s q P k r) c)

def accounts (s : State) (q : Bool) (P k : Nat) (r d : Int) :=
  (starts k (columns s q P k r)).flatMap (share s q P k r d)

variable {s : State} {q : Bool} {r c d x y z : Int} {P k m n i j : Nat} {l : List Int}

theorem overlap (h : Residues k (columns s q P k r))
    (p : c∈starts k (columns s q P k r)) (t : x∈starts k (columns s q P k r))
    (a : i∈share s q P k r d c) (b : i∈share s q P k r d x) : c=x :=
  (maximal h p).disjoint h (maximal h t) (Strand.member.mp a).2.2 (Strand.member.mp b).2.2

theorem normalized (x c : Int) (k m : Nat) :
    slots k c m (x%(k:Int)) ↔ slots k c m x := by
  unfold slots
  rw [Int.sub_emod (x%(k:Int)),Int.emod_emod,←Int.sub_emod]

theorem complete (a : 0<k) (u : (columns s q P k r).Nodup)
    (g : ¬Full k (columns s q P k r)) (d : Int) :
    (accounts s q P k r d).Perm (Lagoon.matching s q P k r d) := by
  have h := residues s q P a r
  have nd : (starts k (columns s q P k r)).Nodup := u.sublist List.filter_sublist
  have t : (accounts s q P k r d).Nodup := by
    apply flat nd
    · intro c _
      exact List.nodup_range.sublist (List.filter_sublist.trans List.filter_sublist)
    exact fun _ p _ v _ i j => overlap h p v i j
  have b : (Lagoon.matching s q P k r d).Nodup :=
    List.nodup_range.sublist (List.filter_sublist.trans List.filter_sublist)
  apply (List.perm_ext_iff_of_nodup t b).mpr
  intro i
  constructor
  · intro w
    obtain ⟨c,ht,m⟩ := List.mem_flatMap.mp w
    have j := maximal h ht
    exact narrows j.slab (Nat.le_of_lt j.short) a m
  intro w
  obtain ⟨hi,hr,hx⟩ := Lagoon.member.mp w
  obtain ⟨c,t,v⟩ := cover h g hx
  exact List.mem_flatMap.mpr ⟨c,t,Strand.member.mpr ⟨hi,hr,(normalized _ _ _ _).mp v⟩⟩

theorem payment (a : 0<k) (p : Profile s q P k r d)
    (v : List Int) (u : v⊆starts k (columns s q P k r)) :
    ((v.map (extent k (columns s q P k r))).map Dike.peaks).sum ≤
      (v.flatMap (share s q P k r d)).length := by
  induction v with
  | nil => exact Nat.le_refl 0
  | cons c v ih =>
    have h := maximal (residues s q P a r) (u (List.mem_cons_self (a:=c)))
    have t := p.plain c _ h.pos (Nat.le_of_lt h.short) h.slab
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add t (ih (fun _ z => u (List.mem_cons_of_mem _ z)))

theorem proper (a : 0<k) (p : Profile s q P k r d) (u : (columns s q P k r).Nodup)
    (g : ¬Full k (columns s q P k r)) :
    ((widths k (columns s q P k r)).map Dike.peaks).sum ≤
      (Lagoon.matching s q P k r d).length := by
  rw [←(complete a u g d).length_eq]
  exact payment a p _ (fun _ z => z)

end LangtonsAnt.Basin.Shoal
