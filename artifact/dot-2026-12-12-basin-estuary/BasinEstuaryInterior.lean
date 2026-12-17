import BasinEstuaryCycle

/-!
# Interior non-starts stay non-starts in a padded finite slab

A cyclically linked column in any of the n middle copies has an
actual predecessor in the *selected* padded sample. The two visits
may occur in different periods; we require no order between them.
-/
namespace LangtonsAnt.Basin.Estuary
open Grid Gulf Pier Jetty Buoy Quay Marina Delta

def interior (s : State) (q : Bool) (P k b n : Nat) (r : Int) :=
  (contacts s q P (b+margin P) n r).filter (linked k (columns s q P k r))

variable {s : State} {q : Bool} {r x y X : Int} {P k n i j b : Nat} {l : List Int}

theorem contact (h : March s q P k) :
    x∈contacts s q P b n r ↔
      ∃ j<n, ∃ i, i∈phases s q P r 0 ∧ (run s i).pos.1+↑((b+j)*k)=x := by
  constructor
  · intro m
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp m
    obtain ⟨j,i,rfl,hi⟩ := Delta.split t h.length
    obtain ⟨lt,e⟩ := low.mp ht
    have hj : j<n := by
      apply Nat.lt_of_not_ge
      intro v
      have := Nat.mul_le_mul_right P v
      omega
    rw [(h.shift j i).2] at e
    refine ⟨j,hj,i,low.mpr ⟨hi,e⟩,?_⟩
    rw [(h.shift b (j*P+i)).1,(h.shift j i).1,Nat.add_mul]
    omega
  · rintro ⟨j,hj,i,hi,rfl⟩
    obtain ⟨lt,e⟩ := low.mp hi
    have u := Nat.mul_le_mul_right P (show j+1≤n from hj)
    rw [Nat.succ_mul] at u
    refine List.mem_map.mpr ⟨j*P+i,low.mpr ⟨by omega,(h.shift j i).2.trans e⟩,?_⟩
    rw [(h.shift b (j*P+i)).1,(h.shift j i).1,Nat.add_mul]
    omega

theorem realizes (h : March s q P k) (a : x∈interior s q P k b n r) :
    x ∈ contacts s q P b (n+(margin P+margin P)) r ∧
    x-1 ∈ contacts s q P b (n+(margin P+margin P)) r := by
  obtain ⟨m,t⟩ := List.mem_filter.mp a
  obtain ⟨j,hj,i,hi,rfl⟩ := (contact h).mp m
  have u := connected.mp t
  have p : prior k ((run s i).pos.1 + ↑((b+margin P+j)*k)) = prior k (run s i).pos.1 := by
    rw [←prior_reduce,Int.natCast_mul,Int.add_mul_emod_self_right,prior_reduce]
  rw [p] at u
  obtain ⟨g,hg,eq⟩ := List.mem_map.mp u
  obtain ⟨z,l,e⟩ := align s h.speed (low.mp hi).1 (low.mp hg).1 (u:=1) (.inr rfl) eq.symm
  constructor
  · apply (contact h).mpr
    exact ⟨margin P+j,by omega,i,hi,by rw [Nat.add_assoc b]⟩
  · apply (contact h).mpr
    refine ⟨z+j,by omega,g,hg,?_⟩
    simp only [Nat.add_mul]
    omega

theorem shift_linked (h : March s q P k) (b i : Nat) (l : List Int) :
    linked k l (run s (b*P+i)).pos.1 = linked k l (run s i).pos.1 := by
  rw [(h.shift b i).1]
  have v : prior k ((run s i).pos.1 + ↑(b*k)) = prior k (run s i).pos.1 := by
    rw [←prior_reduce,Int.natCast_mul,Int.add_mul_emod_self_right,prior_reduce]
  unfold linked
  simp only [v]

theorem filtered (h : March s q P k) (r : Int) (n : Nat) (f : Nat → Bool)
    (e : ∀ i, f (P+i)=f i) :
    ((phases s q (n*P) r 0).filter f).length =
      n*((phases s q P r 0).filter f).length := by
  let g := fun i => f i && decide (r≤rank s q i ∧ rank s q i≤r+0)
  have a : (fun i => g (P+i))=g := by
    funext i
    unfold g
    rw [(h.step i).2,e]
  simp only [phases,List.filter_filter]
  change ((List.range (n*P)).filter g).length=n*((List.range P).filter g).length
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm (n*P) P,Nat.succ_mul]
    rw [List.range_add,List.filter_append,List.length_append,List.filter_map,List.length_map]
    simp only [Function.comp_def,a,ih,Nat.add_comm]

theorem interior_card (h : March s q P k) (b n : Nat) (r : Int) :
    (interior s q P k b n r).length=n*(ties k (columns s q P k r)).length := by
  let c := columns s q P k r
  let f := fun i => linked k c (run s i).pos.1
  have e (i : Nat) : f (P+i)=f i := by
    simpa only [Nat.one_mul] using shift_linked h 1 i c
  unfold interior contacts ties
  rw [List.filter_map,List.length_map,columns,List.filter_map,List.length_map]
  have u : (linked k c ∘ fun i => (run s ((b+margin P)*P+i)).pos.1)=f :=
    funext (fun i => shift_linked h (b+margin P) i c)
  have v : (linked k c ∘ fun i => (run s i).pos.1%(k:Int))=f := by
    funext i
    simp only [Function.comp_def,f,linked,prior_reduce]
  change ((phases s q (n*P) r 0).filter (linked k c ∘ _)).length =
    n*((phases s q P r 0).filter (linked k c ∘ _)).length
  rw [u,v]
  exact filtered h r n f e

end LangtonsAnt.Basin.Estuary
