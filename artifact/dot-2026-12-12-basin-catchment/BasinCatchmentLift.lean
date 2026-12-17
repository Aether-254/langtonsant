import BasinAqueductReport

/-!
# Lifting every selected phase to a single eastern slab

Every matching query phase in a bill has a copy in a sufficiently
eastern slab of the prescribed congruence. The copies need not
all be taken in the same period. They have distinct times because
their residues in the phase clock differ.
-/
namespace LangtonsAnt.Basin.Catchment
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

theorem realize {u : List Nat} {Q : Nat → Prop} (nd : u.Nodup)
    (h : ∀ i, i∈u → ∃ j, j%P=i ∧ Q j) : Credit u.length Q := by
  suffices z : ∃ w : List Nat, w.Nodup ∧ w.length=u.length ∧
      ∀ j, j∈w → j%P∈u ∧ Q j by
    obtain ⟨w,b,n,t⟩ := z
    exact ⟨w,b,n,fun j e => (t j e).2⟩
  induction u with
  | nil => exact ⟨[],.nil,rfl,by simp⟩
  | cons i u ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    obtain ⟨j,e,t⟩ := h i List.mem_cons_self
    obtain ⟨w,v,g,p⟩ := ih b (fun i f => h i (List.mem_cons_of_mem _ f))
    have outside : j∉w := fun m => a (e ▸ (p j m).1)
    refine ⟨j::w,List.nodup_cons.mpr ⟨outside,v⟩,by simp [g],?_⟩
    intro k f
    rcases List.mem_cons.mp f with rfl|h
    · exact ⟨List.mem_cons.mpr (.inl e),t⟩
    exact ⟨List.mem_cons_of_mem _ (p k h).1,(p k h).2⟩

theorem appears (h : March s q P k) (hi : i<P)
    (a : s.pos.1+P≤y) (b : y%(k:Int)=(run s i).pos.1%(k:Int)) :
    ∃ j, j%P=i ∧ (run s j).pos.1=y ∧ rank s q j=rank s q i := by
  have := Delta.distance s i
  let n := ((y-(run s i).pos.1)/(k:Int)).toNat
  have d := Int.emod_add_ediv_mul (y-(run s i).pos.1) (k:Int)
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mp b,Int.zero_add] at d
  have w : ↑(n*k) = y-(run s i).pos.1 := by
    unfold n
    rw [Int.natCast_mul,Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))]
    exact d
  refine ⟨n*P+i,?_,?_,(h.shift n i).2⟩
  · simp [Nat.add_mod,Nat.mod_eq_of_lt hi]
  rw [(h.shift n i).1,w]
  omega

theorem inside (h : March s q P k) (u : m≤k) (a : s.pos.1+P≤x)
    (e : x%(k:Int)=c%(k:Int)) :
    Row s q (x+1) (r+2) m (Strand.bill s q P k r 1 c m).length := by
  apply realize (P:=P)
  · exact List.nodup_range.sublist (List.filter_sublist.trans List.filter_sublist)
  intro i hi
  obtain ⟨v,g,w⟩ := Strand.member.mp hi
  have slot : slots k x m ((run s i).pos.1-1) := by
    unfold slots at w ⊢
    rw [Int.sub_emod,e,←Int.sub_emod]
    exact w
  obtain ⟨t,l,p,f⟩ := (Strand.window _ _ u h.speed).mp slot
  have b : (t+1)%(k:Int)=(run s i).pos.1%(k:Int) := by
    rw [Int.add_emod,f,←Int.add_emod,Int.sub_add_cancel]
  obtain ⟨j,eq,r',s'⟩ := appears h v (by omega) b
  exact ⟨j,eq,by omega,by omega,by omega⟩

end LangtonsAnt.Basin.Catchment
