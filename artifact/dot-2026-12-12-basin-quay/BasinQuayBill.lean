import BasinQuayFence

/-!
# Exact rosters and addition across a missing column

Columns at rank r are counted once. A roster covers every hit
in its half-open interval, but it need not be sorted. The time
credits themselves use the larger fenced region.
-/
namespace LangtonsAnt.Basin.Quay
open Grid Gulf Pier Jetty Buoy

def Roster (s : State) (q : Bool) (A B r : Int) (l : List Int) : Prop :=
  l.Nodup ∧ ∀ t, t∈l ↔ A≤t ∧ t<B ∧ At s q t (r-t)

def Bill (s : State) (q : Bool) (A B r : Int) : Prop :=
  ∃ l n, Roster s q A B r l ∧ 15*l.length≤2*n ∧ Credit n (Fence s q A B r)

variable {s : State} {q : Bool} {A B C r : Int} {m : Nat}

theorem consecutive (u : Line s q A r m) :
    ∃ l, Roster s q A (A+m) r l ∧ l.length=m := by
  let f : Nat → Int := fun i => A+i
  refine ⟨(List.range m).map f,⟨?_,?_⟩,by simp⟩
  · exact List.Pairwise.map f (fun i j h e => h (by unfold f at e;omega)) List.nodup_range
  intro t
  constructor
  · intro p
    obtain ⟨i,hi,h⟩ := List.mem_map.mp p
    unfold f at h
    have := List.mem_range.mp hi
    exact ⟨by omega,by omega,u.chain.low _ (by omega) (by omega)⟩
  rintro ⟨l,h,_⟩
  exact List.mem_map.mpr ⟨(t-A).toNat,List.mem_range.mpr (by omega),by unfold f;omega⟩

theorem Bill.run (u : Line s q A r m) (h : 1≤m) : Bill s q A (A+m) r := by
  obtain ⟨l,hl,he⟩ := consecutive u
  exact ⟨l,price m,hl,by unfold price;split <;> omega,line u h⟩

theorem Bill.none (s : State) (q : Bool) (A r : Int) : Bill s q A A r := by
  refine ⟨[],0,⟨.nil,?_⟩,by simp,[],.nil,rfl,by simp⟩
  intro t
  exact iff_of_false (List.not_mem_nil) (fun h => by omega)

theorem Bill.skip (b : Bill s q (A+1) B r) (e : ¬At s q A (r-A)) : Bill s q A B r := by
  obtain ⟨l,n,⟨hn,p⟩,hl,ts,hw,ht,hp⟩ := b
  refine ⟨l,n,⟨hn,?_⟩,hl,ts,hw,ht,fun i h => (hp _ h).extend (by omega) (by omega)⟩
  intro t
  rw [p]
  constructor
  · intro u;exact ⟨by omega,u.2⟩
  rintro ⟨l,h,w⟩
  have ne : t≠A := fun hu => e (by subst t;exact w)
  exact ⟨by omega,h,w⟩

theorem Bill.join (a : Bill s q A C r) (b : Bill s q (C+1) B r)
    (l : A≤C) (h : C<B) (e : ¬At s q C (r-C)) : Bill s q A B r := by
  obtain ⟨u,n,⟨hu,pu⟩,lu,cu⟩ := a
  obtain ⟨v,k,⟨hv,pv⟩,lv,cv⟩ := b
  refine ⟨u++v,n+k,⟨List.nodup_append.mpr ⟨hu,hv,?_⟩,?_⟩,by rw [List.length_append];omega,
    Credit.join cu cv (fun _ p => p.extend (by omega) (by omega))
      (fun _ p => p.extend (by omega) (by omega))
      (fun _ p t => p.separate t (by omega))⟩
  · intro i hi j hj
    have := (pu _).mp hi
    have := (pv _).mp hj
    omega
  intro t
  rw [List.mem_append,pu,pv]
  constructor
  · rintro (⟨a,b,c⟩|⟨a,b,c⟩) <;> exact ⟨by omega,by omega,c⟩
  rintro ⟨i,j,p⟩
  by_cases g : t<C
  · exact .inl ⟨i,g,p⟩
  have ne : t≠C := fun hu => e (by subst t;exact p)
  exact .inr ⟨by omega,j,p⟩

end LangtonsAnt.Basin.Quay
