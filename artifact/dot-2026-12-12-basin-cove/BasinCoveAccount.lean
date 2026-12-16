import BasinCoveClipped

/-!
# Addition over separated runs with no boundary loss

An exact roster is maintained throughout. Run induction uses
the same opening rule as Marina. Only a genuinely missing
column separates two credit sets. In particular the outermost
r+3 credits of consecutive blocks never coincide.
-/
namespace LangtonsAnt.Basin.Cove
open Grid Gulf Pier Jetty Buoy Quay Marina

def Full (s : State) (q : Bool) (A B r : Int) : Prop :=
  ∃ l, Roster s q A B r l ∧ Credit (8*l.length) (Fence s q A B r)

variable {s : State} {q : Bool} {A B C r x : Int} {m : Nat}

theorem Full.run (a : Run s q x r m) (h : 1≤m) : Full s q x (x+m) r := by
  let f : Nat → Int := fun i => x+i
  have roster : Roster s q x (x+m) r ((List.range m).map f) := by
    refine ⟨List.Pairwise.map f (fun i j h e => h (by unfold f at e;omega)) List.nodup_range,?_⟩
    intro t
    constructor
    · intro p
      obtain ⟨i,hi,u⟩ := List.mem_map.mp p
      unfold f at u
      have := List.mem_range.mp hi
      exact ⟨by omega,by omega,a.active _ (by omega) (by omega)⟩
    rintro ⟨l,u,_⟩
    exact List.mem_map.mpr ⟨(t-x).toNat,List.mem_range.mpr (by omega),by unfold f;omega⟩
  exact ⟨_,roster,by simpa only [List.length_map,List.length_range] using price_run a h⟩

theorem Full.none (s : State) (q : Bool) (A r : Int) : Full s q A A r := by
  refine ⟨[],⟨.nil,?_⟩,[],.nil,rfl,by simp⟩
  intro t
  exact iff_of_false (List.not_mem_nil) (fun h => by omega)

theorem Full.skip (b : Full s q (A+1) B r) (e : ¬At s q A (r-A)) : Full s q A B r := by
  obtain ⟨l,⟨hn,p⟩,ts,hw,ht,hp⟩ := b
  refine ⟨l,⟨hn,?_⟩,ts,hw,ht,fun i h => (hp _ h).extend (by omega) (by omega)⟩
  intro t
  rw [p]
  constructor
  · intro u;exact ⟨by omega,u.2⟩
  rintro ⟨l,h,w⟩
  have ne : t≠A := fun hu => e (by subst t;exact w)
  exact ⟨by omega,h,w⟩

theorem Full.join (a : Full s q A C r) (b : Full s q (C+1) B r)
    (l : A≤C) (h : C<B) (e : ¬At s q C (r-C)) : Full s q A B r := by
  obtain ⟨u,⟨hu,pu⟩,cu⟩ := a
  obtain ⟨v,⟨hv,pv⟩,cv⟩ := b
  refine ⟨u++v,⟨List.nodup_append.mpr ⟨hu,hv,?_⟩,?_⟩,by
    rw [List.length_append,Nat.mul_add]
    exact Credit.join cu cv (fun _ p => p.extend (by omega) (by omega))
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

theorem account (w : Rim s q A B r) : Full s q A B r := by
  suffices aux : ∀ (n : Nat) (x : Int), B-x≤n → Rim s q x B r → Full s q x B r from
    aux (B-A).toNat A (by omega) w
  intro n
  induction n with
  | zero =>
    intro x hl u
    have := u.order
    rw [show B=x by omega]
    exact Full.none _ _ _ _
  | succ n ih =>
    intro x hl u
    have := u.order
    by_cases he : x=B
    · rw [he];exact Full.none _ _ _ _
    by_cases e : At s q x (r-x)
    · obtain ⟨m,hp,hz,d,g⟩ := u.opening (by omega) e
      have v := Full.run d hp
      by_cases hb : x+m=B
      · rwa [hb] at v
      have hg := g.resolve_left hb
      exact v.join (ih (x+m+1) (by omega) (u.restrict (by omega) (by omega) (by omega)))
        (by omega) (by omega) hg
    exact (ih (x+1) (by omega) (u.restrict (by omega) (by omega) (by omega))).skip e

end LangtonsAnt.Basin.Cove
