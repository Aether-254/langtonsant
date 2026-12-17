import BasinDikeReport

/-!
# Roster accounting for a selected set of low contacts

A gap is an unselected column. It need not be absent from
the actual orbit. A start is exactly a selected column whose
predecessor is unselected. All columns of the supplied list lie
in the opening interval, so this convention also counts a
selected left endpoint.
-/
namespace LangtonsAnt.Basin.Dam
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina

def Head (P : Int → Prop) (t : Int) : Prop := P t ∧ ¬P (t-1)

def Roster (P : Int → Prop) (A B : Int) (l : List Int) :=
  l.Nodup ∧ ∀ t, t∈l ↔ A≤t ∧ t<B ∧ P t

variable {P : Int → Prop} {A B C : Int} {l v : List Int} {m : Nat}

theorem empty (P : Int → Prop) (A : Int) : Roster P A A [] := by
  refine ⟨.nil,?_⟩
  exact fun _ => iff_of_false List.not_mem_nil (fun t => by omega)

theorem Roster.skip (b : Roster P (A+1) B l) (e : ¬P A) : Roster P A B l := by
  refine ⟨b.1,?_⟩
  intro t
  rw [b.2]
  constructor
  · intro u;exact ⟨by omega,u.2⟩
  rintro ⟨l,h,w⟩
  have ne : t≠A := fun hu => e (by subst t;exact w)
  exact ⟨by omega,h,w⟩

theorem Roster.join (a : Roster P A C l) (b : Roster P (C+1) B v)
    (hl : A≤C) (h : C<B) (e : ¬P C) : Roster P A B (l++v) := by
  refine ⟨List.nodup_append.mpr ⟨a.1,b.1,?_⟩,?_⟩
  · intro i hi j hj
    have := (a.2 _).mp hi
    have := (b.2 _).mp hj
    omega
  intro t
  rw [List.mem_append,a.2,b.2]
  constructor
  · rintro (⟨u,k,c⟩|⟨u,k,c⟩) <;> exact ⟨by omega,by omega,c⟩
  rintro ⟨i,j,p⟩
  by_cases g : t<C
  · exact .inl ⟨i,g,p⟩
  have ne : t≠C := fun hu => e (by subst t;exact p)
  exact .inr ⟨by omega,j,p⟩

theorem consecutive (p : ∀ t, A≤t → t<A+m → P t) :
    ∃ l, Roster P A (A+m) l ∧ l.length=m := by
  let f : Nat → Int := fun i => A+i
  refine ⟨(List.range m).map f,
    ⟨List.Pairwise.map f (fun i j h e => h (by unfold f at e;omega)) List.nodup_range,?_⟩,by simp⟩
  intro t
  constructor
  · intro e
    obtain ⟨i,hi,u⟩ := List.mem_map.mp e
    unfold f at u
    have := List.mem_range.mp hi
    exact ⟨by omega,by omega,p _ (by omega) (by omega)⟩
  rintro ⟨l,u,_⟩
  exact List.mem_map.mpr ⟨(t-A).toNat,List.mem_range.mpr (by omega),by unfold f;omega⟩

theorem unique (p : ∀ t, A≤t → t<A+m → P t) (h : 1≤m) (gap : ¬P (A-1)) :
    Roster (Head P) A (A+m) [A] := by
  refine ⟨by simp,?_⟩
  intro t
  rw [List.mem_singleton]
  constructor
  · rintro rfl;exact ⟨by omega,by omega,p _ (by omega) (by omega),gap⟩
  rintro ⟨l,u,_,g⟩
  by_cases e : t=A
  · exact e
  exact False.elim (g (p _ (by omega) (by omega)))

end LangtonsAnt.Basin.Dam
