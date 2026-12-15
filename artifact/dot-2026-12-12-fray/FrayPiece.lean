import WickerParse

/-!
# Clipping an arbitrary finite parse to an interior factor

Indices i and j count visible letters strictly outside this parse,
on the left and right respectively. Slack at an edge is permitted
only when that counter vanishes. This convention allows a new chart
piece to change the total hidden length at either end, never the
visible letters of its surrounding context.
-/
namespace LangtonsAnt.Pigment.Wicker.Fray
open Grammar
set_option maxHeartbeats 600000
variable {α : Type} {g : Grammar α} {s t : Phrase α}
  {H i j : Nat} {x y w a b : List Bool}

def Clip (g : Grammar α) (s : Phrase α) (i j : Nat) (w : List Bool) :=
  ∃ a b : List Bool, (0<i → a=[]) ∧ (0<j → b=[]) ∧ g.Parse s (a++w++b)

def Piece (g : Grammar α) (H : Nat) (s : Phrase α) (i j : Nat) (w : List Bool) :=
  ∃ t∈g.labels, ∃ l u r : List Bool,
    w=l++u++r ∧ H<u.length ∧ u.length≤2*H ∧
    Clip g t (i+l.length) (r.length+j) u ∧
    ∀ z, Clip g t (i+l.length) (r.length+j) z → Clip g s i j (l++z++r)

theorem whole (c : Clip g s i j w) (h : s∈g.labels)
    (p : H<w.length) (q : w.length≤2*H) : Piece g H s i j w := by
  exact ⟨s,h,[],w,[],by simp,p,q,by simpa using c,fun _ v => by simpa using v⟩

theorem Piece.outer (p : Piece g H s i j w)
    (f : ∀ z, Clip g s i j z → Clip g t i j z) : Piece g H t i j w := by
  obtain ⟨u,h,l,v,r,e,a,b,c,k⟩ := p
  exact ⟨u,h,l,v,r,e,a,b,c,fun _ q => f _ (k _ q)⟩

theorem Piece.pushL (p : Piece g H s (i+x.length) j w)
    (f : ∀ z, Clip g s (i+x.length) j z → Clip g t i j (x++z)) :
    Piece g H t i j (x++w) := by
  obtain ⟨u,h,l,v,r,e,a,b,c,k⟩ := p
  refine ⟨u,h,x++l,v,r,by simp only [e,List.append_assoc],a,b,?_,?_⟩
  · rw [List.length_append,←Nat.add_assoc]
    exact c
  intro z d
  rw [List.length_append,←Nat.add_assoc] at d
  simpa only [List.append_assoc] using f _ (k z d)

theorem Piece.pushR (p : Piece g H s i (y.length+j) w)
    (f : ∀ z, Clip g s i (y.length+j) z → Clip g t i j (z++y)) :
    Piece g H t i j (w++y) := by
  obtain ⟨u,h,l,v,r,e,a,b,c,k⟩ := p
  refine ⟨u,h,l,v,r++y,by simp only [e,List.append_assoc],a,b,?_,?_⟩
  · rw [List.length_append,Nat.add_assoc]
    exact c
  intro z d
  rw [List.length_append,Nat.add_assoc] at d
  simpa only [List.append_assoc] using f _ (k z d)

theorem align (e : x++y=a++w++b) :
    (∃ u, a=x++u ∧ y=u++w++b) ∨
    (∃ v, x=a++w++v ∧ b=v++y) ∨
    ∃ u v, x=a++u ∧ y=v++b ∧ w=u++v ∧ 0<u.length ∧ 0<v.length := by
  rw [List.append_assoc] at e
  rcases List.append_eq_append_iff.mp e with ⟨u,d,f⟩|⟨u,d,f⟩
  · exact .inl ⟨u,d,by rwa [List.append_assoc]⟩
  rcases List.append_eq_append_iff.mp f with ⟨v,r,t⟩|⟨v,r,t⟩
  · exact .inr (.inl ⟨v,by rw [d,r,List.append_assoc],t⟩)
  cases u with
  | nil =>
    exact .inl ⟨[],by simp [d],by simp [r,t]⟩
  | cons z u =>
    cases v with
    | nil => exact .inr (.inl ⟨[],by simp [r,d],by simp [t]⟩)
    | cons k v => exact .inr (.inr ⟨_,_,d,t,r,by simp,by simp⟩)

#print axioms whole
#print axioms Piece.outer
#print axioms Piece.pushL
#print axioms Piece.pushR
#print axioms align
end LangtonsAnt.Pigment.Wicker.Fray
