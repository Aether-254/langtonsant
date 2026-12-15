import FrayPiece

/-!
# Reattaching hidden and partially visible siblings
-/
namespace LangtonsAnt.Pigment.Wicker.Fray.Clip
open Grammar
set_option maxHeartbeats 600000
variable {α : Type} {g : Grammar α} {A : α} {s t : Phrase α}
  {i j : Nat} {x y w a b : List Bool} {c : Bool}

theorem skip (l : i=0) (p : Clip g s i j w) :
    Clip g (Sum.inr c::s) i j w := by
  obtain ⟨u,v,_,r,d⟩ := p
  exact ⟨c::u,v,by omega,r,.terminal d⟩

theorem start (p : Clip g s (i+[c].length) j w) :
    Clip g (Sum.inr c::s) i j ([c]++w) := by
  obtain ⟨u,v,l,r,d⟩ := p
  have h := l (by simp)
  subst u
  exact ⟨[],v,fun _ => rfl,r,.terminal d⟩

theorem hiddenL (h : (A,t)∈g.rules) (l : 0<i → x=[])
    (q : g.Parse t x) (p : Clip g s i j w) :
    Clip g (Sum.inl A::s) i j w := by
  obtain ⟨u,v,y,r,d⟩ := p
  refine ⟨x++u,v,fun e => by simp [l e,y e],r,?_⟩
  simpa only [List.append_assoc] using Parse.expand h q d

theorem hiddenR (h : (A,t)∈g.rules) (r : 0<j → y=[])
    (q : g.Parse s y) (p : Clip g t i j w) :
    Clip g (Sum.inl A::s) i j w := by
  obtain ⟨u,v,l,z,d⟩ := p
  refine ⟨u,v++y,l,fun e => by simp [r e,z e],?_⟩
  simpa only [List.append_assoc] using Parse.expand h d q

theorem growL (h : (A,t)∈g.rules) (l : 0<i → a=[]) (m : 0<x.length)
    (q : g.Parse t (a++x)) (p : Clip g s (i+x.length) j w) :
    Clip g (Sum.inl A::s) i j (x++w) := by
  obtain ⟨u,v,y,r,d⟩ := p
  have z := y (by omega)
  subst u
  refine ⟨a,v,l,r,?_⟩
  simpa only [List.nil_append,List.append_assoc] using Parse.expand h q d

theorem growR (h : (A,t)∈g.rules) (r : 0<j → b=[]) (m : 0<y.length)
    (q : g.Parse s (y++b)) (p : Clip g t i (y.length+j) w) :
    Clip g (Sum.inl A::s) i j (w++y) := by
  obtain ⟨u,v,l,z,d⟩ := p
  have e := z (by omega)
  subst v
  refine ⟨u,b,l,r,?_⟩
  simpa only [List.append_nil,List.append_assoc] using Parse.expand h d q

#print axioms skip
#print axioms start
#print axioms hiddenL
#print axioms hiddenR
#print axioms growL
#print axioms growR
end LangtonsAnt.Pigment.Wicker.Fray.Clip
