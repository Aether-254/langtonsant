import FrayGlue

/-!
# A balanced parse piece measured inside the visible factor only

The hidden prefix and suffix may be arbitrarily long. No bound on
their lengths or on the grammar's accepted word lengths is used.
-/
namespace LangtonsAnt.Pigment.Wicker.Fray
open Grammar
set_option maxHeartbeats 800000
variable {α : Type} {g : Grammar α} {s : Phrase α} {H i j : Nat}
  {v w a b : List Bool}

theorem balanced (p : g.Parse s v) (h : s∈g.labels) (k : 0<H)
    (e : v=a++w++b) (l : 0<i → a=[]) (r : 0<j → b=[])
    (t : H<w.length) : Piece g H s i j w := by
  induction p generalizing a b w i j with
  | nil =>
    have z := congrArg List.length e
    simp only [List.length_nil,List.length_append] at z
    omega
  | @terminal c s x p ih =>
    cases a with
    | cons d a =>
      have f := (List.cons.inj e).2
      have u : i=0 := Nat.eq_zero_of_not_pos (fun q => List.cons_ne_nil _ _ (l q))
      exact (ih (shorter h) f (by omega) r t).outer (fun _ => Clip.skip u)
    | nil =>
      cases w with
      | nil => simp at t
      | cons d w =>
        obtain ⟨rfl,f⟩ := List.cons.inj e
        by_cases d : H<w.length
        · exact (ih (shorter h) (a:=[]) (i:=i+[_].length) f
            (fun _ => rfl) r d).pushL (x:=[_]) (fun _ => Clip.start)
        exact whole ⟨[],b,l,r,e ▸ Parse.terminal p⟩ h t (by rw [List.length_cons];omega)
  | @expand A u s x y yes px py ix iy =>
    rcases align e with ⟨a',rfl,f⟩|⟨b',d,rfl⟩|⟨a',b',rfl,rfl,rfl,up,vp⟩
    · have ll (z : 0<i) := List.append_eq_nil_iff.mp (l z)
      exact (iy (shorter h) f (fun z => (ll z).2) r t).outer
        (fun _ => Clip.hiddenL yes (fun z => (ll z).1) px)
    · have rr (z : 0<j) := List.append_eq_nil_iff.mp (r z)
      exact (ix (allowed yes) d l (fun z => (rr z).1) t).outer
        (fun _ => Clip.hiddenR yes (fun z => (rr z).2) py)
    by_cases d : H<a'.length
    · have v : a++a'=a++a'++[] := by simp
      exact (ix (allowed yes) (j:=b'.length+j) v l (fun _ => rfl) d).pushR
        (fun _ => Clip.growR yes r vp py)
    by_cases z : H<b'.length
    · have v : b'++b=[]++b'++b := rfl
      exact (iy (shorter h) (i:=i+a'.length) v (fun _ => rfl) r z).pushL
        (fun _ => Clip.growL yes l up px)
    refine whole ⟨a,b,l,r,?_⟩ h t (by rw [List.length_append];omega)
    simpa only [List.append_assoc] using Parse.expand yes px py

def Factor (P : List Bool → Prop) (w : List Bool) :=
  ∃ a b : List Bool, P (a++w++b)

theorem clipped (t : Factor g.spells w) (k : 0<H) (a : H<w.length) :
    Piece g H [Sum.inl g.start] 0 0 w := by
  obtain ⟨u,v,e⟩ := t
  exact balanced (parse_iff.mpr e) (List.mem_append_left _ (top _)) k rfl
    (by omega) (by omega) a

#print axioms balanced
#print axioms clipped
end LangtonsAnt.Pigment.Wicker.Fray
