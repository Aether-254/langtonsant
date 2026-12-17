import BasinWeirCorner

/-!
# Three visits cannot cover two disjoint pairs of legs

Each lower junction contributes at least two visits to its
adjacent peak. When there are only three peak visits, both
white visits must use both lower legs. Otherwise two visits
would have to use both lower legs, including the black visit.
Thus one junction is used on all three occasions.
-/
namespace LangtonsAnt.Basin.Weir
open Grid Cone Cape Pier Jetty Buoy

variable {s : State} {q : Bool} {x y : Int} {i k j : Nat}
  {P E : Nat → Prop}

theorem force (a : Pair (fun n => P n ∧ E n))
    (all : ∀ n, P n → n=i ∨ n=k ∨ n=j) (h : ¬E i) : E k := by
  obtain ⟨u,v,ne,⟨hu,p⟩,⟨hv,r⟩⟩ := a
  have e : u=k ∨ u=j := (all u hu).resolve_left (fun t => h (t ▸ p))
  have f : v=k ∨ v=j := (all v hv).resolve_left (fun t => h (t ▸ r))
  rcases e with rfl|e
  · exact p
  rw [show k=v by omega]
  exact r

theorem spill (a : Tip s q x y) (p : Thrice s q (x+1) (y+1))
    (l : Pair (fun n => Touch s q (x+1) (y+1) n ∧ L s q x y n))
    (r : Pair (fun n => Touch s q (x+1) (y+1) n ∧ R s q x y n))
    (h : ¬Credit 4 (Touch s q (x+1) (y+1))) :
    ∃ i k j, Stripe s q (x+1) y i k j ∧
      ((L s q x y i ∧ L s q x y k ∧ L s q x y j) ∨
       (R s q x y i ∧ R s q x y k ∧ R s q x y j)) := by
  obtain ⟨i,k,j,u⟩ := stripe a.limits.2.clear p h
  have w := a.limits.1.mark
  have hs := a.limits.2.side
  have ui := route w u.first.here (u.first.here.pos hs)
  have uk := route w u.middle.here (u.middle.here.pos hs)
  have uj := route w u.last.here (u.last.here.pos hs)
  simp only [u.first.color,Bool.false_eq_true,ite_false] at ui
  simp only [u.middle.color,ite_true] at uk
  simp only [u.last.color,Bool.false_eq_true,ite_false] at uj
  have fi : L s q x y i := by
    apply Classical.byContradiction
    intro hn
    have d := force l u.only hn
    have e := force r u.only (fun v => hn (ui.mpr v))
    exact uk.elim (fun z => z.2 e) (fun z => z.1 d)
  have fj : L s q x y j := by
    apply Classical.byContradiction
    intro hn
    have flip (n) (v : Touch s q (x+1) (y+1) n) : n=j ∨ n=k ∨ n=i := by
      have := u.only n v
      omega
    have d := force l flip hn
    have e := force r flip (fun v => hn (uj.mpr v))
    exact uk.elim (fun z => z.2 e) (fun z => z.1 d)
  refine ⟨_,_,_,u,?_⟩
  rcases uk with ⟨d,_⟩|⟨_,e⟩
  · exact .inl ⟨fi,d,fj⟩
  exact .inr ⟨ui.mp fi,e,uj.mp fj⟩

end LangtonsAnt.Basin.Weir
