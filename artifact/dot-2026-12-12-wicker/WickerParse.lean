import WickerGrammar

/-!
# A replaceable balanced interval in an arbitrary CFG parse

Every subparse is labelled by a suffix of a production right hand
side or of the one-symbol start phrase. These labels form a finite
list without any grammar normalization.
-/
namespace LangtonsAnt.Pigment.Wicker.Grammar
set_option maxHeartbeats 800000
variable {α : Type} {g : Grammar α} {w : List Bool} {s : Phrase α} {H : Nat}

def tails : Phrase α → List (Phrase α)
  | [] => [[]]
  | x::xs => (x::xs)::tails xs

def labels (g : Grammar α) :=
  tails [Sum.inl g.start] ++ g.rules.flatMap fun r => tails r.2

theorem top (s : Phrase α) : s∈tails s := by
  cases s <;> exact List.mem_cons_self ..

theorem snip {a : Symbol α} {t : Phrase α} (h : a::s∈tails t) : s∈tails t := by
  induction t with
  | nil => simp [tails] at h
  | cons b t ih =>
    rw [tails,List.mem_cons] at h
    rw [tails]
    apply List.mem_cons_of_mem
    rcases h with e|v
    · rw [(List.cons.inj e).2]
      exact top _
    exact ih v

theorem shorter {a : Symbol α} (h : a::s∈g.labels) : s∈g.labels := by
  rw [labels,List.mem_append,List.mem_flatMap] at h ⊢
  rcases h with v|⟨r,m,v⟩
  · exact .inl (snip v)
  exact .inr ⟨r,m,snip v⟩

theorem allowed {a : α} (h : (a,s)∈g.rules) : s∈g.labels :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,h,top s⟩)

def Piece (g : Grammar α) (H : Nat) (s : Phrase α) (w : List Bool) :=
  ∃ t∈g.labels, ∃ l u r : List Bool,
    w=l++u++r ∧ H<u.length ∧ u.length≤2*H ∧ g.Parse t u ∧
    ∀ z, g.Parse t z → g.Parse s (l++z++r)

theorem root (p : g.Parse s w) (h : s∈g.labels) (a : H<w.length)
    (b : w.length≤2*H) : g.Piece H s w :=
  ⟨s,h,[],w,[],by simp,a,b,p,fun _ v => by simpa using v⟩

theorem balanced (p : g.Parse s w) (h : s∈g.labels)
    (k : 0<H) (a : H<w.length) : g.Piece H s w := by
  induction p with
  | nil => simp at a
  | @terminal b s x p ih =>
    by_cases d : H<x.length
    · obtain ⟨t,m,l,u,r,e,v,z,g,c⟩ := ih (shorter h) d
      refine ⟨t,m,b::l,u,r,?_,v,z,g,fun _ w => .terminal (c _ w)⟩
      rw [e];rfl
    exact root (.terminal p) h a (by rw [List.length_cons];omega)
  | @expand a0 u s x y yes px py ix iy =>
    by_cases d : H<x.length
    · obtain ⟨t,m,l,w,r,e,v,z,q,c⟩ := ix (allowed yes) d
      refine ⟨t,m,l,w,r++y,?_,v,z,q,?_⟩
      · rw [e,List.append_assoc (l++w)]
      intro f pf
      rw [←List.append_assoc (l++f)]
      exact .expand yes (c f pf) py
    by_cases f : H<y.length
    · obtain ⟨t,m,l,w,r,e,v,z,q,c⟩ := iy (shorter h) f
      refine ⟨t,m,x++l,w,r,?_,v,z,q,?_⟩
      · simp only [e,List.append_assoc]
      intro b pb
      simpa only [List.append_assoc] using Parse.expand yes px (c b pb)
    exact root (.expand yes px py) h a (by rw [List.length_append];omega)

theorem selected (h : g.spells w) (k : 0<H) (a : H<w.length) :
    g.Piece H [Sum.inl g.start] w :=
  balanced (parse_iff.mpr h) (List.mem_append_left _ (top _)) k a

#print axioms shorter
#print axioms balanced
#print axioms selected
end LangtonsAnt.Pigment.Wicker.Grammar
