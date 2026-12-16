import BasinInletWest

/-!
# Deep records guarded over the full western history

The earlier visits at t<A are all in one finite time prefix.
Place the search threshold at least one below the common strict
rank bound of that prefix. This lets the exposed-corner parity
argument extend all the way through column A, with no hidden
assumption that columns to its west were initially white.
-/
namespace LangtonsAnt.Basin.Inlet
open Reed Gulf Grid Cone

def Campaign (s : State) (w : Nat) (q : Bool) (R : Int → Int → Int → Prop) :=
  ∀ A k : Int, ∃ x a X y, A≤x ∧ Sharp s w q x a X y ∧ R k X y

variable {s : State} {w : Nat} {q : Bool} {R : Int → Int → Int → Prop}

theorem Campaign.sample (h : Campaign s w q R) (hf : FiniteSupport s.board)
    (g : Gone s q) (n : Nat) (k : Int) : ∃ e : Sample s w q n, R k e.X e.y := by
  obtain ⟨E,hE⟩ := prefix_clear hf n
  obtain ⟨S,hS⟩ := prefix_clear (finiteSupport_rotate hf (Grid.roll q)) n
  obtain ⟨C,hC⟩ := g.spatial (max (n:Int) (S+n))
  obtain ⟨x,a,X,y,hx,hb,hr⟩ := h (max (n:Int) (max C (E+n))) k
  have := hC (by omega) hb.first.start
  have v : Virgin s q x a n n := by
    intro i hi
    obtain ⟨hs,hc⟩ := hE (x-n) (by omega) i hi
    obtain ⟨hu,ht⟩ := hS (-a-n) (by omega) i hi
    rw [rotate_run] at hu ht
    simp only [rotateState,(turned _ q).1] at hu
    exact ⟨hs,hc,by omega,ht⟩
  exact ⟨⟨x,a,X,y,by omega,by omega,hb,v,hb.virgin v⟩,hr⟩

theorem wind (h : Cap s w) (hw : w≤11) (hf : FiniteSupport s.board)
    (g : Gone s q) (a : Abyss s q) : Campaign s w q (fun k X y => Wall s q X y ∧ X+y≤k) := by
  intro B k
  obtain ⟨C,hC,hc⟩ := DiagonalStrip.fresh_east_cut hf
  let A := max B C
  have ha : B≤A ∧ C≤A := by unfold A;omega
  obtain ⟨T,hT⟩ := g A
  obtain ⟨U,hU⟩ := g ((run s T).pos.1+1)
  let J := max T U
  have hu : T≤J ∧ U≤J := by unfold J;omega
  obtain ⟨_,K,_,hK⟩ := western g A
  let L := min (min k (K-1)) (min (rank s q 0-J) (rank s q T-14))
  obtain ⟨X,y,d,hl⟩ := first_drop h (very_low a g A L)
  obtain ⟨j,hj,hj'⟩ := at_rank d.low
  have := rank_bound s q j
  unfold L at hl
  have hjT : T≤j := by omega
  have := (hU j (by omega)).1
  obtain ⟨x,b,hx,he,hb,hr⟩ := d.cross h hw
    (fun n hn => (hT n hn).1) (by omega) (by omega) j hjT hj
  have hs : s.pos.1<A := by omega
  have hz : Clear s A := fun p hp => hc _ (by omega)
  have sharp := d.sharp h hw hs hz hx (by omega) hb hr
  exact ⟨x,b,X,y,by omega,sharp,drop_wall d sharp hs hz hK (by omega),by omega⟩

theorem deep (h : Cap s w) (hw : w≤11) (hf : FiniteSupport s.board)
    (g : Gone s q) (a : Abyss s q) :
    ∃ f : (n : Nat) → Sample s w q n, ∀ n, Wall s q (f n).X (f n).y ∧
      (f n).X+(f n).y≤ -(n:Int)-14 ∧ (f n).x+(f n).a≤ -(n:Int) := by
  have hh (n : Nat) := (wind h hw hf g a).sample hf g n (-(n:Int)-14)
  refine ⟨fun n => Classical.choose (hh n),?_⟩
  intro n
  have hu := Classical.choose_spec (hh n)
  have hb := (Classical.choose (hh n)).record.gap
  exact ⟨hu.1,hu.2,by dsimp only;have := hu.2;omega⟩

end LangtonsAnt.Basin.Inlet
