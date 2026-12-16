import BasinGridCurve
import BasinGridHot

/-!
# A permanently entered diagonal strip

If the normalized east side is a diagonal half-strip, each fixed
transverse cut is finite and eventually abandoned. Since the east
coordinate remains unbounded, the last departure must be to its east.
-/
namespace LangtonsAnt.Basin.Grid

variable {s : State} {X B : Int} {q : Bool}

theorem east_final (he : East s)
    (hb : ∀ x y, X≤x → At s q x y → B≤x+y ∧ x+y≤B+13) :
    ∃ T, ∀ n, T≤n → X≤(run s n).pos.1 := by
  have hh (u) (hr : Hot s u) (hu : X≤u.1) : height q u≤B+13 := by
    obtain ⟨i,_,hi⟩ := hr 0
    have hm : At s q u.1 (sign q u.2) := by
      rw [At,sign_twice];exact ⟨i,hi⟩
    exact (hb _ _ hu hm).2
  let cells := (List.range 14).map fun (i:Nat) => (X,sign q (B-X+i))
  obtain ⟨T,hT⟩ := recurrent_tail (fun i => (run s i).pos) cells
  have away (n : Nat) (hn : T≤n) (hx : (run s n).pos.1=X) : False := by
    let y := sign q (run s n).pos.2
    have hy : At s q X y := by
      unfold At y
      rw [sign_twice]
      exact ⟨n,Prod.ext hx rfl⟩
    have := hb X y (Int.le_refl _) hy
    have hm : (run s n).pos∈cells := by
      refine List.mem_map.mpr ⟨(X+y-B).toNat,List.mem_range.mpr (by omega),?_⟩
      rw [show B-X+(X+y-B).toNat=y by omega]
      exact Prod.ext hx.symm (sign_twice _ _)
    exact not_hot hh (hT n hn hm) (Int.le_of_eq hx.symm)
  refine ⟨T,?_⟩
  intro n hn
  apply Int.le_of_not_gt
  intro hx
  obtain ⟨m,hm⟩ := he (max X (s.pos.1+n))
  have := prefix_bound s m
  have hnext : X≤(run (run s n) (m-n)).pos.1 := by
    rw [←run_add,show n+(m-n)=m by omega];omega
  obtain ⟨k,_,hk⟩ := Spray.crossing hx hnext
  exact away (n+k) (by omega) (by rw [run_add];exact hk.1)

theorem Narrow.half (h : Narrow s) (o : Oct.Checked) (hf : FiniteSupport s.board)
    (he : East s) :
    ∃ (q : Bool) (B : Int) (T : Nat), ∀ n, T≤n →
      B≤height q (run s n).pos ∧ height q (run s n).pos≤B+13 := by
  obtain ⟨q,A,b,hs,hd⟩ := h.sign_choice o hf he
  obtain ⟨X,B,_,hb⟩ := hs.straight hd h o hf
  obtain ⟨T,ht⟩ := east_final he hb
  refine ⟨q,B,T,?_⟩
  intro n hn
  exact hb _ _ (ht n hn) (by rw [At,sign_twice];exact ⟨n,rfl⟩)

end LangtonsAnt.Basin.Grid
