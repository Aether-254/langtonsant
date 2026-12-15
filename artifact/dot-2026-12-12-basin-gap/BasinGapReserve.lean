import BasinGapBuckets
import BasinFordForward

/-!
# One spare label leaves an entire entrance parity thin

Each full-drift column has both a horizontal and a vertical query.
In either parity, a total budget of M labels therefore gives
exactly one in each of the M residues.
-/
namespace LangtonsAnt.Basin.Gap
open Tier Spray Ford Ripple.Fibre

variable {s : State} {v : Point} {P : Nat} {X c : Int} {b : Bool}

theorem alternate (s : State) (i : Nat) : axis s (i+1)=(!axis s i) := by
  unfold axis
  rw [run_succ,step]
  dsimp only
  cases (run s i).dir <;> cases (run s i).board (run s i).pos <;> rfl

theorem tagged (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1)
    (b : Bool) (hc : 0≤c) (hc' : c<v.1) : 1≤bill (bucket s P v b) c := by
  obtain ⟨X,N,hm,hw,he,hg⟩ := Tier.choose h hv hc hc'
  obtain ⟨t,_,ht⟩ := Spray.crossing hw (by omega : X≤(run s N).pos.1)
  have h₁ : axis s t=true := by unfold axis;rw [first_heading hw ht];rfl
  obtain ⟨i,hx,ha⟩ : ∃ i, (run s i).pos.1=X ∧ axis s i=b := by
    cases b
    · exact ⟨t+1,(vertical _ h₁).1.trans ht.1,by rw [alternate,h₁];rfl⟩
    · exact ⟨t,ht.1,h₁⟩
  have hh := occupied_site h hp (t:=i) (fun j hj => by rw [hx];exact hg j hj) ha
  apply at_least _ [(phaseLabel v (run s i).pos).2] (by simp)
  intro y hy
  rw [List.mem_singleton.mp hy]
  simpa only [phaseLabel,hx,hm] using hh

theorem one (L : List Point) (m : Nat) (hl : L.length≤m)
    (hh : ∀ x : Int, 0≤x → x<m → 1≤bill L x)
    (hc : 0≤c) (hc' : c<m) : bill L c=1 := by
  have hh' : 1≤bill L c := hh _ hc hc'
  have h (n : Nat) (hn : n≤m) :
      n+(if c<n then bill L c-1 else 0)≤part L 0 n := by
    induction n with
    | zero => rw [ite_eq_right (by omega : ¬c<(0:Nat))];exact Nat.zero_le _
    | succ n ih =>
      have hi := ih (by omega)
      have hx := hh n (by omega) (by omega)
      rw [Tier.next,Int.zero_add]
      by_cases he : c=n
      · rw [he] at hi ⊢
        split at hi <;> split <;> omega
      · split at hi <;> split <;> omega
  have ht := h m (Nat.le_refl _)
  have hu : part L 0 m≤L.length := List.length_filter_le _ _
  rw [ite_eq_left hc'] at ht
  omega

theorem single (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1)
    (hb : (bucket s P v b).length≤v.1.natAbs)
    (hg : ∀ i, i<2*P*P → (run s i).pos.1<X) : Single s X b := by
  intro i j hi hj ha hd
  have hl := one (c:=X%v.1) _ _ hb (fun x hx hy => tagged h hp hv b hx (by omega))
    (Int.emod_nonneg X (by omega)) (by have := Int.emod_lt_of_pos X hv;omega)
  have hw := occupied_site h hp (t:=i) (fun k hk => by rw [hi];exact hg k hk) ha
  have hz := occupied_site h hp (t:=j) (fun k hk => by rw [hj];exact hg k hk) hd
  apply Prod.ext (hi.trans hj.symm)
  by_cases he : (run s i).pos.2=(run s j).pos.2
  · exact he
  let ys := [(run s i).pos.2,(run s j).pos.2]
  have hn : ys.Nodup := by simp [ys,he]
  have hl' := distinct hv X ys hn
  have hu : 2≤bill (bucket s P v b) (X%v.1) := by
    apply at_least _ _ hl'
    intro y hy
    obtain ⟨p,hy,rfl⟩ := List.mem_map.mp hy
    rcases List.mem_cons.mp hy with h'|h'
    · rw [h'];simpa only [phaseLabel,hi] using hw
    · rw [List.mem_singleton.mp h'];simpa only [phaseLabel,hj] using hz
  omega

theorem thin (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1)
    (hk : (rankZeroReps P (readColor s)).length≤2*v.1.natAbs+1) :
    ∃ A b, s.pos.1+1<A ∧ Thin s A b := by
  have hh := partition s P v
  obtain ⟨b,hb⟩ : ∃ b, (bucket s P v b).length≤v.1.natAbs := by
    by_cases he : (bucket s P v false).length≤v.1.natAbs
    · exact ⟨false,he⟩
    exact ⟨true,by omega⟩
  refine ⟨s.pos.1+(2*P*P:Nat)+2,b,by omega,?_⟩
  intro X hx
  exact single h hp hv hb (fun i hi => by have := prefix_bound s i;omega)

end LangtonsAnt.Basin.Gap
