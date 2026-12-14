import FoldSpan

/-!
# Restoring the entire translated ledger from finite port information

Only the target's successful returns, its heights, and a finite film
are required. Projecting each first trip into the x=0 frame identifies
the duration exactly. The result recovers both the entire half-plane
board at the last launch and the ordered internal ledger.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {s t w : State} {Y y d : Int} {l a r : List Int} {n F : Nat} {B : Board}

private theorem enter (ht : Entry t) (hy : t.pos.2=y+d)
    (hb : ∀ p : Point, 0≤p.1 → t.board (addPoint p (1,d))=B p) :
    Mirrors 0 (1,d) (launch B y) t := by
  refine ⟨?_,ht.2,hb⟩
  apply Prod.ext
  · simpa only [addPoint,launch,Int.zero_add] using ht.1
  exact hy

private theorem project_trip (hm : Mirrors 0 (1,d) (launch B y) s)
    (hn : 0<n) (hw : (run s n).pos.1<1) (hp : ∀ j, j<n → 1≤(run s j).pos.1)
    (hf : (returned F (launch B y)).pos.1<0) (Y : Int) :
    visits s 1 n=[y+d] ∧
    visits s (Y+1) n=(visits (launch B y) Y (duration F (launch B y))).map (·+d) ∧
    Mirrors 0 (1,d) (returned F (launch B y)) (run s n) := by
  have hh (j : Nat) (hj : j≤n) : Mirrors 0 (1,d) (run (launch B y) j) (run s j) :=
    mirror_from_source (s:=s) (i:=0) hm (Nat.zero_le j)
      (fun i _ hi => hp i (by omega))
  have hx (j : Nat) (hj : j≤n) :
      (run s j).pos.1=(run (launch B y) j).pos.1+1 := congrArg Prod.fst (hh j hj).1
  have hi (j : Nat) (hj : j<n) : 0≤(run (launch B y) j).pos.1 := by
    have := hx j (by omega)
    have := hp j hj
    omega
  obtain ⟨_,he,hg⟩ := duration_valid F (launch B y)
  rw [he] at hf
  have hd : duration F (launch B y)=n := by
    by_cases ha : duration F (launch B y)<n
    · exact (Int.not_lt_of_ge (hi _ ha) hf).elim
    by_cases hb : n<duration F (launch B y)
    · have := hg n hb
      have := hx n (Nat.le_refl _)
      omega
    omega
  have hv (Z : Int) : visits s (Z+1) n=(visits (launch B y) Z n).map (·+d) := by
    apply visits_shift _ _ (1,d)
    intro j hj
    have := hh j (by omega)
    exact ⟨this.1,this.2.1⟩
  rw [he,hd]
  refine ⟨?_,hv Y,hh n (Nat.le_refl _)⟩
  have h := hv 0
  rw [Int.zero_add,visits_zero rfl rfl hn hi] at h
  exact h

theorem Film.restore (h : Film Y s t l a) (hs : Entry s) (ht : Entry t)
    (hm : Mirrors 0 (1,d) (launch B y) s)
    (hl : l++[t.pos.2]=(y::r).map (·+d)) (hr : Ready F (launch B y) r) :
    Mirrors 0 (1,d) (rebuild F (launch B y) r) t ∧
    a=(past F Y (launch B y) r).map (·+d) := by
  induction r generalizing s l a B y with
  | nil =>
    have hh := congrArg List.length hl
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_map] at hh
    cases h with
    | stop => exact ⟨hm,rfl⟩
    | tick _ _ =>
      rw [stamp,ite_eq_left ⟨hs.2,hs.1⟩,List.singleton_append,List.length_cons] at hh
      omega
    | off hx _ _ _ => have := hs.1;omega
  | cons z r ih =>
    rw [Ready] at hr
    obtain ⟨hf,hr⟩ := hr
    rcases h.span (Int.le_of_eq hs.1.symm) ht with ⟨_,he,_⟩|⟨n,u,b,hn,hw,hp,hu,hb,hg⟩
    · rw [he] at hl
      have := congrArg List.length hl
      simp at this
    obtain ⟨hv,ha,hc⟩ := project_trip hm hn hw hp hf Y
    rw [hu,hv,List.singleton_append,List.cons_append,List.map_cons] at hl
    have he := (List.cons.inj hl).2
    obtain ⟨w,_,hw,hb',hf,hy⟩ := hg.head hw ht
    rw [hy,List.map_cons] at he
    have hm' : Mirrors 0 (1,d) (launch (returned F (launch B y)).board z) w := by
      apply enter hw (List.cons.inj he).1
      intro p hp
      exact (hb' _ (by simp only [addPoint];omega)).trans (hc.2.2 p hp)
    obtain ⟨hm',hb''⟩ := ih hf hw hm' (List.cons.inj hl).2 hr
    rw [rebuild,past,List.map_append,hb,ha,hb'']
    exact ⟨hm',rfl⟩

theorem Film.blank (h : Film Y (launch (fun _ => false) 0) t l a) (ht : Entry t)
    (hl : l++[t.pos.2]=heights (d,r)) (hr : Settled F r) :
    Mirrors 0 (1,d) (seed F r) t ∧ a=(prior F r Y).map (·+d) := by
  obtain ⟨w,_,hw,hb,hf,hy⟩ := h.head (show (0:Int)<1 by decide) ht
  have he := hl
  rw [hy,heights,List.map_cons] at he
  have hm : Mirrors 0 (1,d) (launch (fun _ => false) 0) w := by
    apply enter hw (List.cons.inj he).1
    intro p hp
    exact hb (addPoint p (1,d)) (by simp only [addPoint];omega)
  exact hf.restore hw ht hm hl hr

#print axioms Film.restore
#print axioms Film.blank

end LangtonsAnt.FreshPieces.Fold
