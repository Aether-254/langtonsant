import BasinOctReport

/-!
# A full eight-site column

The geometric hypothesis is about the *diameter* of the head poses on
each horizontal and vertical line. The local block theorem is about
the number of distinct queries, and only over a finite prefix. Here
they force entire, gapless intervals of eight sites on every late
column in an unbounded direction.
-/
namespace LangtonsAnt.Basin.Grid

def Seen (s : State) (x y : Int) : Prop := ∃ t, (run s t).pos=(x,y)

structure Narrow (s : State) : Prop where
  vertical : ∀ {x y z}, Seen s x y → Seen s x z → z≤y+7
  horizontal : ∀ {x y z}, Seen s y x → Seen s z x → z≤y+7

def East (s : State) : Prop := ∀ z : Int, ∃ i, z≤(run s i).pos.1

def Tile (f : Int → Prop) : Prop := ∃ b : Int, ∀ y, f y ↔ b≤y ∧ y≤b+7

def eight (b : Int) := (List.range 8).map fun (j : Nat) => b+(j:Int)

variable {s : State} {x y z : Int} {N k : Nat} {f : Int → Prop} {ys : List Int}

theorem eight_mem : y∈eight x ↔ x≤y ∧ y≤x+7 := by
  simp only [eight,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩;omega
  · intro h;exact ⟨(y-x).toNat,by omega,by omega⟩

theorem full_list (hd : ∀ {a b}, f a → f b → b≤a+7) (hn : ys.Nodup)
    (hf : ∀ y∈ys, f y) : ys.length≤8 ∧ (8≤ys.length → Tile f) := by
  by_cases he : ys=[]
  · simp [he]
  let b := ys.min he
  have hm : b∈ys := List.min_mem he
  have hb := hf b hm
  have cap {zs : List Int} (hu : zs.Nodup)
      (hs : ∀ y∈zs, f y) (hl : ∀ y∈zs, b≤y) : zs.length≤8 := by
    have hsub : zs ⊆ eight b := fun {y} hy => eight_mem.mpr ⟨hl y hy,hd hb (hs y hy)⟩
    simpa only [eight,List.length_map,List.length_range] using hu.length_le_of_subset hsub
  have hl : ∀ y∈ys, b≤y := (List.min?_eq_some_iff.mp (List.min?_eq_some_min he)).2
  refine ⟨cap hn hf hl,?_⟩
  intro hk
  have fills (t : Int) (ht : b≤t ∧ t≤b+7) : f t := by
    have hm' : t∈ys := by
      apply Classical.byContradiction
      intro h
      have hsub : (t::ys) ⊆ eight b := by
        intro a ha
        rw [eight_mem]
        rcases List.mem_cons.mp ha with rfl|ha
        · exact ht
        · exact ⟨hl _ ha,hd hb (hf _ ha)⟩
      have hu := (List.nodup_cons.mpr ⟨h,hn⟩).length_le_of_subset hsub
      simp only [List.length_cons,eight,List.length_map,List.length_range] at hu
      omega
    exact hf _ hm'
  have top := fills (b+7) (by omega)
  exact ⟨b,fun t => ⟨fun h => ⟨by have := hd h top;omega,hd hb h⟩,fills t⟩⟩

theorem Narrow.group (h : Narrow s) (hg : Tier.Group s N x k) :
    k≤8 ∧ (8≤k → Tile (Seen s x)) := by
  obtain ⟨ys,hu,rfl,hh⟩ := hg
  apply full_list (fun ha hb => h.vertical ha hb) hu
  intro y hy
  obtain ⟨i,_,hi⟩ := hh _ hy
  exact ⟨i,hi⟩

theorem initial {b : Int → Nat} (h : Oct.Pays b x) (hc : ∀ a, b a≤8) :
    8≤b x := by
  obtain ⟨m,hm,_,hp⟩ := h
  cases m with
  | zero => omega
  | succ m =>
    have he (a : Int) (n : Nat) : Oct.cash b a n≤8*n := by
      induction n with
      | zero => simp [Oct.cash]
      | succ n ih => rw [Oct.cash];have := hc (a+n);omega
    rw [Nat.add_comm m 1,Oct.cash_join] at hp
    have := he (x+(1:Nat)) m
    simp only [Oct.cash,Nat.zero_add,Int.natCast_zero,Int.add_zero] at hp
    omega

theorem Narrow.complete (h : Narrow s) (o : Oct.Checked) (hf : FiniteSupport s.board)
    (he : East s) : ∃ A : Int, s.pos.1<A ∧ ∀ x, A≤x → Tile (Seen s x) := by
  obtain ⟨A,ha,hc⟩ := DiagonalStrip.fresh_east_cut hf
  refine ⟨A,ha,?_⟩
  intro x hx
  obtain ⟨N,hn⟩ := he (x+12)
  have hh := o.local_block (s:=s) (X:=x) (by omega) (fun p hp => hc p (by omega)) hn
    (Spray.all_points s N)
  have hp : Oct.Pays (bill (Oct.sightings s N)) x :=
    hh.lift (fun _ _ => Nat.le_refl _)
  have cap (a : Int) := h.group (Oct.physical s N a)
  exact (cap x).2 (initial hp (fun a => (cap a).1))

end LangtonsAnt.Basin.Grid
