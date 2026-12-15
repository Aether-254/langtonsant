import AxialPressure

namespace LangtonsAnt.AxialRails
open TwoCellAxial Search

private theorem zero_beyond_frame {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w=(2,0))
    {l u : Int} (hlen : l<u) (hl : nCnt P w (l-1)=0) (hu : nCnt P w u=0)
    (hp : ∀ z : Int, l≤z → z<u → 0<nCnt P w z)
    {y : Int} (hy : y<l ∨ u≤y) : nCnt P w y=0 := by
  by_cases hh : 0<nCnt P w y
  · have ht := hp l (by omega) hlen
    rcases hy with hy|hy
    · by_cases he : y=l-1
      · exact he.symm ▸ hl
      · have hc := positive_between h hd hh ht (show y<l-1 by omega) (show l-1<l by omega)
        omega
    · by_cases he : y=u
      · exact he.symm ▸ hu
      · have hc := positive_between h hd ht hh hlen (show u<y by omega)
        omega
  · omega

private theorem unchanged_spent_of_zero {P : Nat} {w : Nat → Bool}
    (i j : Nat) (h : ∀ r<j, nCnt P w (minY P w+(i+r:Nat))=0) :
    spent P w (i+j)=spent P w i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := ih (fun r hr => h r (by omega))
    rw [show i+(j+1)=i+j+1 by omega,spent_succ,hh,h j (by omega),Nat.add_zero]

theorem traffic_eq_total_in_frame {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : wordDrift P w=(2,0))
    {l u : Int} (hlen : l<u) (hl : nCnt P w (l-1)=0) (hu : nCnt P w u=0)
    (hp : ∀ z : Int, l≤z → z<u → 0<nCnt P w z) :
    traffic P w l true ((u-l).toNat)=P/4 := by
  have hm : minY P w < l := by
    by_cases he : minY P w < l
    · exact he
    · have hz := (counts_zero_of_outside h.1 hd (Or.inl (show l≤minY P w by omega))).2.2.2.2
      have := hp l (by omega) hlen
      omega
  have hM : u≤maxY P w := by
    by_cases he : u≤maxY P w
    · exact he
    · have hz := (counts_zero_of_outside h.1 hd (Or.inr (show maxY P w≤u-1 by omega))).2.2.2.2
      have := hp (u-1) (by omega) (by omega)
      omega
  let a := (l-minY P w).toNat
  let b := (u-l).toNat
  let n := rowCount P w+1
  let c := n-(a+b)
  have hm' := minY_add_rowCount P w
  have ha : minY P w+(a:Int)=l := by dsimp [a]; omega
  have hab : minY P w+(a:Int)+(b:Int)=u := by dsimp [b]; omega
  have hn : a+b+c=n := by dsimp [c,n]; omega
  have hz0 : spent P w a=0 := by
    have hz := unchanged_spent_of_zero (P:=P) (w:=w) 0 a (fun r hr =>
      zero_beyond_frame h hd hlen hl hu hp (Or.inl (by omega)))
    simpa [spent] using hz
  have hz1 := unchanged_spent_of_zero (P:=P) (w:=w) (a+b) c (fun r hr => by
    apply zero_beyond_frame h hd hlen hl hu hp
    exact Or.inr (by omega))
  rw [hn,show spent P w n=P/4 from spent_total h hd,spent_add,ha,hz0,Nat.zero_add] at hz1
  exact hz1.symm

theorem frame_width_cost_sharp_of_caps {P : Nat} {w : Nat → Bool}
    (h14 : Stream.Closed (Stream.start true root 4 14))
    (h21 : Stream.Closed (Stream.start false root 2 21))
    (h : ConsistentWord P w) (hd : wordDrift P w=(2,0))
    {l u : Int} (hlen : 8≤u-l) (hl : nCnt P w (l-1)=0) (hu : nCnt P w u=0)
    (hp : ∀ z : Int, l≤z → z<u → 0<nCnt P w z) :
    8*(u-l)+84≤(P:Int) := by
  have ht := frame_width_cost_of_caps h14 h21 h hd hlen hl hu hp
  have hmod := (drift_two_zero_mod_eight h hd).1
  omega

theorem wall_saturation_156_of_caps {w : Nat → Bool}
    (h14 : Stream.Closed (Stream.start true root 4 14))
    (h21 : Stream.Closed (Stream.start false root 2 21))
    (h : ConsistentWord 156 w) (hd : wordDrift 156 w=(2,0)) :
    ∃ l : Int, nCnt 156 w (l-1)=0 ∧ nCnt 156 w (l+9)=0 ∧
      (∀ z : Int, l≤z → z<l+9 → 0<nCnt 156 w z) ∧
      (traffic 156 w l true 5, nCnt 156 w (l+5),traffic 156 w (l+9) false 3) ∈
        [(15,2,22),(15,1,23),(16,1,22)] := by
  obtain ⟨l,u,hlu,hl,hu,hp,_⟩ := cut_frame_nine h hd
  have hc := frame_width_cost_sharp_of_caps h14 h21 h hd (by omega) hl hu hp
  have he : u=l+9 := by omega
  subst u
  have hb := chain_from_bottom h hd (by decide : (156:Int)=8*19+4) (y:=l) (n:=5)
    (fun j hj hk => hp j hj (by omega))
  have ht := chain_from_top h hd (by decide : (156:Int)=8*19+4) (y:=l+9) (n:=3)
    (fun j hj hk => hp j (by omega) hk)
  rw [cut_zero h hd 19 _ hl] at hb
  rw [cut_zero h hd 19 _ hu] at ht
  have hlo := traffic_bound (by decide : (4:Int)≤19) (Stream.close_start h14) hb
  have hhi := traffic_bound (by decide : (4:Int)≤19) (Stream.close_start h21) ht
  have hmid := hp (l+5) (by omega) (by omega)
  have htot := traffic_eq_total_in_frame h hd (by omega) hl hu hp
  rw [show (l+9-l).toNat=5+1+3 by omega,traffic_append,traffic_append 156 w l 5 1,
    ← traffic_reverse 156 w (l+↑(5+1 : Nat)) 3,
    show l+↑(5+1 : Nat)+↑(3:Nat)=l+9 by omega,
    show l+↑(5:Nat)=l+5 by omega] at htot
  rw [show traffic 156 w (l+5) true 1=nCnt 156 w (l+5) by simp [traffic],
    show (156:Nat)/4=39 by decide] at htot
  refine ⟨l,hl,hu,hp,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  omega

#print axioms traffic_eq_total_in_frame
#print axioms frame_width_cost_sharp_of_caps
#print axioms wall_saturation_156_of_caps
end LangtonsAnt.AxialRails
