// Exhaustive search for defects of a clean wall that repeat, shifted by (s, b*m), after m laps (b = new rows per lap).
// WALL 0 is V, the wall of the known spirals; the others are the walls of tools/walls.py in nasqret/langton.
// Same equation and same window as ../fold.rs, but depth first and with exact states:
//  * a state is packed without loss into K 64-bit words, and only equal packed states are merged;
//  * the table of visited states has a fixed size. If it is full, old entries are overwritten. That can only cause
//    repeated work, never a lost branch, so "EXHAUSTED" does not depend on hashes or on the table size;
//  * a state that is met again while it is still on the current path is a cycle: a second periodic wall (or V at another height).
// usage: dfs WALL m s B rows-above rows-below log2(table) seconds        K is a compile-time constant (env K); K<=4 also means at most 32 columns
use std::{collections::{HashMap,HashSet},env,time::Instant};
const K:usize=parse(env!("K")); const fn parse(s:&str)->usize{let b=s.as_bytes();(b[0]-b'0')as usize}
// word, mirrored (wall on the ant's right), start heading, rows read relative to the start of the word, shift per lap (a mod px, b), px, columns between laps at the start
struct W{n:&'static str,w:&'static [u8],mir:bool,h:u8,lo:i32,hi:i32,a:i32,b:i32,px:i32,gap:i32}
const WS:[W;6]=[W{n:"V",w:b"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR",mir:false,h:0,lo:-4,hi:0,a:2,b:2,px:4,gap:6},
 W{n:"24 steps",w:b"RLRRRRLRRRRLLLLRLLLLRLLR",mir:false,h:3,lo:-1,hi:2,a:3,b:1,px:4,gap:5},
 W{n:"48 steps",w:b"RRRLRRLRRLRRLLRRRRLLRRLLLLRRLLRLRRRRLRRRRLLLLRLR",mir:false,h:3,lo:-2,hi:3,a:2,b:4,px:4,gap:6},
 W{n:"one line",w:b"RRRLLLLRLLLLRLRRRRLR",mir:false,h:3,lo:-1,hi:2,a:1,b:3,px:2,gap:5},
 W{n:"three lines",w:b"LLLRRRRLRRRRLRLLLLRL",mir:false,h:3,lo:-2,hi:1,a:1,b:1,px:2,gap:5},
 W{n:"one line, wall on the right",w:b"LRRL",mir:true,h:3,lo:-1,hi:0,a:1,b:1,px:2,gap:5}];
const N:usize=if K>4{64}else{32}; const M:usize=4;
const DX:[i32;4]=[0,1,0,-1]; const DY:[i32;4]=[1,0,-1,0]; type Key=[u64;K];
#[derive(Clone,Copy)] struct Ant{x:i32,y:i32,h:u8,min:i32}
#[derive(Clone)] struct St{kn:[u16;N],a0:[u16;N],cur:[u16;N],ant:[Ant;M],steps:u32}
#[derive(Clone,Copy)] struct P{m:usize,s:i32,b:i32,top:i32,bot:i32,chk:i32,d:i32,mir:bool}
#[derive(PartialEq)] enum Ev{Ok,Need,DieB,DieH,DieC}
#[inline] fn ix(x:i32)->usize{(x as usize)&(N-1)}
struct Tab{t3:Vec<u32>,t5:Vec<u32>,p3:u64,p5:u64}
impl St{
 // which lap moves: the last one, unless it would run into cells that the lap before it may still change
 fn next(&self,p:&P)->usize{ for l in (1..p.m).rev(){ if self.ant[l].x>self.ant[l-1].min+p.b{return l} } 0 }
 // column c is final after lap m: impose A0(c,y) = A_m(c+s,y+2m)
 fn fin(&mut self,p:&P,c:i32)->bool{ if c>p.chk{return true} let i=ix(c); let d=p.d;
  for y in (p.bot..=p.top).rev(){ let r=1u16<<(y-p.bot);
   let want=if y+d>p.top{Some(false)}else if p.s>=0{let j=ix(c+p.s);let q=1u16<<(y+d-p.bot);if self.kn[j]&q!=0{Some(self.cur[j]&q!=0)}else{None}}else{None};
   if let Some(w)=want{ if self.kn[i]&r!=0{if (self.a0[i]&r!=0)!=w{return false}}else{self.kn[i]|=r;if w{self.a0[i]|=r;self.cur[i]|=r}} }
   if p.s<0&&y-d>=p.bot{let j=ix(c-p.s);let q=1u16<<(y-d-p.bot);if self.kn[j]&q!=0{let w=self.a0[j]&q!=0;if self.kn[i]&r!=0{if (self.cur[i]&r!=0)!=w{return false}}else{self.kn[i]|=r;if w{self.a0[i]|=r;self.cur[i]|=r}}}} } true }
 fn step(&mut self,p:&P,g:Option<bool>,rd:&mut u8)->Ev{ let l=self.next(p); let a=self.ant[l]; if a.x>a.min+p.b{return Ev::DieB} if a.y>p.top||a.y<p.bot{return Ev::DieH}
  let last=p.m-1;
  if a.x<a.min{ if l==0{let i=ix(a.x);self.kn[i]=0;self.a0[i]=0;self.cur[i]=0} self.ant[l].min=a.x; if l==last&&!self.fin(p,a.x+p.b+1){return Ev::DieC} }
  let i=ix(a.x);let r=1u16<<(a.y-p.bot);
  if self.kn[i]&r==0{ let d=p.d; let f=self.ant[last].min+p.b; let w=if a.y+d>p.top{Some(false)}else if p.s>=0&&a.x+p.s>f&&a.x<=p.chk{let j=ix(a.x+p.s);let q=1u16<<(a.y+d-p.bot);if self.kn[j]&q!=0{Some(self.cur[j]&q!=0)}else{None}}else{None};
   let w=match w.or(g){Some(w)=>w,None=>return Ev::Need}; self.kn[i]|=r;if w{self.a0[i]|=r;self.cur[i]|=r} }
  let v=self.cur[i]&r!=0; *rd=v as u8; self.cur[i]^=r; let h=(a.h+if v!=p.mir{3}else{1})&3; let t=&mut self.ant[l]; t.h=h;t.x+=DX[h as usize];t.y+=DY[h as usize]; self.steps+=1; Ev::Ok }
 // lossless key, translation in x removed; mixed-radix digits pushed into K words
 fn key(&self,p:&P,tb:&Tab)->Key{ let x0=self.ant[0].min; let f=self.ant[p.m-1].min+p.b; let mut o=[0u64;K]; let(mut k,mut acc,mut cap)=(0usize,1u64,1u128<<63);
  let mut put=|v:u64,n:u64|{ assert!(v<n); if (cap/n as u128)<1{o[k]=acc;k+=1;assert!(k<K,"K too small");acc=1;cap=1u128<<63;} acc=acc*n+v; cap/=n as u128; };
  for l in 0..p.m{let a=self.ant[l]; put((a.x-a.min+1)as u64,p.b as u64+3); put((a.y-p.bot+1)as u64,(p.top-p.bot+3)as u64); put(a.h as u64,4); if l>0{put((a.min-self.ant[l-1].min+8)as u64,64)}}
  for c in x0..=f+p.s.abs(){let i=ix(c);let kn=self.kn[i]as usize; if c<=f{put((tb.t5[kn]+tb.t5[self.a0[i]as usize&kn]+2*tb.t5[self.cur[i]as usize&kn])as u64,tb.p5)}
    else if p.s>=0{debug_assert!(kn as u32==(1<<(p.top-p.bot+1))-1);put((tb.t3[kn]+tb.t3[self.cur[i]as usize&kn])as u64,tb.p3)}else{put((tb.t3[kn]+tb.t3[self.a0[i]as usize&kn])as u64,tb.p3)} }
  o[k]=acc; o } }
fn hash(k:&Key)->u64{let mut h=0x9E3779B97F4A7C15u64;for v in k{h=(h^v).wrapping_mul(0xD6E8FEB86659FD93);h^=h>>32;} h.wrapping_mul(0xD6E8FEB86659FD93)}
fn main(){ let a:Vec<i64>=env::args().skip(1).map(|x|x.parse().unwrap()).collect(); let wl=&WS[a[0]as usize]; let a=&a[1..]; let m=a[0]as usize; let ul=wl.w.len(); let(s,b,ht,hb,lg,secs)=(a[1]as i32,a[2]as i32,a[3]as i32,a[4]as i32,a[5]as u32,a[6]as u64);
 let p=P{m,s,b,top:wl.b*(m as i32-1)+wl.hi+ht,bot:wl.lo-hb,chk:-40,d:wl.b*m as i32,mir:wl.mir}; let rows=(p.top-p.bot+1)as u32; assert!(rows<=16&&m<=M); assert!((m as i32)*(b+3)+s.abs()+4<N as i32); assert!((s-wl.a*m as i32).rem_euclid(wl.px)==0);
 let pw=|b:u32|->Vec<u32>{(0..1usize<<rows).map(|v|(0..rows).filter(|i|v>>i&1==1).map(|i|b.pow(i)).sum()).collect()}; assert!(rows<=13); let tb=Tab{t3:pw(3),t5:pw(5),p3:3u64.pow(rows),p5:5u64.pow(rows)};
 let z=Ant{x:0,y:0,h:0,min:1}; let mut st=St{kn:[0;N],a0:[0;N],cur:[0;N],ant:[z;M],steps:0};
 for l in 0..m{let x=-wl.gap*l as i32;st.ant[l]=Ant{x,y:wl.b*l as i32,h:wl.h,min:x+1}}
 // clean wall first: it must be a solution of the equation; keep its branch points over one period
 let mut ph=[0usize;M]; let mut cyc:Vec<(St,bool)>=vec![]; let mut clean:HashSet<Key>=HashSet::new(); let vv=|i:usize|(wl.w[i%ul]==b'L')!=wl.mir; let mut first:Option<Key>=None;
 loop{ let l=st.next(&p); {let t=st.ant[l]; if ph[l]<64&&t.x>-wl.gap*l as i32-8&&t.y>=p.bot&&t.y<=p.top{let i=ix(t.x);let q=1u16<<(t.y-p.bot);st.kn[i]|=q;if vv(ph[l]){st.cur[i]|=q}else{st.cur[i]&=!q}}}
  let mut r=9; let mut e=st.step(&p,None,&mut r); let mut l=l;
  if e==Ev::Need&&st.next(&p)!=l{l=st.next(&p);e=st.step(&p,None,&mut r);}
  if e==Ev::Need{ if first.is_some(){clean.insert(st.key(&p,&tb));cyc.push((st.clone(),vv(ph[l])))} e=st.step(&p,Some(vv(ph[l])),&mut r); }
  match e{Ev::Ok=>{},Ev::DieB=>panic!("V needs larger B"),Ev::DieH=>panic!("V needs more height"),_=>panic!("V inconsistent")}
  if r!=vv(ph[l])as u8{panic!("V mismatch lap {} phase {}",l,ph[l])} ph[l]+=1;
  if ph[m-1]>ul*45&&l==0&&ph[0]%ul==1{ let h=st.key(&p,&tb); match first{None=>first=Some(h),Some(h0)=>{assert!(h==h0,"V state not periodic");break}} } }
 let t0=Instant::now(); let n=1usize<<lg; let mut tab:Vec<Key>=vec![[0;K];n]; let(mut ins,mut evict,mut hits,mut cycles,mut long)=(0u64,0u64,0u64,0u64,0u64); let mut die=[0u64;3]; let mut maxd=0; let mut maxs=0;
 let mut sols:HashMap<String,u64>=HashMap::new(); let mut order=vec![]; let mut done=true; let mut frac=0f64;
 'all: for (ci,(c,g)) in cyc.iter().enumerate(){ let mut root=c.clone(); root.steps=0; let mut path:Vec<(St,Key,u8)>=vec![(root,[0;K],if *g{1}else{2})]; let mut on:HashSet<Key>=HashSet::new(); // third field: next choice; 1: only white, 2: only black, 0: white then black, 3: done
  while let Some(tp)=path.last_mut(){ let g=match tp.2{0=>{tp.2=2;false},1=>{tp.2=3;false},2=>{tp.2=3;true},_=>{let k=tp.1;path.pop();on.remove(&k);continue}};
   let mut u=tp.0.clone(); let s0=u.steps; let mut gg=Some(g); let mut r=0; let ok=loop{ let l=u.next(&p); match u.step(&p,gg,&mut r){Ev::Ok=>gg=None,Ev::Need=>if u.next(&p)==l{break true}, // else another lap moves first
    Ev::DieB=>{die[0]+=1;break false},Ev::DieH=>{die[1]+=1;break false},Ev::DieC=>{die[2]+=1;break false}} if u.steps-s0>200000{long+=1;break false} };
   if !ok{continue} let k=u.key(&p,&tb);
   let isv=clean.contains(&k); if isv||on.contains(&k){ let from=if isv{0}else{cycles+=1; if cycles>6{continue} path.iter().find(|q|q.1==k).unwrap().0.steps}; let mut w=vec![String::new();m]; let mut t=c.clone(); t.steps=0; let mut p0=t.ant; // replay the choices for the words
     let ch:Vec<bool>=path.iter().enumerate().map(|(i,q)|if i==0{!cyc[ci].1}else{q.2==3}).collect(); let mut i=0; let mut gg=Some(ch[0]);
     while t.steps<u.steps{ if t.steps==from{p0=t.ant} let l=t.next(&p); let mut r=0; match t.step(&p,gg,&mut r){Ev::Ok=>{gg=None;if t.steps>from{w[l].push(if (r==1)!=wl.mir{'L'}else{'R'})}},Ev::Need=>if t.next(&p)==l{i+=1;gg=Some(ch[i])},_=>panic!("replay")} }
     let d=format!("steps={:?} advance={:?} words={:?}",w.iter().map(|x|x.len()).collect::<Vec<_>>(),(0..m).map(|l|(t.ant[l].x-p0[l].x,t.ant[l].y-p0[l].y)).collect::<Vec<_>>(),w); if !isv{println!("  CYCLE entered after {} steps: {}",from,d);continue} let e=sols.entry(d.clone()).or_insert(0); if *e==0{order.push(d)} *e+=1; continue }
   let h=(hash(&k)>>(64-lg))as usize&!3; let bk=&mut tab[h..h+4]; if bk.contains(&k){hits+=1;continue}
   ins+=1; let v=match bk.iter().position(|q|q[0]==0){Some(v)=>v,None=>{evict+=1;(hash(&k)&3)as usize}}; bk[v]=k;
   maxs=maxs.max(u.steps); on.insert(k); path.push((u,k,0)); maxd=maxd.max(path.len());
   if ins&0xfffff==0{ if t0.elapsed().as_secs()>secs{ frac=ci as f64/cyc.len()as f64; let mut z=1.0/cyc.len()as f64; for q in &path[1..]{z*=0.5; if q.2==3{frac+=z}} done=false; break 'all } } } }
 println!("wall {}: m={} s={} B={} rows {}..{}: {} states={} evicted={} merged={} cycles={} max steps={} max depth={} cut: backtrack={} height={} inconsistent={} long={} time={:.0}s{}",wl.n,m,s,b,p.bot,p.top,if done{"EXHAUSTED"}else{"time limit"},ins,evict,hits,cycles,maxs,maxd,die[0],die[1],die[2],long,t0.elapsed().as_secs_f64(),if done{String::new()}else{format!(" (about {:.1e} of the tree walked)",frac)});
 println!("  JOINTS={}",order.len()); for d in order.iter().take(8){println!("  {}",d)} }
