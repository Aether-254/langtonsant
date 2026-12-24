// Exhaustive search for wall defects ("joints") that reproduce themselves, shifted, after m laps.
// Frame: the ant travels in direction -x, the outside of the spiral is +y. Consecutive laps of the
// clean wall V^inf differ by (2 mod 4, +2). Unknown wall A0 must satisfy
//     A0(x) = A_m(x + sigma),  sigma = (s, 2m),  cells above the wall white.
// States are finite windows; equal states are merged, so an empty queue is a complete answer for (B,ht,hb).
use std::{collections::{HashMap,HashSet,VecDeque},env};
const VS:&[u8]=b"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; const N:usize=32;
const DX:[i32;4]=[0,1,0,-1]; const DY:[i32;4]=[1,0,-1,0];
#[derive(Clone,Copy)] struct Ant{x:i32,y:i32,h:u8,min:i32}
#[derive(Clone)] struct St{kn:[u16;N],a0:[u16;N],cur:[u16;N],ant:[Ant;3],steps:u32}
#[derive(Clone,Copy)] struct P{m:usize,s:i32,b:i32,top:i32,bot:i32,chk:i32}
enum Ev{Ok,Need(usize),DieB,DieH,DieC}
#[inline] fn ix(x:i32)->usize{(x as usize)&(N-1)}
impl St{
 fn next(&self,p:&P)->usize{ for l in (1..p.m).rev(){ if self.ant[l].x>self.ant[l-1].min+p.b{return l} } 0 }
 fn fin(&mut self,p:&P,c:i32)->bool{ if c>p.chk{return true} let i=ix(c); let d=2*p.m as i32;
  for y in (p.bot..=p.top).rev(){ let r=1u16<<(y-p.bot);
   // a0(c,y) = out(c+s,y+d)
   let want=if y+d>p.top{Some(false)}else if p.s>=0{let j=ix(c+p.s);let q=1u16<<(y+d-p.bot); if self.kn[j]&q!=0{Some(self.cur[j]&q!=0)}else{None}}else{None};
   if let Some(w)=want{ if self.kn[i]&r!=0{if (self.a0[i]&r!=0)!=w{return false}} else{self.kn[i]|=r;if w{self.a0[i]|=r;self.cur[i]|=r}} }
   if p.s<0&&y-d>=p.bot{let j=ix(c-p.s);let q=1u16<<(y-d-p.bot); if self.kn[j]&q!=0{let w=self.a0[j]&q!=0; if self.kn[i]&r!=0{if (self.cur[i]&r!=0)!=w{return false}}else{self.kn[i]|=r;if w{self.a0[i]|=r;self.cur[i]|=r}}}}
  } true }
 // one ant step; g = value for an undetermined cell
 fn step(&mut self,p:&P,g:Option<bool>,rd:&mut u8)->Ev{ let l=self.next(p); let a=self.ant[l]; if a.x>a.min+p.b{return Ev::DieB} if a.y>p.top||a.y<p.bot{return Ev::DieH}
  let last=p.m-1;
  if a.x<a.min{ if l==0{let i=ix(a.x);self.kn[i]=0;self.a0[i]=0;self.cur[i]=0} self.ant[l].min=a.x; if l==last&&!self.fin(p,a.x+p.b+1){return Ev::DieC} }
  let i=ix(a.x);let r=1u16<<(a.y-p.bot);
  if self.kn[i]&r==0{ let d=2*p.m as i32; let f=self.ant[last].min+p.b; let w=if a.y+d>p.top{Some(false)}else if p.s>=0&&a.x+p.s>f{let j=ix(a.x+p.s);let q=1u16<<(a.y+d-p.bot);if self.kn[j]&q!=0{Some(self.cur[j]&q!=0)}else{None}}else{None};
   let w=match w.or(g){Some(w)=>w,None=>return Ev::Need(l)}; self.kn[i]|=r;if w{self.a0[i]|=r;self.cur[i]|=r} }
  let v=self.cur[i]&r!=0; *rd=v as u8; self.cur[i]^=r; let h=(a.h+if v{3}else{1})&3; let t=&mut self.ant[l]; t.h=h;t.x+=DX[h as usize];t.y+=DY[h as usize]; self.steps+=1; Ev::Ok }
 fn hash(&self,p:&P,dy:i32)->Option<u128>{ let x0=self.ant[0].min; let f=self.ant[p.m-1].min+p.b; let mut h:u128=0x6c62272e07bb014262b821756295c58d;
  let mut put=|v:u64|{h=(h^v as u128).wrapping_mul(0x0000000001000000000000000000013B); h^=h>>61;};
  let sh=|v:u16|->Option<u16>{ if dy>=0{if dy>0&&v>>(16-dy)!=0{return None} Some(v<<dy)}else{if v&((1<<-dy)-1)!=0{return None} Some(v>>-dy)} };
  // white known cells above the wall carry no information: drop known&white-final rows forced by the top rule
  for c in x0..=f+p.s.abs(){let i=ix(c); let k=self.kn[i]; let(a,b)=if c<=f{(self.a0[i]&k,self.cur[i]&k)}else if p.s>=0{(0,self.cur[i]&k)}else{(self.a0[i]&k,0)};
   // final cells for s>=0 are all determined; treat them as known everywhere
   let k=if c>f&&p.s>=0{0}else{k}; put(sh(k)? as u64|(sh(a)? as u64)<<16|(sh(b)? as u64)<<32)}
  for l in 0..p.m{let a=self.ant[l];put(((a.x-x0+8) as u64)|((a.y+dy+64) as u64)<<8|(a.h as u64)<<16|((a.min-x0) as u64)<<20)} Some(h)}
 fn pack(&self,p:&P)->Box<[u16]>{ let x0=self.ant[0].min;let f=self.ant[p.m-1].min+p.b; let mut v=Vec::with_capacity((3*(f+p.s.abs()-x0+1)+16) as usize); let q=|z:i32|{v.push(z as u16)}; let mut q=q;
  for z in [x0>>16,x0,self.steps as i32]{q(z)} for l in 0..p.m{let a=self.ant[l];q(a.x-x0);q(a.y);q(a.h as i32);q(a.min-x0)} for c in x0..=f+p.s.abs(){let i=ix(c);q(self.kn[i] as i32);q(self.a0[i] as i32);q(self.cur[i] as i32)} v.into_boxed_slice()}
 fn unpack(p:&P,v:&[u16])->St{ let x0=((v[0] as i32)<<16)|v[1] as i32; let g=|i:usize|v[i] as i16 as i32; let z=Ant{x:0,y:0,h:0,min:0}; let mut s=St{kn:[0;N],a0:[0;N],cur:[0;N],ant:[z;3],steps:v[2] as u32}; let mut i=3;
  for l in 0..p.m{s.ant[l]=Ant{x:x0+g(i),y:g(i+1),h:v[i+2] as u8,min:x0+g(i+3)};i+=4} let mut c=x0; while i<v.len(){let j=ix(c);s.kn[j]=v[i];s.a0[j]=v[i+1];s.cur[j]=v[i+2];i+=3;c+=1} s} }
fn main(){ let a:Vec<i64>=env::args().skip(1).map(|x|x.parse().unwrap()).collect(); let m=a[0] as usize; let(s,b,ht,hb,cap)=(a[1] as i32,a[2] as i32,a[3] as i32,a[4] as i32,a[5] as usize);
 let mut p=P{m,s,b,top:2*(m as i32-1)+ht,bot:-4-hb,chk:-40}; assert!(p.top-p.bot<16); assert!((m as i32)*(b+1)+s.abs()+4<N as i32); assert!((s-2*m as i32).rem_euclid(4)==0);
 let z=Ant{x:0,y:0,h:0,min:1}; let mut st=St{kn:[0;N],a0:[0;N],cur:[0;N],ant:[z;3],steps:0};
 for l in 0..m{let x=-6*l as i32;st.ant[l]=Ant{x,y:2*l as i32,h:0,min:x+1}}
 let mut ph=[0usize;3]; let mut vmap:HashMap<u128,i32>=HashMap::new(); let mut cyc=vec![]; let vv=|i:usize|VS[i%32]==b'L';
 // follow the clean wall; collect its branch points over one period
 // Need leaves the state where it stopped (window already advanced), exactly as in the search below.
 let mut first:Option<u128>=None; let mut marks:Vec<St>=vec![]; loop{ let mut l=st.next(&p);
  {let t=st.ant[l]; if ph[l]<64&&t.x>-6*l as i32-8&&t.y>=p.bot&&t.y<=p.top{let i=ix(t.x);let q=1u16<<(t.y-p.bot); st.kn[i]|=q;if vv(ph[l]){st.cur[i]|=q}else{st.cur[i]&=!q}}} // start edge only: no earlier wall there
  let mut r=9; let mut e=st.step(&p,None,&mut r);
  if let Ev::Need(_)=e{ if first.is_some(){marks.push(st.clone())} l=st.next(&p); let mut probe=st.clone(); if first.is_some(){if let Ev::Need(_)=probe.step(&p,None,&mut r){cyc.push((st.clone(),vv(ph[l])))}} e=st.step(&p,Some(vv(ph[l])),&mut r); }
  match e{Ev::Ok=>{},Ev::DieB=>panic!("V needs larger B"),Ev::DieH=>panic!("V needs more height"),Ev::DieC=>panic!("V inconsistent"),Ev::Need(_)=>panic!()}
  if r!=vv(ph[l]) as u8{panic!("V mismatch lap {} phase {}",l,ph[l])} ph[l]+=1;
  if ph[m-1]>32*45&&l==0&&ph[0]%32==1{ let h=st.hash(&p,0).unwrap(); match first{None=>first=Some(h),Some(h0)=>{assert!(h==h0,"V state not periodic");break}} } }
 for c in &marks{for dy in -8..=8{ if let Some(h)=c.hash(&p,dy){vmap.insert(h,dy);}}}
 let _=&mut p; println!("m={} s={} B={} rows {}..{}: clean wall ok, {} free reads per period",m,s,b,p.bot,p.top,cyc.len());
 // breadth-first over branch points
 let mut seen:HashSet<u64>=HashSet::new(); let mut par:Vec<(u32,u8)>=vec![]; let mut q:VecDeque<(Box<[u16]>,u32)>=VecDeque::new(); let mut die=[0u64;3]; let mut sol:Vec<(u32,i32,u32)>=vec![]; let mut roots=vec![];
 let mut go=|st:&mut St,g:bool,die:&mut [u64;3]|->bool{ let mut r=0; let mut g=Some(g); let s0=st.steps; loop{ match st.step(&p,g,&mut r){Ev::Ok=>g=None,Ev::Need(_)=>return true,Ev::DieB=>{die[0]+=1;return false},Ev::DieH=>{die[1]+=1;return false},Ev::DieC=>{die[2]+=1;return false}} if st.steps-s0>200000{println!("LONG forced run");return false}} };
 for (i,(c,g)) in cyc.iter().enumerate(){let mut t=c.clone();t.steps=0; if go(&mut t,!*g,&mut die){ roots.push(i); let h=t.hash(&p,0).unwrap(); if let Some(&dy)=vmap.get(&h){println!("immediate return dy={}",dy)} else if seen.insert(h as u64){par.push((u32::MAX,i as u8));q.push_back((t.pack(&p),par.len()as u32-1))}}}
 let mut maxs=0; while let Some((t,id))=q.pop_front(){ let t=St::unpack(&p,&t); maxs=maxs.max(t.steps); for g in [false,true]{let mut u=t.clone(); if go(&mut u,g,&mut die){let h=u.hash(&p,0).unwrap(); if let Some(&dy)=vmap.get(&h){ par.push((id,g as u8)); sol.push((u.steps,dy,par.len() as u32-1)); }else if seen.insert(h as u64){par.push((id,g as u8));q.push_back((u.pack(&p),par.len()as u32-1))}}}
  if seen.len()>cap{break} }
 println!("  states={} queue_left={} {} deepest_steps={} cut: backtrack={} height={} inconsistent={}",seen.len(),q.len(),if q.is_empty(){"EXHAUSTED"}else{"cap hit"},maxs,die[0],die[1],die[2]);
 sol.sort(); println!("  JOINTS={}",sol.len());
 for (n,dy,id) in sol.iter().take(12){ let mut gs=vec![];let mut i=*id; while par[i as usize].0!=u32::MAX{gs.push(par[i as usize].1==1);i=par[i as usize].0} gs.reverse(); let c=&cyc[par[i as usize].1 as usize]; let mut t=c.0.clone(); let mut w=vec![String::new();m]; let mut gi=gs.iter(); let mut g=Some(!c.1); t.steps=0; let x0:Vec<_>=(0..m).map(|l|(t.ant[l].x,t.ant[l].y)).collect();
  while t.steps<*n{ let l=t.next(&p); let mut r=0; match t.step(&p,g,&mut r){Ev::Ok=>{g=None;w[l].push(if r==1{'L'}else{'R'})},Ev::Need(_)=>{g=Some(*gi.next().unwrap())},e=>{println!("replay died {} at step {} lap {} words {:?}",match e{Ev::DieB=>'B',Ev::DieH=>'H',_=>'C'},t.steps,l,w);break}} }
  println!("  steps={} dy={} start={:?} end={:?} words={:?}",n,dy,x0,(0..m).map(|l|(t.ant[l].x,t.ant[l].y)).collect::<Vec<_>>(),w) }
}
