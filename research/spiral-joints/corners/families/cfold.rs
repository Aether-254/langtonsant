// Exhaustive search for self-reproducing concave corners: A0(x)=A1(x+(k*?)) with sigma=(sx,sx) along the diagonal.
// Progress coordinate f=y-x is invariant under sigma; diagonals more than B behind the furthest one are final.
use std::{collections::{HashMap,VecDeque},env};
const VS:&[u8]=b"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; const DX:[i32;4]=[0,1,0,-1]; const DY:[i32;4]=[1,0,-1,0]; const N:usize=32;
#[derive(Clone,Copy,Default)] struct Col{base:i32,kn:u32,a0:u32,cur:u32}
#[derive(Clone)] struct St{c:[Col;N],x:i32,y:i32,h:u8,fm:i32}
#[derive(Clone,Copy)] struct P{b:i32,hh:i32,d:u32,chk:i32}
#[derive(PartialEq,Debug)] enum Ev{Ok(u8),Need,DieB,DieH,DieC}
fn fin(c:&Col,d:u32)->bool{ let mut w=[0u32;8]; let mut i=32i32; while i>0{i-=1; let k=(i as u32%d) as usize; if c.kn>>i&1==1{ if c.a0>>i&1!=w[k]{return false} w[k]=c.cur>>i&1 }} true }
impl St{
 fn step(&mut self,p:&P,g:Option<bool>)->Ev{ let f=self.y-self.x; if f<self.fm-p.b{return Ev::DieB}
  if f>self.fm{ let o=self.fm-p.b; if o>p.chk&&!fin(&self.c[(o as usize)%N],p.d){return Ev::DieC} self.fm=f; self.c[(f as usize)%N]=Col{base:self.y,kn:0,a0:0,cur:0}; }
  let c=&mut self.c[(f as usize)%N]; if c.kn==0{c.base=self.y}
  let mut i=self.y-c.base; if i<0{ let top=31-c.kn.leading_zeros() as i32; if top-i>=p.hh{return Ev::DieH} let s=(-i) as u32; c.kn<<=s;c.a0<<=s;c.cur<<=s;c.base=self.y;i=0 } else if i>=p.hh{return Ev::DieH}
  // an empty shift leaves base at an unread cell; the guess below fills it before any hash is compared
  let r=1u32<<i; if c.kn&r==0{ match g{None=>return Ev::Need,Some(w)=>{c.kn|=r;if w{c.a0|=r;c.cur|=r}}} }
  let v=c.cur&r!=0; c.cur^=r; self.h=(self.h+if v{3}else{1})&3; self.x+=DX[self.h as usize]; self.y+=DY[self.h as usize]; Ev::Ok(v as u8) }
 fn hash(&self,p:&P)->u64{ let mut h:u64=0x9E3779B97F4A7C15; let mut put=|v:u64|{h=(h^v).wrapping_mul(0xff51afd7ed558ccd);h^=h>>32;h=h.wrapping_mul(0xc4ceb9fe1a85ec53);h^=h>>29;};
  put((self.fm-(self.y-self.x)) as u64|(self.h as u64)<<8); for f in self.fm-p.b..=self.fm{let c=&self.c[(f as usize)%N]; if c.kn==0{put(1<<63);put(0)}else{put(((c.base-self.y+4096) as u64)<<32|c.kn as u64);put((c.a0 as u64)<<32|c.cur as u64)}} h}
 fn pack(&self,p:&P)->Box<[u32]>{let mut v=vec![self.x as u32,self.y as u32,self.h as u32,self.fm as u32];for f in self.fm-p.b..=self.fm{let c=&self.c[(f as usize)%N];v.extend([c.base as u32,c.kn,c.a0,c.cur])}v.into_boxed_slice()}
 fn unpack(p:&P,v:&[u32])->St{let mut s=St{c:[Col::default();N],x:v[0] as i32,y:v[1] as i32,h:v[2] as u8,fm:v[3] as i32};let mut i=4;for f in s.fm-p.b..=s.fm{s.c[(f as usize)%N]=Col{base:v[i] as i32,kn:v[i+1],a0:v[i+2],cur:v[i+3]};i+=4}s} }
fn main(){ let a:Vec<i64>=env::args().skip(1).map(|x|x.parse().unwrap()).collect(); let(b,hh,lap,cap)=(a[0] as i32,a[1] as i32,a[2] as u32,a[3] as usize); assert!(b<28&&hh<=32);
 let base=1000; let p=P{b,hh,d:2*lap,chk:base+60}; let vv=|i:usize|VS[i%32]==b'L';
 let mut goal:HashMap<u64,(u8,u8)>=HashMap::new(); let mut roots=vec![];
 for o in 0..2u8{ let mut s=St{c:[Col::default();N],x:-base,y:0,h:o,fm:base-1}; let mut i=0; while i<32*60{ match s.step(&p,None){Ev::Need=>{ if i>=32*40{ goal.insert(s.hash(&p),(o,(i%32) as u8)); if o==0&&i<32*41{roots.push((s.clone(),i%32))} } match s.step(&p,Some(vv(i))){Ev::Ok(r)=>assert!(r==vv(i) as u8),e=>panic!("V guess {:?}",e)}},Ev::Ok(r)=>{if r!=vv(i) as u8{panic!("V mismatch o={} i={}",o,i)}},e=>{println!("V does not fit: {:?}",e);return}} i+=1 } }
 println!("B={} H={} laps={} sigma=({},{}): clean walls ok, goals={} roots={}",b,hh,lap,2*lap,2*lap,goal.len(),roots.len());
 const DEAD:u32=u32::MAX; const G:u32=1<<30; // child codes: G+type*32+phase = clean wall
 let mut id:HashMap<u64,u32>=HashMap::new(); let mut ch:Vec<[u32;2]>=vec![]; let mut q:VecDeque<Box<[u32]>>=VecDeque::new(); let mut die=[0u64;3];
 let go=|s:&mut St,g:bool,out:&mut Option<&mut String>,die:&mut [u64;3]|->bool{let mut g=Some(g);loop{match s.step(&p,g){Ev::Ok(r)=>{g=None;if let Some(o)=out{o.push(if r==1{'L'}else{'R'})}},Ev::Need=>return true,Ev::DieB=>{die[0]+=1;return false},Ev::DieH=>{die[1]+=1;return false},Ev::DieC=>{die[2]+=1;return false}}}};
 macro_rules! add{($u:expr)=>{{let h=$u.hash(&p); if let Some(&(t,f))=goal.get(&h){G+t as u32*32+f as u32}else{let n=id.len() as u32; *id.entry(h).or_insert_with(||{ch.push([DEAD;2]);q.push_back($u.pack(&p));n})}}}}
 let mut rc=vec![]; for (s,ph) in &roots{let mut u=s.clone(); let c=if go(&mut u,!vv(*ph),&mut None,&mut die){add!(u)}else{DEAD}; rc.push(c)}
 let mut n=0usize; let mut full=true; while let Some(t)=q.pop_front(){ let t=St::unpack(&p,&t); for g in 0..2{let mut u=t.clone(); if go(&mut u,g==1,&mut None,&mut die){let c=add!(u);ch[n][g]=c}} n+=1; if id.len()>cap{full=false;break} }
 println!("  states={} queue_left={} {} cut: backtrack={} height={} inconsistent={}",id.len(),q.len(),if full{"EXHAUSTED"}else{"CAP HIT"},die[0],die[1],die[2]); drop(id);drop(q);
 // states from which a clean wall can be reached
 let m=ch.len(); let mut d=vec![u32::MAX;m]; loop{let mut c=false; for i in (0..m).rev(){for g in 0..2{let k=ch[i][g]; let v=if k==DEAD{continue}else if k>=G{0}else if d[k as usize]==u32::MAX{continue}else{d[k as usize]}; if v+1<d[i]{d[i]=v+1;c=true}}} if !c{break}}
 let live=d.iter().filter(|x|**x!=u32::MAX).count(); let ge:Vec<u32>=ch.iter().flatten().chain(rc.iter()).filter(|x|**x>=G&&**x!=DEAD).cloned().collect();
 println!("  live states={} edges into V: straight={} right-turn={}",live,ge.iter().filter(|x|**x<G+32).count(),ge.iter().filter(|x|**x>=G+32).count());
 // enumerate words by increasing branch depth
 let maxd=a.get(4).map_or(60,|x|*x as usize); let mut shown=0; let mut fr:VecDeque<(usize,u32,Vec<bool>)>=rc.iter().enumerate().filter(|x|*x.1!=DEAD).map(|(i,&c)|(i,c,vec![])).collect(); let mut it=0;
 while let Some((r,c,gs))=fr.pop_front(){ it+=1; if it>2000000||shown>=200{println!("  enumeration truncated");break}
  if c>=G{ let(t,f)=((c-G)/32,(c-G)%32); let mut s=roots[r].0.clone(); let mut o=String::new(); let ph=roots[r].1; go(&mut s,!vv(ph),&mut Some(&mut o),&mut die); for g in &gs{go(&mut s,*g,&mut Some(&mut o),&mut die);} println!("WORD {} {} {} {}",if t==0{"straight"}else{"right"},ph,f,o); shown+=1; continue}
  if d[c as usize]==u32::MAX||gs.len()>=maxd{continue} for g in 0..2{let k=ch[c as usize][g]; if k!=DEAD{let mut z=gs.clone();z.push(g==1);fr.push_back((r,k,z))}} }
}
